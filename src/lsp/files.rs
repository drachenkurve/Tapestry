use super::*;

// Every file the server read, so that a key press reads none from the disk.
#[derive(Default)]
pub(super) struct Files {
    // Unsaved editor text wins over the file on disk.
    pub(super) open: HashMap<PathBuf, String>,
    pub(super) disk: Mutex<HashMap<PathBuf, String>>,
    pub(super) names: Mutex<HashMap<PathBuf, PathBuf>>,
}

pub(super) fn lock<T>(shared: &Mutex<T>) -> MutexGuard<'_, T> {
    shared.lock().unwrap_or_else(PoisonError::into_inner)
}

impl Files {
    pub(super) fn with<T>(&self, path: &Path, look: impl FnOnce(&str) -> T) -> std::io::Result<T> {
        let name = self.canonical(path);
        if let Some(text) = self.open.get(&name) {
            return Ok(look(text));
        }

        if let Some(text) = lock(&self.disk).get(&name) {
            return Ok(look(text));
        }

        let text = load::Disk.read(path)?;
        let result = look(&text);
        lock(&self.disk).insert(name, text);
        Ok(result)
    }

    // Forgets what is on the disk, to read it again.
    pub(super) fn forget(&self) {
        lock(&self.disk).clear();
        lock(&self.names).clear();
    }
}

impl load::Files for Files {
    fn read(&self, path: &Path) -> std::io::Result<String> {
        self.with(path, str::to_string)
    }

    fn canonical(&self, path: &Path) -> PathBuf {
        if let Some(name) = lock(&self.names).get(path) {
            return name.clone();
        }

        let name = normalize(path);
        lock(&self.names).insert(path.to_path_buf(), name.clone());
        name
    }
}

// The files as they would read with some of them changed, by their canonical path.
pub(super) struct Changed<'f> {
    pub(super) files: &'f Files,
    pub(super) texts: HashMap<PathBuf, String>,
}

impl load::Files for Changed<'_> {
    fn read(&self, path: &Path) -> std::io::Result<String> {
        match self.texts.get(&self.files.canonical(path)) {
            Some(text) => Ok(text.clone()),
            None => self.files.read(path),
        }
    }

    fn canonical(&self, path: &Path) -> PathBuf {
        self.files.canonical(path)
    }
}

// `file:///d%3A/x/y.tap` to `d:/x/y.tap`.
pub(super) fn path_of(uri: &lsp::Uri) -> Option<PathBuf> {
    let text = uri.as_str().strip_prefix("file://")?;
    let mut bytes = Vec::new();
    let raw = text.as_bytes();
    let mut i = 0;
    while i < raw.len() {
        if raw[i] == b'%'
            && let Some(digits) = text.get(i + 1..i + 3)
            && let Ok(byte) = u8::from_str_radix(digits, 16)
        {
            bytes.push(byte);
            i += 3;
            continue;
        }

        bytes.push(raw[i]);
        i += 1;
    }

    let decoded = String::from_utf8(bytes).ok()?;
    let windows_drive =
        decoded.len() > 2 && decoded.starts_with('/') && decoded.as_bytes()[2] == b':';
    let path = if windows_drive {
        &decoded[1..]
    } else {
        &decoded[..]
    };
    Some(PathBuf::from(path))
}

// The same file always gets the same name.
pub(super) fn normalize(path: &Path) -> PathBuf {
    let canonical = load::Disk.canonical(path);
    let text = canonical.to_string_lossy();
    PathBuf::from(text.strip_prefix(r"\\?\").unwrap_or(&text).to_string())
}

pub(super) fn uri_of(path: &Path) -> lsp::Uri {
    let text = path.to_string_lossy().replace('\\', "/");
    let mut out = String::from(if text.starts_with('/') {
        "file://"
    } else {
        "file:///"
    });
    for byte in text.bytes() {
        let keep = byte.is_ascii_alphanumeric() || b"-._~/".contains(&byte);
        if keep {
            out.push(byte as char);
        } else {
            out += &format!("%{byte:02X}");
        }
    }

    lsp::Uri::from_str(&out).expect("percent-encoded file path is a valid uri")
}

// Every `.tap` file under a folder. A link can lead back up, so each folder is read once.
pub(super) fn collect_tap_files(folder: &Path, out: &mut Vec<PathBuf>) {
    let mut seen = HashSet::new();
    let mut folders = vec![folder.to_path_buf()];
    while let Some(folder) = folders.pop() {
        if !seen.insert(normalize(&folder)) {
            continue;
        }

        let Ok(entries) = std::fs::read_dir(&folder) else {
            continue;
        };

        for entry in entries.flatten() {
            let path = entry.path();
            let name = entry.file_name().to_string_lossy().to_string();
            if path.is_dir() {
                if !name.starts_with('.') && name != "target" && name != "node_modules" {
                    folders.push(path);
                }

                continue;
            }

            if path.extension().is_some_and(|e| e == "tap") {
                out.push(normalize(&path));
            }
        }
    }
}
