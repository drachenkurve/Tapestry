# Tapestry for VS Code

Language support for Tapestry story files (`.tap`): live diagnostics, go to definition, find references, rename, outline, completion, hover and highlighting.

The extension starts `tapestry lsp`. Install the `tapestry` executable and put it on `PATH`, or set `tapestry.serverPath` to its full path.

Name and type errors appear while typing. The full search over every play (dead ends, endless loops, unreachable endings, invariants) runs when a file is saved.
