const vscode = require('vscode');
const { LanguageClient } = require('vscode-languageclient/node');

let client;

// Starts `tapestry lsp` from the configured path; the server does all analysis.
function start() {
  const command = vscode.workspace.getConfiguration('tapestry').get('serverPath') || 'tapestry';
  const server = { command, args: ['lsp'] };
  client = new LanguageClient('tapestry', 'Tapestry', { run: server, debug: server }, {
    documentSelector: [{ scheme: 'file', language: 'tapestry' }],
  });

  return client.start();
}

async function restart() {
  if (client) {
    await client.stop();
  }

  await start();
}

function activate(context) {
  context.subscriptions.push(vscode.commands.registerCommand('tapestry.restartServer', restart));
  context.subscriptions.push(vscode.workspace.onDidChangeConfiguration((event) => {
    if (event.affectsConfiguration('tapestry.serverPath')) {
      restart();
    }
  }));

  return start();
}

function deactivate() {
  return client ? client.stop() : undefined;
}

module.exports = { activate, deactivate };
