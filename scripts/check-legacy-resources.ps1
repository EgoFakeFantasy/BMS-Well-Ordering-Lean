# 原始 LF 快照保持冻结。对有版本调整的文件，同时核对当前哈希和逆向还原后的原始哈希。
$ErrorActionPreference = 'Stop'
$bmsRoot = [IO.Path]::GetFullPath((Join-Path $PSScriptRoot '..'))

function Get-BmsTextHash([string]$Text) {
    $digest = [Security.Cryptography.SHA256]::Create()
    try {
        $bytes = $digest.ComputeHash([Text.Encoding]::UTF8.GetBytes($Text))
        return ([BitConverter]::ToString($bytes)).Replace('-', '').ToLowerInvariant()
    } finally {
        $digest.Dispose()
    }
}

$original = [IO.File]::ReadAllText((Join-Path $bmsRoot 'docs/legacy-resource-baseline.json')).Replace("`r`n", "`n")
if ((Get-BmsTextHash $original) -cne '488b40df2c5bb8a987d4ce81a82a8979f87e16305997ca1526bc7c5c17793de7') {
    throw 'The archived baseline itself changed.'
}
$manifest = $original | ConvertFrom-Json
$compat = Get-Content -Raw -Encoding UTF8 -LiteralPath (Join-Path $bmsRoot 'docs/legacy-lean437.json') | ConvertFrom-Json
$ports = @{}
foreach ($item in $compat.files) {
    if ($ports.ContainsKey($item.path) -or $item.path -cnotin $manifest.files.path -or $item.edits.Count -eq 0) {
        throw "Invalid compatibility record for $($item.path)"
    }
    $ports.Add($item.path, $item)
}
foreach ($entry in $manifest.files) {
    $path = Join-Path $bmsRoot $entry.path
    $text = [IO.File]::ReadAllText($path).Replace("`r`n", "`n")
    if ($ports.ContainsKey($entry.path)) {
        $port = $ports[$entry.path]
        if ((Get-BmsTextHash $text) -cne $port.sha256) {
            throw "Migrated source changed in $($entry.path)"
        }
        # 仅在内存中逐行逆向校验，不修改工作树，不接受未列出的差异。
        $lines = $text.Split([char]10)
        $previous = 0
        foreach ($edit in $port.edits) {
            $index = [int]$edit.line - 1
            if ($index -lt $previous -or $index -ge $lines.Count -or $lines[$index] -cne $edit.after) {
                throw "Unexpected compatibility edit in $($entry.path) at line $($edit.line)"
            }
            $lines[$index] = $edit.before
            $previous = $index + 1
        }
        $text = $lines -join "`n"
    }
    if ((Get-BmsTextHash $text) -cne $entry.sha256) {
        throw "Original snapshot mismatch in $($entry.path)"
    }
}
Write-Output "Verified all $($manifest.files.Count) frozen source hashes, including $($ports.Count) exact Lean 4.37 compatibility records."
