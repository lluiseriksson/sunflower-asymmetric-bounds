param(
    [Parameter(Mandatory=$true, ValueFromRemainingArguments=$true)][string[]]$Modules
)
$ErrorActionPreference = "Stop"
$root = Split-Path -Parent $PSScriptRoot
$leanExe = "C:\Users\lluis\.elan\toolchains\leanprover--lean4---v4.31.0\bin\lean.exe"
$buildLib = Join-Path $root ".lake\build\lib\lean"
New-Item -ItemType Directory -Force -Path $buildLib | Out-Null

$pkgDirs = Get-ChildItem (Join-Path $root ".lake\packages") -Directory |
    ForEach-Object { Join-Path $_.FullName ".lake\build\lib\lean" } |
    Where-Object { Test-Path $_ }
$env:LEAN_PATH = ($buildLib + ";" + ($pkgDirs -join ";"))

foreach ($mod in $Modules) {
    $relLean = ($mod -replace '\.', '\') + ".lean"
    $srcPath = Join-Path $root $relLean
    $outOlean = Join-Path $buildLib (($mod -replace '\.', '\') + ".olean")
    $outDir = Split-Path -Parent $outOlean
    New-Item -ItemType Directory -Force -Path $outDir | Out-Null
    Write-Host "=== Compiling $mod ==="
    $sw = [System.Diagnostics.Stopwatch]::StartNew()
    & $leanExe -R $root -o $outOlean $srcPath
    if ($LASTEXITCODE -ne 0) {
        Write-Error "Failed compiling $mod (exit $LASTEXITCODE)"
        exit $LASTEXITCODE
    }
    $sw.Stop()
    Write-Host "OK $mod in $([math]::Round($sw.Elapsed.TotalSeconds, 2))s"
}
