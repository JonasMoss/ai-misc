param([string]$Zig="zig")
$ErrorActionPreference="Stop"
Set-Location "$PSScriptRoot/.."
New-Item -ItemType Directory -Force build | Out-Null
$env:ZIG_GLOBAL_CACHE_DIR="$PWD/build/cache"
$env:ZIG_LOCAL_CACHE_DIR="$PWD/build/local"
foreach ($unit in "check","gamma") {
    $file=if ($unit -eq "check") {"tools/check.c"} else {"src/gamma.c"}
    & $Zig cc -Iinclude -O3 -ffp-contract=off -ffreestanding -fno-stack-protector -c $file -o build/$unit.obj
    if ($LASTEXITCODE) {throw "Compilation failed"}
    & $Zig lld-link /dll /noentry /nodefaultlib /out:build/$unit.dll build/$unit.obj
    if ($LASTEXITCODE) {throw "Link failed"}
}
