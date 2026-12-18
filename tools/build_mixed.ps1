param([string]$Zig="zig", [Parameter(Mandatory)][string]$MP)
$ErrorActionPreference="Stop"
Set-Location "$PSScriptRoot/.."
New-Item -ItemType Directory -Force build | Out-Null
$env:ZIG_GLOBAL_CACHE_DIR="$PWD/build/cache"
$env:ZIG_LOCAL_CACHE_DIR="$PWD/build/local"
foreach ($unit in "mixed","mixed_tie") {
    $flag=if ($unit -eq "mixed_tie") { "-DCR_TEST_MIXED_TIE" } else { "-UCR_TEST_MIXED_TIE" }
    & $Zig cc $flag -Iinclude "-I$MP/gmpy2" -DCR_BUILD -O2 -ffp-contract=off -ffreestanding -fno-stack-protector -c src/mixed.c -o build/$unit.obj
    if ($LASTEXITCODE) {throw "Compilation failed"}
    & $Zig lld-link /dll /noentry /nodefaultlib /out:build/$unit.dll build/$unit.obj "$MP/gmpy2.libs/mpfr.lib"
    if ($LASTEXITCODE) {throw "Link failed"}
}
Copy-Item "$MP/gmpy2.libs/*.dll" build
