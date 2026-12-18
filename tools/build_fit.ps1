param([string]$Zig="zig", [Parameter(Mandatory)][string]$MP)
$ErrorActionPreference="Stop"
Set-Location "$PSScriptRoot/.."
New-Item -ItemType Directory -Force build | Out-Null
$env:ZIG_GLOBAL_CACHE_DIR="$PWD/build/cache"
$env:ZIG_LOCAL_CACHE_DIR="$PWD/build/local"
foreach ($unit in "fit","forced","mpfr_only") {
    $flag=if ($unit -eq "forced") {"-DCR_TEST_FALLBACK"} elseif ($unit -eq "mpfr_only") {"-DCR_MPFR_ONLY"} else {"-UCR_TEST_FALLBACK"}
    & $Zig cc -Iinclude "-I$MP/gmpy2" -DCR_BUILD $flag -O2 -ffp-contract=off -ffreestanding -fno-stack-protector -c src/gamma_fit.c -o build/$unit.obj
    if ($LASTEXITCODE) {throw "Compilation failed"}
    & $Zig lld-link /dll /noentry /nodefaultlib /out:build/$unit.dll build/$unit.obj "$MP/gmpy2.libs/mpfr.lib"
    if ($LASTEXITCODE) {throw "Link failed"}
}
Copy-Item "$MP/gmpy2.libs/*.dll" build
