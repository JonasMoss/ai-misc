param([string]$Zig="zig", [Parameter(Mandatory)][string]$MP)
$ErrorActionPreference="Stop"
Set-Location "$PSScriptRoot/.."
New-Item -ItemType Directory -Force build | Out-Null
$env:ZIG_GLOBAL_CACHE_DIR="$PWD/build/cache"
$env:ZIG_LOCAL_CACHE_DIR="$PWD/build/local"
foreach ($unit in "beta","beta_profile","beta_tie","beta_precision") {
    $flags=@()
    $source=if ($unit -eq "beta_precision") { "tools/test_beta_precision.c" } else { "src/beta_fit.c" }
    if ($unit -ne "beta") { $flags+="-DCR_TEST_BETA_PROFILE" }
    if ($unit -eq "beta_tie") { $flags+="-DCR_TEST_BETA_TIE" }
    & $Zig cc @flags -Iinclude "-I$MP/gmpy2" -DCR_BUILD -O2 -ffp-contract=off -ffreestanding -fno-stack-protector -c $source -o build/$unit.obj
    if ($LASTEXITCODE) {throw "Compilation failed"}
    & $Zig lld-link /dll /noentry /nodefaultlib /out:build/$unit.dll build/$unit.obj "$MP/gmpy2.libs/mpfr.lib"
    if ($LASTEXITCODE) {throw "Link failed"}
}
Copy-Item "$MP/gmpy2.libs/*.dll" build
