# Build the three libraries into build/. Windows x64, Zig 0.14.1, MPFR and
# GMP from gmpy2 2.3.2:  python -m pip install --target build/mpdev gmpy2==2.3.2
#   ./build.ps1                 cr_shape, cr_gamma, cr_gamma_avx2, cr_beta, cr_beta_avx2
#   ./build.ps1 -Test           also the test-only variants and harnesses in verify/
param([string]$Zig = "zig", [string]$MP = "build/mpdev", [switch]$Test)
$ErrorActionPreference = "Stop"
Set-Location $PSScriptRoot
New-Item -ItemType Directory -Force build | Out-Null
$env:ZIG_GLOBAL_CACHE_DIR = "$PWD/build/cache"
$env:ZIG_LOCAL_CACHE_DIR = "$PWD/build/local"
# No fast math and no contraction: the error budgets assume plain IEEE operations.
$flags = @("-Iinclude", "-DCR_BUILD", "-O2", "-ffp-contract=off", "-ffreestanding", "-fno-stack-protector")

function Unit([string]$name, [string]$source, [string[]]$extra = @(), [switch]$Mpfr) {
    # Build argument lists explicitly: a one-element if-expression unwraps to a string.
    $inc = @(); $libs = @()
    if ($Mpfr) { $inc += "-I$MP/gmpy2"; $libs += @("$MP/gmpy2.libs/mpfr.lib", "$MP/gmpy2.libs/gmp.lib") }
    & $Zig cc @flags @inc @extra -c $source -o "build/$name.obj"
    if ($LASTEXITCODE) { throw "Compilation of $name failed" }
    & $Zig lld-link /dll /noentry /nodefaultlib "/out:build/$name.dll" "build/$name.obj" @libs
    if ($LASTEXITCODE) { throw "Link of $name failed" }
}

Unit cr_shape src/shape/shape.c
Unit cr_gamma src/gamma/gamma.c -Mpfr
Unit cr_gamma_avx2 src/gamma/gamma.c @("-DCR_AVX2", "-mavx2") -Mpfr
Unit cr_beta src/beta/beta.c -Mpfr
Unit cr_beta_avx2 src/beta/beta.c @("-DCR_AVX2", "-mavx2") -Mpfr

if ($Test) {
    # Directed MPFR search only, and the same with injected ties (src/common/hooks.h).
    Unit cr_gamma_reference src/gamma/gamma.c @("-DCR_REFERENCE") -Mpfr
    Unit cr_gamma_ties src/gamma/gamma.c @("-DCR_INJECT_TIES") -Mpfr
    Unit cr_beta_reference src/beta/beta.c @("-DCR_REFERENCE") -Mpfr
    Unit cr_beta_ties src/beta/beta.c @("-DCR_INJECT_TIES") -Mpfr
    # Harnesses that include library sources.
    Unit shape_harness verify/tests/shape_harness.c
    Unit gamma_harness verify/tests/gamma_harness.c @("-DCR_REFERENCE") -Mpfr
    Unit beta_harness verify/tests/beta_harness.c @("-DCR_REFERENCE") -Mpfr
}
# Runtime DLLs beside the libraries. Skip ones already there: a loaded copy is locked.
Get-ChildItem "$MP/gmpy2.libs/*.dll" | Where-Object { -not (Test-Path "build/$($_.Name)") } | Copy-Item -Destination build
