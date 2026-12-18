param([string]$Zig="zig", [Parameter(Mandatory)][string]$MP)
$ErrorActionPreference="Stop"
Set-Location "$PSScriptRoot/.."
New-Item -ItemType Directory -Force build | Out-Null
$env:ZIG_GLOBAL_CACHE_DIR="$PWD/build/cache"
$env:ZIG_LOCAL_CACHE_DIR="$PWD/build/local"
python reference/log16.py --verify
if ($LASTEXITCODE) {throw "Log table verification failed"}
"LIBRARY ucrtbase.dll`nEXPORTS`ncalloc`nfree" | Set-Content -Encoding ascii build/half_runtime.def
& $Zig dlltool -m i386:x86-64 -d build/half_runtime.def -l build/half_runtime.lib
if ($LASTEXITCODE) {throw "Runtime import failed"}
foreach ($unit in "mixed","mixed_tie","mixed_reference") {
    $flag=if ($unit -eq "mixed_tie") { "-DCR_TEST_MIXED_TIE" } elseif ($unit -eq "mixed_reference") {"-DCR_MIXED_REFERENCE"} else {"-UCR_TEST_MIXED_TIE"}
    & $Zig cc $flag -Iinclude -Ibuild "-I$MP/gmpy2" -DCR_BUILD -O2 -ffp-contract=off -ffreestanding -fno-stack-protector -c src/mixed.c -o build/$unit.obj
    if ($LASTEXITCODE) {throw "Compilation failed"}
    & $Zig lld-link /dll /noentry /nodefaultlib /out:build/$unit.dll build/$unit.obj build/half_runtime.lib "$MP/gmpy2.libs/mpfr.lib"
    if ($LASTEXITCODE) {throw "Link failed"}
}
Copy-Item "$MP/gmpy2.libs/*.dll" build
