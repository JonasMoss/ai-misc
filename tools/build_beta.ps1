param([string]$Zig="zig", [Parameter(Mandatory)][string]$MP)
$ErrorActionPreference="Stop"
Set-Location "$PSScriptRoot/.."
New-Item -ItemType Directory -Force build | Out-Null
$env:ZIG_GLOBAL_CACHE_DIR="$PWD/build/cache"
$env:ZIG_LOCAL_CACHE_DIR="$PWD/build/local"
& $Zig cc -Iinclude "-I$MP/gmpy2" -DCR_BUILD -O2 -ffp-contract=off -ffreestanding -fno-stack-protector -c src/beta_fit.c -o build/beta.obj
if ($LASTEXITCODE) {throw "Compilation failed"}
& $Zig lld-link /dll /noentry /nodefaultlib /out:build/beta.dll build/beta.obj "$MP/gmpy2.libs/mpfr.lib"
if ($LASTEXITCODE) {throw "Link failed"}
Copy-Item "$MP/gmpy2.libs/*.dll" build
