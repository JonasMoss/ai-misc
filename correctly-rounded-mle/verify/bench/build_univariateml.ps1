param([string]$Zig="zig")
$ErrorActionPreference="Stop"
Set-Location "$PSScriptRoot/../.."
New-Item -ItemType Directory -Force build | Out-Null
$env:ZIG_GLOBAL_CACHE_DIR="$PWD/build/cache"
$env:ZIG_LOCAL_CACHE_DIR="$PWD/build/local"
"LIBRARY ucrtbase.dll`nEXPORTS`nlog`nexp`nsqrt`nsin`ntan`nfloor" | Set-Content -Encoding ascii build/runtime_uml.def
& $Zig dlltool -m i386:x86-64 -d build/runtime_uml.def -l build/runtime_uml.lib
if ($LASTEXITCODE) {throw "Import library failed"}
& $Zig cc -Iinclude -DCR_BUILD -O2 -ffp-contract=off -fno-stack-protector -fno-math-errno -c verify/bench/univariateml.c -o build/univariateml.obj
if ($LASTEXITCODE) {throw "Compilation failed"}
& $Zig lld-link /dll /noentry /nodefaultlib /out:build/univariateml.dll build/univariateml.obj build/runtime_uml.lib
if ($LASTEXITCODE) {throw "Link failed"}
