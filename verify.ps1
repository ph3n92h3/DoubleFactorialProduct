$ErrorActionPreference = 'Stop'
Add-Type -Path (Join-Path $PSScriptRoot 'Sieve.cs') -CompilerOptions '/optimize+'
[OddSieve]::Run()
