$ErrorActionPreference = 'Stop'
if (-not ('Audit203077' -as [type])) {
    Add-Type -Path (Join-Path $PSScriptRoot 'Audit203077.cs')
}
[Audit203077]::Main()
