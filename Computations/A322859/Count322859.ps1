Add-Type -TypeDefinition @'
using System;
public class Count322859 {
    private static ulong Rec(int n, int row, uint used, ulong differences) {
        if (row == n) return 1;
        ulong count = 0;
        for (int v = 0; v < n; v++) {
            uint flag = 1u << v;
            if ((used & flag) != 0) continue;
            ulong diagonal = 1UL << (2*v-row+n);
            if ((differences & diagonal) == 0)
                count += Rec(n, row+1, used|flag, differences|diagonal);
        }
        return count;
    }
    public static ulong Count(int n) { return Rec(n,0,0,0); }
}
'@
$watch = [System.Diagnostics.Stopwatch]::StartNew()
$counts = 1..12 | ForEach-Object { [Count322859]::Count($_) }
$expected = @(1,2,4,14,52,256,1396,9064,62420,500000,4250180,40738880)
for ($i=0; $i -lt 12; $i++) { if ($counts[$i] -ne $expected[$i]) { throw "Mismatch at $i" } }
[pscustomobject]@{ counts=$counts; seconds=$watch.Elapsed.TotalSeconds; verified=$true } | ConvertTo-Json -Depth 4
