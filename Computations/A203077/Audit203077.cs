using System;
using System.Collections.Generic;
public class Audit203077 {
  public static bool Composite(int n) { if (n<4) return false; if(n%2==0) return true; for(int d=3;d<=n/d;d+=2) if(n%d==0) return true; return false; }
  public static void Main(){
    int bound=12000; var used=new HashSet<int>(); var a=new List<int>{0,1}; used.Add(1); var counts=new SortedDictionary<int,int>(); counts[0]=1;
    int first=0;
    for(int n=2;n<=bound;n++){
      int prev=a[n-1]; int k=prev%2==0?1:2;
      while(used.Contains(k)||!Composite(prev*prev+k*k)) k+=2;
      a.Add(k); used.Add(k);
      int dev=k-n;
      if(n<=10000){ if(!counts.ContainsKey(dev)) counts[dev]=0; counts[dev]++; }
      if(first==0&&Math.Abs(dev)>6){first=n;Console.WriteLine("FIRST n="+n+" a="+k+" previous="+prev+" deviation="+dev);for(int j=n-10;j<=n;j++)Console.WriteLine(j+" "+a[j]);for(int x=prev%2==0?1:2;x<=k;x+=2)if(!used.Contains(x)||x==k)Console.WriteLine("UNUSED "+x+" squareSum="+(prev*prev+x*x)+" composite="+Composite(prev*prev+x*x));}
    }
    Console.WriteLine("FIRST10000");foreach(var pair in counts)Console.WriteLine(pair.Key+" "+pair.Value);
  }
}
