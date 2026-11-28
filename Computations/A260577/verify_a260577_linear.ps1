$code=@'
using System;
using System.Collections.Generic;
using System.IO;
public class AuditA260577 {
 public static void Run(string bfile,string output){
  const int endpoint=93902375,lim=endpoint+10000;
  var spf=new int[lim+1];var tau=new ushort[lim+1];var exp=new byte[lim+1];var primes=new List<int>();tau[1]=1;
  for(int n=2;n<=lim;n++){
   if(spf[n]==0){spf[n]=n;exp[n]=1;tau[n]=2;primes.Add(n);}
   for(int i=0;i<primes.Count;i++){
    int p=primes[i];long v=(long)n*p;if(v>lim)break;int m=(int)v;spf[m]=p;
    if(p==spf[n]){exp[m]=(byte)(exp[n]+1);tau[m]=(ushort)(tau[n]/(exp[n]+1)*(exp[n]+2));break;}
    exp[m]=1;tau[m]=(ushort)(2*tau[n]);
   }
   if(n%20000000==0)Console.WriteLine("sieve "+n);
  }
  var prefix=new List<int>();foreach(string line in File.ReadAllLines(bfile)){string t=line.Trim();if(t.Length==0||t.StartsWith("#"))continue;string[] a=t.Split((char[])null,StringSplitOptions.RemoveEmptyEntries);prefix.Add(int.Parse(a[1]));}
  long count=0,multiple3=0;int first=0;long firstindex=0;ushort maxTau=0;
  for(int n=1;n<=endpoint;n++){
   if(tau[n]>maxTau)maxTau=tau[n];
   if(n+tau[n]>lim)throw new Exception("out of bounds");
   if(tau[n+tau[n]]>=tau[n])continue;
   count++;if(n%3==0)multiple3++;
   if(count<=prefix.Count && n!=prefix[(int)count-1])throw new Exception("OEIS prefix mismatch");
   if(count>=6&&2*multiple3<count&&first==0){first=n;firstindex=count;}
  }
  if(first!=endpoint||firstindex!=38711443||count!=38711443||multiple3!=19355721)throw new Exception("unexpected result");
  string json="{\"endpoint\":"+endpoint+",\"first_failure_index\":"+count+",\"multiples_of_three\":"+multiple3+",\"other_terms\":"+(count-multiple3)+",\"tau_endpoint\":"+tau[endpoint]+",\"tau_shifted_endpoint\":"+tau[endpoint+tau[endpoint]]+",\"source_prefix_checked\":"+prefix.Count+",\"max_tau_seen\":"+maxTau+",\"algorithm\":\"linear prime factor sieve\",\"verified\":true}";
  File.WriteAllText(output,json);Console.WriteLine(json);
 }
}
'@
Add-Type -TypeDefinition $code
[AuditA260577]::Run((Join-Path $PSScriptRoot 'b260577.txt'),(Join-Path $PSScriptRoot 'a260577_independent.json'))

