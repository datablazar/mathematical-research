(* The complex Gram blocks from raw dates, before whitening, and
   the dimension-dependent 95 percent bound. All comparisons exact. *)
ClearAll["Global`*"];
check[name_,q_] := If[TrueQ[q], Print["PASS ",name], Print["FAIL ",name]; Exit[1]];
dates={{0,1,3,4,5,7,9,10,12},{0,1,3,5,6,8,9,10,12}};
diff[t_] := Sort[Flatten[Outer[Subtract,t,t]]];
check["gap and signed difference multisets", SameQ@@(diff/@dates) && SameQ@@(Sort[Differences[#]]&/@dates)];
e[t_,f_]:=ComplexExpand[Exp[2 Pi I f t]];
w[t_,f_]:=Mean[e[t,f]];
z[t_,f_]:=e[t,f]-w[t,f];
h[t_,f_,g_]:=FullSimplify[Conjugate[z[t,f]].z[t,g]/Length[t]];
b[t_,f_,g_]:=FullSimplify[z[t,f].z[t,g]/Length[t]];
pairs=Tuples[{1/4,1/3},2];
ok[t_,{f_,g_}]:=FullSimplify[
 h[t,f,g]==w[t,g-f]-Conjugate[w[t,f]]w[t,g] &&
 b[t,f,g]==w[t,f+g]-w[t,f]w[t,g]];
check["both centred identities including self blocks",And@@Flatten[Table[ok[t,p],{t,dates},{p,pairs}]]];
amp[t_] := FullSimplify[Abs[h[t,1/4,1/3]]^2];
check["translation and reflection controls", And@@Table[amp[t]==amp[5+t]==amp[12-Reverse[t]],{t,dates}]];
check["strict centred modulus difference", FullSimplify[amp[dates[[2]]]-amp[dates[[1]]]==2(2-Sqrt[3])/243]];
coef[d_]:=5d+d(d+2)(d+4)/9;
check["strict diameter threshold",Reduce[n>0 && c>0 && l>0 && (2c Sqrt[l/(2n)])^(1/4)<1/2 && n<=512c^2 l,{n,c,l},Reals]===False &&
 Reduce[n>0 && c>0 && l>0 && (2c Sqrt[l/(2n)])^(1/4)>=1/2 && n>512c^2 l,{n,c,l},Reals]===False];
check["first positive counts at 95 percent",Table[Floor[512coef[d]^2 Log[80]]+1,{d,{8,30}}]=={48262279,32000906745}];
check["relative reduction at t=0.42 based on A",13/1000<13/973<24/970<25/1000];
check["equal-cosine Gaussian special case",Factor[Det[IdentityMatrix[2]+2{{1,r},{r,1}}.DiagonalMatrix[{s,t}]]-(1+2s+2t+4(1-r^2)s t)]===0];
