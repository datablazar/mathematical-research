(* Run locally with wolframscript -file papers/review/round6/correlation.wls *)
ClearAll["Global`*"];
require[statement_, label_] := If[! TrueQ[statement],
  Print["FAILED ", label, " ", statement]; Exit[1]];
Print["Wolfram ", $Version];
old = {{-1,-1},{0,-1},{1,1}};
abc[pts_] := Module[{x,y,m = Length[pts]},
  {x,y} = Transpose[pts];
  Expand[{m x.x - Total[x]^2,m y.y - Total[y]^2,m x.y - Total[x] Total[y]}]];
edges[t_] := {{-1,t-2},{2,t-2},{t-1,-2},{t-1,1}};
(* t in [0,3] spans each full side. The added pairs are exchangeable. *)
s = (10+Sqrt[89])/22;
winner = {{-1,(3-Sqrt[89])/4},{(Sqrt[89]-3)/5,1}};
require[And @@ ((-1 <= #[[1]] <= 2 && -2 <= #[[2]] <= 1)& /@ winner),"feasibility"];
{a,b,f}=abc[Join[old,winner]];
require[f>0 && Expand[f^2-s a b]==0,"attainment"];
poly=MinimalPolynomial[Sqrt[s],z];
require[Exponent[poly,z]==4 && Expand[poly-(44 z^4-40 z^2+1)]==0,"degree"];
Print["Attained squared value ", InputForm[s], ", minimal polynomial ", InputForm[poly]];
(* R > Sqrt[s] iff f>0, 11 f^2>10 ab and 44 f^4-40 f^2 ab+(ab)^2>0.
   Test that no such point exists on any product of two sides. *)
Do[
  {a,b,f}=abc[Join[old,{edges[u][[i]],edges[v][[j]]}]];
  bad = 0<=u<=3 && 0<=v<=3 && f>0 && 11 f^2>10 a b &&
        Expand[44 f^4-40 f^2 a b+(a b)^2]>0;
  result = Resolve[Exists[{u,v},bad], Reals];
  require[result===False, {i,j}];
  Print["Edges ",i," ",j," strict improvement exists: ",result],
  {i,4},{j,i,4}];
(* A deliberately lower ceiling must be beaten. *)
{a,b,f}=abc[Join[old,{{-1,-8/5},{13/10,1}}]];
require[f>0 && 100 f^2>88 a b,"lowered ceiling"];
Print["All ten closed faces checked. Rational control exceeds squared ceiling 22/25."];
