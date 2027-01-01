(* Independent polynomial expansion at rational endpoints, no cloud calls. *)
ClearAll["Global`*"];
Print[$Version];
require[x_,tag_] := If[! TrueQ[x], Print["FAILED ",tag];Exit[1]];
moment[i_,j_] := If[OddQ[i] || OddQ[j],0,
 i! j!/(2^(i+j) (i/2)! (j/2)! ((i+j)/2+1)!)];
tail[c_,d_,t_] := Module[{poly,mass},
 require[0<=d<=c<1 && 2 t <= 1-c && t>=0,"support"];
 poly=(1-t ((a^2+b^2-2 c a b)/(1-c^2)+(x^2+y^2-2 d x y)/(1-d^2)))^12;
 mass=Total[CoefficientRules[poly,{a,x,b,y}] /.
   Rule[{i_,j_,k_,l_},v_] :> v moment[i,j] moment[k,l]];
 1-182 t^2 mass/Sqrt[(1-c^2)(1-d^2)]];
t=2/25;
require[tail[0,0,t]==2 (1-t)^14-(1-2 t)^14,"orthogonal"];
bounds[h_,l_] := Table[tail[(h+i)/10^6,(l+i)/10^6,t],{i,{1,0}}];
aa=bounds[625939,2937];bb=bounds[823448,21677];
gap=aa-Reverse[bb];
Print[InputForm[N[{aa,bb,gap},15]]];
require[2341080/10^8 < gap[[1]] < gap[[2]] < 2341105/10^8,"gap"];
Print["PASS disk integral"];
(* Symbolic radial primitive and support monotonicity, Q>0, 0<=s Q<=1. *)
Clear[s,q];
primitive=(1-s q)^13 (1+13 s q)/q^2;
require[Together[D[primitive,s]+182 s (1-s q)^12]===0,"radial derivative"];
require[Simplify[(primitive /. s->1/q)==0,q>0],"upper endpoint"];
require[FullSimplify[D[primitive,q]<=0,q>0 && 0<=s q<=1],
 "monotone radial integral"];
Print["PASS tail primitive and monotonicity"];
