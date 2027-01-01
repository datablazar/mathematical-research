(* Rank two in fixed real dimension d >= 4. X is one standard power.
   W is the maximum of two powers with these same margins. *)
ClearAll["Global`*"];
check[name_,q_] := If[TrueQ[q], Print["PASS ",name], Print["FAIL ",name]; Exit[1]];
g=d x-2;
p=2-5d x+5d(d+2)x^2/3-d(d+2)(d+4)x^3/9;
oneMoment[j_Integer] := 2^j j! / Product[d+2i,{i,0,j-1}];
one[q_] := Factor[CoefficientList[Expand[q],x] .
    Table[oneMoment[j],{j,0,Exponent[q,x]}]];
poly[q_] := Factor[CoefficientList[Expand[q],x] .
    Take[{1,u,(6d u-4)/(d(d+2)),w},1+Exponent[q,x]]];
check["means on the maximum", poly[g]===d u-2 &&
  Together[poly[p]-(15(d u-2)+16-d(d+2)(d+4)w/3)/3]===0];
check["one margin", one[g]===0 && one[p]===0 &&
  Together[one[g^2]-4(d-2)/(d+2)]===0];
q=27d^4-236d^3+2548d^2-5264d+5760;
den=3Product[d+2i,{i,1,5}];
check["cubic square", Together[one[p^2]-4(d-2)q/den]===0];
co=CoefficientList[Expand[(36den-4(d-2)q)/.d->4+t],t];
Print["coefficients of the gap after clearing 3 times the denominator product: ",co];
check["bound for every d >= 4", AllTrue[co,Positive]];
check["quadratic envelope", FullSimplify[Sqrt[1+y^2]<=1+y^2/2, Element[y,Reals]]];
check["tuning and both tails", FullSimplify[
 (-x0 s Sqrt[2v]+v x0^2/2)/.x0->s Sqrt[2/v], v>0]===-s^2];
check["cut where uniform diameter first improves the trivial bound",
  Reduce[Pi(24/Sqrt[r])^(1/4)<Pi/2 && r>0, r, Reals] === (r>147456)];
check["integer cutoffs at 95 percent",
  Floor[147456 Log[20*4]]+1===646157 &&
  Floor[64 Log[20*4]/(1-2/Pi)^2]+1===2124];
