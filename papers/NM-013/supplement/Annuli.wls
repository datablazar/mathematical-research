(* Exact algebra supporting the annular estimate and the example testing it.
   The Fourier estimates themselves are proved in the paper. *)
need[tag_,expr_] := If[TrueQ[expr],Print["PASS  ",tag],
   Print["FAILED  ",tag,"  ",InputForm[expr]];Abort[]];

(* After multiplication by R^d, compare the two bounds for the
   squared shell norm with A^(d+1), writing R=A s. *)
need["dyadic shell exponents on both sides of the split",
 Resolve[ForAll[{d,m},d>=2 && 2m>=d+1,
  d-1>=1 && d-2m<=-1 && d+2-1==d+1 && d-2m+2m+1==d+1],Reals]];
need["absorption, including the equality case",
 Resolve[ForAll[{x,y,a},x>=0 && y>=0 && a>=0 &&
    x^2<=a^2+a (x+y) && y<=a, x<=2a],Reals]];
need["outer region pays the polynomial tail",
 Resolve[ForAll[{d,a,n},d>=2 && a>=2 && n>=2a d+2d+2,
      1/2-n/2<=-d && n>=2a d],Reals]];

(* Nonreal poles of a bounded rational function can coalesce.
   Exercise the algebraic reduction exactly in the scaled variable x/t. *)
bf[p_,z_] := (z-Conjugate[p])/(z-p);
reduce[ps_] := Module[{upper,lower,orig,fac,cur,parts,i,p,a},
  upper=Select[ps,Im[#]>0&];
  lower=If[Im[#]<0,#,Conjugate[#]]& /@ ps;
  orig=(1+2I z+z^Length[ps])/(Times@@(z-ps));
  fac=Times@@(bf[Conjugate[#],z]& /@ upper);
  cur=Together[orig fac]; parts={};
  Do[p=lower[[i]]; a=Together[cur/.z->Conjugate[p]];
     AppendTo[parts,a]; cur=Together[(cur-a)/bf[p,z]];
     If[Exponent[Denominator[cur],z]>Length[ps]-i,Return[False]],
     {i,Length[ps]}];
  Do[cur=parts[[i]]+bf[lower[[i]],z]cur,{i,Length[ps],1,-1}];
  Together[cur/fac-orig]===0];
poles={{I},{-I,-I},{I,-I},{2+I,3-I,2+I,2-I},
       {4+I/10^30,4-I/10^31,4+I/10^31,4-I/10^30},
       {4+I/10^31,4+2I/10^31},
       {10^12-I,10^12+I,-10^12-I,-10^12+I}};
need["planar factors, repeated, conjugate and close poles",
 And@@(reduce /@ poles) &&
 And@@Flatten[Table[Together[bf[p,x/t]-(1+(p-Conjugate[p])t/(x-p t))]===0,
             {ps,poles},{p,ps}]]];
need["one-sided exponential has the required Fourier sign",
 And@@Flatten[Table[With[{p=a+I b},
   Together[(-2 Abs[b t])/(Abs[b t]+I Sign[b t] (x-a t))-
                  (p-Conjugate[p]) t/(x-p t)]===0],
       {a,{-2,0,9}},{b,{-3,-1/10^10,1/10^10,7}},{t,{-2,-1/2,1/2,2}}]]];

(* The anisotropic row has weighted degree 4.
   Pair inside the tube tau=s+delta v. *)
row[s_,t_] := {s^2-t^2,I t s};
need["weighted homogeneity and opposite-frequency conjugation",
 Expand[row[l^2 s,l^2 t]-l^4 row[s,t]]==={0,0} &&
   ComplexExpand[Conjugate[row[s,t]]-row[s,-t]]==={0,0}];
scaled=Together[delta I t s/(s^2-t^2+I delta t s)/.t->s+delta v];
base=I s/(-2v+I s);
need["pairing limit and nonzero moments through order 24",
  Together[(scaled/.delta->0)-base]===0 &&
  And@@Table[Together[(D[base,{v,j}]/.v->0)-j!(2/(I s))^j]===0,{j,0,24}]];
need["parabolic test exponent and vanishing-order requirement",
 Resolve[ForAll[{d,m},d>=2 && 2m>=d-1,
  1+(d-1)/2==(d+1)/2 && 1+m>=(d+1)/2],Reals]];
Print["All checks passed."];
