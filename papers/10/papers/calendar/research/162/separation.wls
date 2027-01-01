(* Moment gap for g in [0,1]. Exact symbolic checks on the written proof. *)
ClearAll["Global`*"];
check[name_,q_] := If[TrueQ[q],Print["PASS ",name],Print["FAIL ",name," ",q];Exit[1]];
av[f_] := 2/Pi Integrate[f,{u,0,Pi/2}];
c=4/(3Pi)-8/Pi^3;
check["upper endpoint integrals", FullSimplify[av[Cos[u]^3]-av[Cos[u]]^3==c]];
check["upper power counterexample", FullSimplify[c/8>c/16>0]];
(* Use the exact integrated binomial coefficients at the other endpoint. *)
poly[p_]:=Sum[(-h)^j Binomial[p,j] av[Cos[u]^(2j)],{j,0,2}];
check["lower coefficient",Normal[Series[poly[3/2]-poly[1/2]^3,{h,0,2}]]===3h^2/32];
check["shift derivatives",FullSimplify[
 D[(m+q)^(3/2),m]==3/2 Sqrt[m+q]&&D[Sqrt[m+q],m]==1/(2 Sqrt[m+q]),
 m>0&&q>=0]];
check["shift sign", Reduce[a>0&&a r>1&&3/2 a (1-a r)>=0,{a,r},Reals]===False];
check["simultaneous error propagation",
 Reduce[0<=l<=a<=u1<=1&&0<=p<=b<=v<=1&&(b-a^3<p-u1^3||b-a^3>v-l^3),
 {l,a,u1,p,b,v},Reals]===False];
