(* Verify signed asymptotic expansions symbolically. No numerics. *)
ClearAll["Global`*"];
check[expr_] := If[! TrueQ[expr], Print["failure ",expr]; Exit[2]];
Do[
 k=p+e;
 q=2p+Min[e,0];
 r=If[e==1,2h,d-2h];
 m=d p+e h;
 b=1/(2p+1);
 num=(d-r)*q/(2(q+1))+r*(q+1)/(2(q+2));
 check[Together[num-(d p b+e h b/(p+k+1))]==0];
 check[Together[(2d p^2+m)b^2-h b^2/(p+k+1)-num]==0];
 check[Expand[(k+c)*u^2-e*u*(p+u+c)-(p+c)u(u-e)]==0];
 lower=h*b^2*(1/(k+d^2/2)-1/(p+k+1));
 upper=h*b^2*((1+d/(p+Min[e,0]))/k-1/(p+k+1));
 gamma=1/(4(q+1)^2(q+2)^2);
 check[Together[lower/gamma-4h(p+1-d^2/2)(p+k+1)/(k+d^2/2)]==0];
 lims=Limit[(2p+1)^3 {lower,upper},p->Infinity];
 check[lims=={h,h}];
 Print["sign ", e, "  limits ",lims];
,{e,{-1,1}}];
Do[
 check[Together[1-1/(3+3a/(4a-2))-(11a-4)/(15a-6)]==0];
 check[Together[(11a-4)/(15a-6)-11/15-6/(15(15a-6))]==0];
,{1}];
Print["Padovan dual reduction and gap verified."];
