(* Opposite symbols, arc integral and independent finite Fourier controls. *)
need[test_] := If[!TrueQ[test], Print["FAILED ",test]; Abort[]];
need[Reduce[{x^2+y==0,x^2-y==0}, {x,y}, Reals] === (x==0 && y==0)];
need[Reduce[{x^2+y==0,x!=0}, {x,y}, Reals] =!= False];
Print["Joint zero only at the origin. One sign alone has nonzero zeros."];
value = Integrate[1/t,{t,1/m,1/4},Assumptions->m>4];
need[FullSimplify[value==Log[m/4],m>4]];
need[(Log[m/4]/.m->4)===0];
Print["Arc integral log(m/4) for m>4, vanishing at m=4."];
Do[
 left = Sum[z^j,{j,0,k-1}]*Sum[z^(-j),{j,0,k-1}]/k;
 right = Sum[(1-Abs[j]/k)*z^j,{j,1-k,k-1}];
 need[Together[left-right] === 0], {k,1,32}];
Print["Fejer coefficient identity passed through order 32."]
