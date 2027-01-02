(* Exact finite models and exponent checks for the local recovery argument.
   A model verifies the moment identities, not the Fourier kernel estimates. *)
need[tag_,expr_] := If[TrueQ[expr],Print["PASS  ",tag],
   Print["FAILED  ",tag,"  ",InputForm[expr]];Abort[]];
(* Two rows, of weights 2 and 4 under (1,2), with complex coefficients.
   The negative argument in the test symbol cancels the integration sign. *)
rows[x_,y_] := {{x^2+I y,x^2-y},{I x^2 y-y^2,x^4}};
test[x_,y_]:=rows[-g x,-h y];
scale=DiagonalMatrix[{s^2,s^4}];
need["mixed weighted degrees and the two frequency signs",
 Expand[test[-s x,-s^2 y]-scale.rows[g x,h y]]===ConstantArray[0,{2,2}] &&
 Expand[test[s x,s^2 y]-scale.rows[g x,h y]]=!=ConstantArray[0,{2,2}]];
col=test[x,y].{u,v};
adj=ComplexExpand[Conjugate[col]];
left=adj/(adj.col);
need["row normalisation on an annulus away from zeros",
   Together[(left.Inverse[scale]).test[s x,s^2 y].{u,v}]===1 &&
   Expand[adj.col]=!=0];
(* Dual moments using the weight (1-x^2)^2(1-y^2)^2 on the unit box.
   This model uses a finite polynomial weight rather than a smooth bump. *)
mu[k_]:=If[OddQ[k],0,2/(1+k)-4/(3+k)+2/(5+k)];
gram[n_]:=Module[{bits,mat},
  bits=Select[Tuples[Range[0,n-1],2],Total[#]<n&];
  mat=Table[Times@@(mu /@ (a+b)),{a,bits},{b,bits}];
  mat.Inverse[mat]===IdentityMatrix[Length[bits]]];
need["dual moment matrices through degree seven",And@@Table[gram[k],{k,1,8}]];
cases={{1,1},{1,2},{2,3},{1,8},{7,3}};
need["rescaled moments cancel and unscaled first moments detect errors",
 And@@Flatten[Table[With[{w=l.p},8^w 8^(-w)==1 && 8^(-w)<=1/8 &&
        8^(-w) 8^(w+Total[l])=!=1],
   {l,cases},{p,Rest[Tuples[Range[0,8],2]]}]]];
(* Check the discount on the two successors by the root of the recurrence.
   If the discount on the delayed successor is omitted, a long lag defeats it. *)
need["short and delayed successors, delays one to sixty-four",
 And@@Table[1/8*4+4^k/(2*4^k)==1 && 1/8+1/(2*4^k)<=1/4 &&
    8^(-k*12)<=4^(-k)/2,{k,1,64}] && 1/8*4+4^3/8>1];
need["Dini tail summation for arbitrary finite masses",
  And@@Table[Expand[Sum[Sum[m[i],{i,k+1,n}],{k,0,n-1}]-
     Sum[i m[i],{i,0,n}]]===0,{n,1,18}]];
need["compact envelope exponent and tail under rescaling",
 Resolve[ForAll[{d,lam,ord,mass,order},d>=2 && lam>=1 && mass>=1 &&
    ord>d+(d+3)lam && order/2>mass+d+lam ord+3,
    d-ord+(d+2)lam<0 && d+lam ord+1-order/2< -mass-2],Reals]];
Print["All checks passed."];
