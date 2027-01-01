(* Repeated types. Check symbolic centring with weights for four sites,
   comparing expanded pair scatter with the proposed matrix compression. *)
ClearAll["Global`*"];
check[name_,q_] := If[TrueQ[q],Print["PASS ",name],Print["FAIL ",name," ",q];Exit[1]];
w={1,1,a,b,c,d}; n=Total[w];
x={{p,0,0},{q,0,0},{0,1,0},{r,0,0},{0,0,1},{s,0,0}};
y={{u,0,0},{v,0,0},{f,0,0},{0,1,0},{g,0,0},{0,0,1}};
gram[X_,Y_]:=Transpose[X].(n DiagonalMatrix[w]-Outer[Times,w,w]).Y;
pairs[X_,Y_]:=Sum[w[[i]]w[[j]] Outer[Times,X[[i]]-X[[j]],Y[[i]]-Y[[j]]],{i,1,5},{j,i+1,6}];
zeroQ[M_]:=AllTrue[Flatten[M],Expand[#]===0&];
check["weighted scatter identities",And@@(zeroQ[gram@@#-pairs@@#]&/@{{x,x},{x,y},{y,y}})];
check["free cross block",zeroQ[gram[x,y][[2;;,2;;]]+Outer[Times,{a,c},{b,d}]]];
check["put largest group in linear scan", Reduce[k>=m>=1&&(k+1)(m+1)^2>(m+1)(k+1)^2,{k,m},Reals]===False];
