(* Adjacent active edges within one row.  The shortcut charge costs
   the length of the middle interval in addition to the cycle deficit. *)
ClearAll["Global`*"];
check[tag_,q_] := If[TrueQ[q],Print["PASS ",tag],Print["FAIL ",tag];Exit[1]];
premise=H>=0 && 0<=s<1 && 0<=t<1 && s<=2H && t<=2H && s+t>=1+H;
check["active neighbours strictly above one half",
  Resolve[ForAll[{H,s,t},Implies[premise,s>1/2&&t>1/2]],Reals]];
check["projection of the local inequalities only, 1/3 <= H < 1",
  Reduce[Exists[{s,t},premise],H,Reals] === (1/3<=H<1) ||
  Resolve[ForAll[H,Equivalent[Exists[{s,t},premise],1/3<=H<1]],Reals]];
(* Three columns, L_i = 1/3 from three two-cell point anchors
   [1/3,1/3], [0,0]. A fourth row has unequal lengths. Verify all
   adjacent and reverse bounds and compute the actual slacks. *)
lo={10,5,0}/24; hi={13,8,18}/24;
slack=1/3-(lo-RotateLeft[hi]);
check["unequal lengths permit neighbouring active slacks below and above 1/2",
  hi-lo=={1/8,1/8,3/4} && Max[RotateLeft[lo]-hi]<=-1/3 &&
  slack=={1/4,7/8,7/8} && 0<slack[[1]]<1/2<slack[[2]]<1];
lambda=2 a/(d(2a+w)); p=(2a-w)/(2a+w);
check["occupancy and total price", Together[(1+p)/d-2lambda]===0&&
 Together[a(1-p)/d-w lambda]===0&&Together[lambda d (2a+w)-2a]===0];
check["proper run costs", Resolve[ForAll[{j,w},Implies[w>=2&&1<=j<=w-1,j w<=(j+1)(w-1)]],Reals]];
check["strict improvement for triples and larger",
 Resolve[ForAll[{d,w},Implies[d>w>=3,2(w-1)/(d(3w-2))<2/(3d)]],Reals]&&
 Resolve[ForAll[d,Implies[d>=3,2/(3d)<2(d-1)/(d(3d-4))]],Reals]];
Print["first four dimensions ",Table[Table[1-(lambda/.a->If[w==d,d,w-1]),{w,2,d}],{d,3,6}]];
