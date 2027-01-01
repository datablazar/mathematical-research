(* Direct interval checks for the seven-row certificate. No slack reduction.
   Domain: arbitrary real row and column offsets, closed intervals. *)
ClearAll["Global`*"];
check[expr_, label_] := If[TrueQ[expr], Print["PASS ", label],
   Print["FAIL ", label, " ", expr]; Exit[1]];
(* Cells numbered cyclically on the three anchors, then in reading order. *)
cells = {
 {1,1,32,192},{1,2,-96,0},{2,2,32,192},{2,3,-96,0},{3,3,32,192},{3,1,-96,0},
 {4,1,0,1},{4,2,-31,-30},{4,3,-62,32},
 {5,1,0,90},{5,2,58,61},{5,3,29,32},
 {6,1,0,7},{6,2,-25,57},{6,3,25,32},
 {7,1,0,15},{7,2,-17,-2},{7,3,-34,32}};
check[And @@ (#[[3]] < #[[4]] & /@ cells), "positive widths"];
xx = {x1,x2,x3,x4,x5,x6,x7}; yy = {y1,y2,y3};
eqs = (Function[{r,i,l,u}, l <= xx[[r]] - yy[[i]] <= u] @@@ cells);
(* For prescribed columns, require a single x per retained row. *)
fits[cols_, omit_] := With[{eq =
   And @@ (eqs[[Complement[Range[18],omit]]] /. Thread[yy -> cols])},
   TrueQ[Resolve[Exists[Evaluate[xx],eq],Reals]]];
deletions = {{0,0,32},{0,-32,-32},{0,32,0}};
check[Table[fits[deletions[[j]],Flatten[Position[cells[[All,2]],j]]],{j,3}] === ConstantArray[True,3],
   "all three column deletions"];
draws = {{0,-64,-32},{0,2,34},{0,32,-32},{0,32,-18}};
miss = {{1,7,10,13,16},{2,5,8,15},{3,9,11,14,17},{4,6,12,18}};
check[Sort[Flatten[miss]] === Range[18] && And @@ MapThread[fits,{draws,miss}],
   "four equal masses cover every cell at least three times"];
(* Any draw missing weight below 6 retains at least one of these
   whole-row families. Test raw inequalities, with no prescribed columns. *)
families = Join[{{1,2,3}},
   Flatten[Table[Append[p,j],{p,Subsets[Range[3],{2}]},{j,4,7}],1],
   Flatten[Table[Prepend[t,i],{t,Subsets[Range[4,7],{3}]},{i,3}],1]];
incompatible[rows_] := Module[{idx},
   idx = Select[Range[18],MemberQ[rows,cells[[#,1]]]&];
   Resolve[Exists[Evaluate[Join[xx,yy]], Evaluate[And @@ eqs[[idx]]]], Reals] === False];
check[Length[DeleteDuplicates[families]] == 25 && And @@ (incompatible /@ families),
   "25 infeasible families force missed weight >= 6 of 24"];
Print["Q = ",1-6/24];
