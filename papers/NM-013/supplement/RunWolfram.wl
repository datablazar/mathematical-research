(* Optional single-kernel replay from a local Mathematica session.
   Evaluate Get["/path/to/RunWolfram.wl"]. Each script uses a fresh
   symbol context. No changes to the working directory or user symbols. *)
Module[{root = DirectoryName[$InputFileName], files, expected, run, outputs},
  files = {"arc.wls", "Kernels.wls", "Products.wls", "Stress.wls",
           "Critical.wls", "Powers.wls", "Local.wls", "Annuli.wls",
           "Quotient.wls", "Spatial.wls"};
  expected = ReadString[FileNameJoin[{root, "expected", "wolfram.txt"}]];
  run[name_] := Module[{ctx, path, result, lines},
    ctx = "WaveCheck" <> StringDelete[CreateUUID[], "-"] <> "`";
    path = FileNameJoin[{root, name}];
    result = CheckAbort[Check[
      Block[{$Context = ctx, $ContextPath = {"System`"},
             Print = (Sow[StringJoin[ToString[#, OutputForm]& /@ {##}]]&)},
        Reap[Get[path]]
      ], $Failed], $Failed];
    If[result === $Failed || !MatchQ[result, {_, {{__String}}}],
       Return[$Failed]];
    lines = First[Last[result]];
    StringRiffle[Prepend[lines, name], "\n"] <> "\n"
  ];
  outputs = run /@ files;
  If[FreeQ[outputs, $Failed] &&
     StringJoin[outputs] === StringReplace[expected, "\r\n" -> "\n"],
    Print["PASS Wolfram replay, all ten scripts."]; True,
    Print["FAILED Wolfram replay. Check individual scripts and reference output."];
    $Failed]
]
