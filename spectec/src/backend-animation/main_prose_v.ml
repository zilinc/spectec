open Il.Ast
open Il.Env
open Util.Source


let build_prose_rule_hint (env: Il.Env.t) =
  List.filter_map (fun hintdef ->
    match hintdef.it with
    | RuleH (relid', ruleid', hints) ->
      List.find_map (fun hint ->
        if hint.hintid.it = "no_prose" then Some (relid', ruleid') else None
      ) hints
    | _ -> None
  ) env.hints

let run il no_anf out_file =
  (* pp guarantees that the animation hints are used appropriately. *)
  let env, pp_dl = Main_animate.pp il false in
  let hints = build_prose_rule_hint env in
  let au_dl = Antiunify_v.au_dl pp_dl in
  (* let dl = Prose_gen_v.prose_gen_dl env au_dl hints no_anf in *)
  let dl = au_dl in
  (* Pretty-print the DL AST for debugging. *)
  let prose = Def.string_of_dl_script dl in
  (* let prose = Prose_print_v.text_prose_script dl in *)
  let chan = open_out out_file in
  Printf.fprintf chan "%s\n" prose;
  close_out chan
