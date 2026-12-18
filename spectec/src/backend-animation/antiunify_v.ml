open Il.Ast
open Il.Print
open Il.Eq
open Il_util
open Def
open Util
open Source
open Lib.Fun
module Subst = Il.Subst


(* Error *)

(* It shadows the [error] function imported in [Il_util]. *)
let error at msg = Error.error at "animation/anti-unify" msg

let cannot_antiunify ?(at=no) e1 e2 = error at ("Cannot anti-unify " ^ string_of_exp e1 ^ " with " ^ string_of_exp e2)

(* For new variable names *)
let fresh_oracle = ref 0

let reset_oracle () = fresh_oracle := 0

let fresh_id ?(at=no) (oname: string option) : id =
  let i = !fresh_oracle in
  fresh_oracle := !fresh_oracle + 1;
  let name n onm = "__au" ^ string_of_int n ^
                   match onm with
                   | None -> ""
                   | Some nm -> "_" ^ nm
  in
  name i oname $ at

let rec au_exp exp1 exp2 : quant list * exp * Subst.t * Subst.t =
  (* FIXME(zilinc): maybe need to pass in the parameter type and re-annotate. *)
  match exp1.it, exp2.it with
  | _ when  eq_exp exp1 exp2 ->
    [], exp1, Subst.empty, Subst.empty
  | UnE (unop1, nt1, e1), UnE (unop2, nt2, e2) when unop1 = unop2 && nt1 = nt2 ->
    let (qs, e, s1, s2) = au_exp e1 e2 in
    let exp' = UnE (unop1, nt1, e) $$ no % exp1.note in
    qs, exp', s1, s2
  | BinE (binop1, nt1, e11, e12), BinE (binop2, nt2, e21, e22) when binop1 = binop2 && nt1 = nt2 ->
    let (qs1, e1, s11, s21) = au_exp e11 e21 in
    let (qs2, e2, s12, s22) = au_exp e12 e22 in
    let s1 = Subst.union s11 s12 in
    let s2 = Subst.union s21 s22 in
    let exp' = BinE (binop1, nt1, e1, e2) $$ no % exp1.note in
    qs1 @ qs2, exp', s1, s2
  | CmpE (cmpop1, nt1, e11, e12), CmpE (cmpop2, nt2, e21, e22) when cmpop1 = cmpop2 && nt1 = nt2 ->
    let (qs1, e1, s11, s21) = au_exp e11 e21 in
    let (qs2, e2, s12, s22) = au_exp e12 e22 in
    let s1 = Subst.union s11 s12 in
    let s2 = Subst.union s21 s22 in
    let exp' = CmpE (cmpop1, nt1, e1, e2) $$ no % exp1.note in
    qs1 @ qs2, exp', s1, s2
  | TupE es1, TupE es2 when List.length es1 = List.length es2 ->
    let (qss, es, s1s, s2s) = List.map2 au_exp es1 es2 |> Lib.List.unzip4 in
    let s1 = List.fold_left Subst.union Subst.empty s1s in
    let s2 = List.fold_left Subst.union Subst.empty s2s in
    let exp' = TupE es $$ no % exp1.note in
    List.concat qss, exp', s1, s2
  | ProjE (e1, i1), ProjE (e2, i2) when i1 = i2 ->
    let (qs, e, s1, s2) = au_exp e1 e2 in
    let exp' = ProjE (e, i1) $$ no % exp1.note in
    qs, exp', s1, s2
  | CaseE (mixop1, e1, _), CaseE (mixop2, e2, _) when eq_mixop mixop1 mixop2 ->
    let (qs, e, s1, s2) = au_exp e1 e2 in
    let exp' = CaseE (mixop1, e, Unchecked) $$ no % exp1.note in
    qs, exp', s1, s2
  | UncaseE (e1, mixop1), UncaseE (e2, mixop2) when eq_mixop mixop1 mixop2 ->
    let (qs, e, s1, s2) = au_exp e1 e2 in
    let exp' = UncaseE (e, mixop1) $$ no % exp1.note in
    qs, exp', s1, s2
  | OptE (Some e1), OptE (Some e2) ->
    let (qs, e, s1, s2) = au_exp e1 e2 in
    let exp' = OptE (Some e) $$ no % exp1.note in
    qs, exp', s1, s2
  | TheE e1, TheE e2 ->
    let (qs, e, s1, s2) = au_exp e1 e2 in
    let exp' = TheE e $$ no % exp1.note in
    qs, exp', s1, s2
  | StrE (efs1, _), StrE (efs2, _) when
    List.length efs1 = List.length efs2 &&
    List.for_all2 (fun (a1, _) (a2, _) -> eq_atom a1 a2) efs1 efs2 ->
    let (qss, efs, s1s, s2s) = List.map2 (fun (a, e1) (_, e2) ->
      let (qs, e, s1, s2) = au_exp e1 e2 in
      qs, (a, e), s1, s2
    ) efs1 efs2 |> Lib.List.unzip4 in
    let s1 = List.fold_left Subst.union Subst.empty s1s in
    let s2 = List.fold_left Subst.union Subst.empty s2s in
    let exp' = StrE (efs, Unchecked) $$ no % exp1.note in
    List.concat qss, exp', s1, s2
  | DotE (e1, atom1), DotE (e2, atom2) when eq_atom atom1 atom2 ->
    let (qs, e, s1, s2) = au_exp e1 e2 in
    let exp' = DotE (e, atom1) $$ no % exp1.note in
    qs, exp', s1, s2
  | CompE (e11, e12), CompE (e21, e22) ->
    let (qs1, e1, s11, s21) = au_exp e11 e21 in
    let (qs2, e2, s12, s22) = au_exp e12 e22 in
    let s1 = Subst.union s11 s12 in
    let s2 = Subst.union s21 s22 in
    let exp' = CompE (e1, e2) $$ no % exp1.note in
    qs1 @ qs2, exp', s1, s2
  | ListE es1, ListE es2 when List.length es1 = List.length es2 ->
    let (qss, es, s1s, s2s) = List.map2 au_exp es1 es2 |> Lib.List.unzip4 in
    let s1 = List.fold_left Subst.union Subst.empty s1s in
    let s2 = List.fold_left Subst.union Subst.empty s2s in
    let exp' = ListE es $$ no % exp1.note in
    List.concat qss, exp', s1, s2
  | LiftE e1, LiftE e2 ->
    let (qs, e, s1, s2) = au_exp e1 e2 in
    let exp' = LiftE e $$ no % exp1.note in
    qs, exp', s1, s2
  | MemE (e11, e12), MemE (e21, e22) ->
    let (qs1, e1, s11, s21) = au_exp e11 e21 in
    let (qs2, e2, s12, s22) = au_exp e12 e22 in
    let s1 = Subst.union s11 s12 in
    let s2 = Subst.union s21 s22 in
    let exp' = MemE (e1, e2) $$ no % exp1.note in
    qs1 @ qs2, exp', s1, s2
  | LenE e1, LenE e2 ->
    let (qs, e, s1, s2) = au_exp e1 e2 in
    let exp' = LenE e $$ no % exp1.note in
    qs, exp', s1, s2
  | CatE (e11, e12), CatE (e21, e22) ->
    let (qs1, e1, s11, s21) = au_exp e11 e21 in
    let (qs2, e2, s12, s22) = au_exp e12 e22 in
    let s1 = Subst.union s11 s12 in
    let s2 = Subst.union s21 s22 in
    let exp' = CatE (e1, e2) $$ no % exp1.note in
    qs1 @ qs2, exp', s1, s2
  | IdxE (e11, e12), IdxE (e21, e22) ->
    let (qs1, e1, s11, s21) = au_exp e11 e21 in
    let (qs2, e2, s12, s22) = au_exp e12 e22 in
    let s1 = Subst.union s11 s12 in
    let s2 = Subst.union s21 s22 in
    let exp' = IdxE (e1, e2) $$ no % exp1.note in
    qs1 @ qs2, exp', s1, s2
  | SliceE (e11, e12, e13), SliceE (e21, e22, e23) ->
    let (qs1, e1, s11, s21) = au_exp e11 e21 in
    let (qs2, e2, s12, s22) = au_exp e12 e22 in
    let (qs3, e3, s13, s23) = au_exp e13 e23 in
    let s1 = Subst.union (Subst.union s11 s12) s13 in
    let s2 = Subst.union (Subst.union s21 s22) s23 in
    let exp' = SliceE (e1, e2, e3) $$ no % exp1.note in
    qs1 @ qs2 @ qs3, exp', s1, s2
  | UpdE (e11, path1, e12), UpdE (e21, path2, e22) when compatible_path path1 path2 ->
    let (qsp, path, sp1, sp2) = au_path path1 path2 in
    let (qs1, e1, s11, s21) = au_exp e11 e21 in
    let (qs2, e2, s12, s22) = au_exp e12 e22 in
    let s1 = Subst.union (Subst.union s11 sp1) s12 in
    let s2 = Subst.union (Subst.union s21 sp2) s22 in
    let exp' = UpdE (e1, path, e2) $$ no % exp1.note in
    qs1 @ qsp @ qs2, exp', s1, s2
  | ExtE (e11, path1, e12), ExtE (e21, path2, e22) when compatible_path path1 path2 ->
    let (qsp, path, sp1, sp2) = au_path path1 path2 in
    let (qs1, e1, s11, s21) = au_exp e11 e21 in
    let (qs2, e2, s12, s22) = au_exp e12 e22 in
    let s1 = Subst.union (Subst.union s11 sp1) s12 in
    let s2 = Subst.union (Subst.union s21 sp2) s22 in
    let exp' = ExtE (e1, path, e2) $$ no % exp1.note in
    qs1 @ qsp @ qs2, exp', s1, s2
  | IfE (e11, e12, e13), IfE (e21, e22, e23) ->
    let (qs1, e1, s11, s21) = au_exp e11 e21 in
    let (qs2, e2, s12, s22) = au_exp e12 e22 in
    let (qs3, e3, s13, s23) = au_exp e13 e23 in
    let s1 = Subst.union (Subst.union s11 s12) s13 in
    let s2 = Subst.union (Subst.union s21 s22) s23 in
    let exp' = IfE (e1, e2, e3) $$ no % exp1.note in
    qs1 @ qs2 @ qs3, exp', s1, s2
  | CallE (id1, args1), CallE (id2, args2) when eq_id id1 id2 ->
    let au_exp_arg arg1 arg2 = match arg1.it, arg2.it with
    | ExpA e1, ExpA e2 ->
      let (qs, e, s1, s2) = au_exp e1 e2 in
      qs, ExpA e $ no, s1, s2
    | TypA _, TypA _ | DefA _, DefA _ | GramA _, GramA _ when eq_arg arg1 arg2 ->
      [], arg1, Subst.empty, Subst.empty
    | _ -> assert false
    in
    let (qss, args, s1s, s2s) = List.map2 au_exp_arg args1 args2 |> Lib.List.unzip4 in
    let s1 = List.fold_left Subst.union Subst.empty s1s in
    let s2 = List.fold_left Subst.union Subst.empty s2s in
    let exp' = CallE (id1, args) $$ no % exp1.note in
    List.concat qss, exp', s1, s2
  | IterE (e1, (iter1, xes1)), IterE (e2, (iter2, xes2)) when eq_iter iter1 iter2 ->
    let (qs, e, s1, s2) = au_exp e1 e2 in
    (* TODO: how to deal with the binding list??? *)
    let exp' = IterE (e, (iter1, xes1)) $$ no % exp1.note in
    qs, exp', s1, s2
  | CvtE (e1, nt11, nt12), CvtE (e2, nt21, nt22) when nt11 = nt21 && nt12 = nt22 ->
    let (qs, e, s1, s2) = au_exp e1 e2 in
    let exp' = CvtE (e, nt11, nt12) $$ no % exp1.note in
    qs, exp', s1, s2
  | SubE (e1, t11, t12), SubE (e2, t21, t22) when eq_typ t11 t21 && eq_typ t12 t22 ->
    let (qs, e, s1, s2) = au_exp e1 e2 in
    let exp' = SubE (e, t11, t12) $$ no % exp1.note in
    qs, exp', s1, s2
  | VarE _, VarE _
    (* We can't just do {v1 ↦ v2}, or simply to anti-unify v1 with an arbitrary expression exp2,
       because it will break if there's non-linear occurrences of v1 within an argument or across
       the function arguments.
    *)
  | BoolE _, BoolE _ | NumE _, NumE _| TextE _, TextE _
    (* Remember that the case where [exp1] and [exp2] are equal has been handled above. *)
  | _, _ ->
    (* All other cases that [exp1] and [exp2] are structurally different. *)
    let v = fresh_id None in
    let s1 = Subst.(add_varid empty v exp1) in
    let s2 = Subst.(add_varid empty v exp2) in
    [ExpP (v, exp1.note) $ no], varE ~note:exp1.note v.it, s1, s2

and compatible_path path1 path2 : bool =
  match path1.it, path2.it with
  | _, _ when eq_path path1 path2 -> true
  | IdxP (p1, _), IdxP (p2, _) when compatible_path p1 p2 -> true
  | SliceP (p1, _, _), SliceP (p2, _, _) when compatible_path p1 p2 -> true
  | DotP (p1, atom1), DotP (p2, atom2) when eq_atom atom1 atom2 && compatible_path p1 p2 -> true
  | _, _ -> false

and au_path path1 path2 : quant list * path * Subst.t * Subst.t =
  assert (compatible_path path1 path2);
  match path1.it, path2.it with
  | _, _ when eq_path path1 path2 -> ([], path1, Subst.empty, Subst.empty)
  | IdxP (p1, e1), IdxP (p2, e2) ->
    let (qsp, p, sp1, sp2) = au_path p1 p2 in
    let (qse, e, se1, se2) = au_exp e1 e2 in
    let s1 = Subst.union sp1 se1 in
    let s2 = Subst.union sp2 se2 in
    (qsp @ qse, IdxP (p, e) $$ no % path1.note, s1, s2)
  | SliceP (p1, e11, e12), SliceP (p2, e21, e22) ->
    let (qsp, p, sp1, sp2) = au_path p1 p2 in
    let (qs1, e1, s11, s21) = au_exp e11 e21 in
    let (qs2, e2, s12, s22) = au_exp e12 e22 in
    let s1 = Subst.union (Subst.union sp1 s11) s12 in
    let s2 = Subst.union (Subst.union sp2 s21) s22 in
    (qsp @ qs1 @ qs2, SliceP (p, e1, e2) $$ no % path1.note, s1, s2)
  | DotP (p1, atom1), DotP (p2, atom2) when eq_atom atom1 atom2 ->
    let (qs, p, s1, s2) = au_path p1 p2 in
    (qs, DotP (p, atom1) $$ no % path1.note, s1, s2)
  | _, _ -> assert false


(* Returns additional quantifiers.
   ENSURES: |returned list of substs| = |input exps|
*)
let au_exps exps : quant list * exp * Subst.t list =
  match exps with
  | []  -> error no ("No expression to anti-unify.")
  | e::es -> List.fold_left (fun (_, e1, substs) e2 ->
    let qs', au, s1, s2 = au_exp e1 e2 in
    qs', au, List.map (Subst.compose s1) substs @ [s2]
  ) ([], e, [Subst.empty]) es

let args_of_clause at (cl: clause) : exp list =
  let DefD (_, args, _, _) = cl.it in
  List.map (fun arg -> match arg.it with
  | ExpA e -> e
  | _ -> error arg.at ("Not an expression argument: " ^ string_of_arg arg)
  ) args

let sub_func_clause (aus: exp list) (new_qs : quant list) (subst: Subst.t) func_clause : func_clause =
  let (oid, ({ it = DefD (qs, args, exp, prems); _ } as cl)) = func_clause in
  let qs' = qs @ new_qs in  (* FIXME(zilinc): I suppose there will be problems with typechecking regarding dep-types and so on. *)
  let args' = List.map2 (fun arg au ->
    match arg.it with
    | ExpA a -> ExpA au $> arg  (* FIXME(zilinc): Same here; we need to re-infer the type I think. *)
    | _ -> error arg.at ("Non-expression argument in anti-unification.")
  ) args aus in
  let prems' = (subst.varid |> Subst.Map.to_list |> List.map (fun (x, e) -> eqPr (varE ~note:e.note x) e)) @ prems in
  (oid, DefD (qs', args', exp, prems') $> cl)

let au_func_def (fdef: func_def) : func_def =
  let (id, osubid, params, typ, fcs, opartial) = fdef.it in
  let argss = List.map (snd >.> args_of_clause at) fcs |> Lib.List.transpose in
  (* [argss] is in column-row order. *)
  let qss, aus, substss = List.map au_exps argss |> Lib.List.unzip3 in
  (* [qss] is per-argument (i.e. column). But it should be the same for all clauses.
     [substss] is in column-row order.
     [aus] is per-argument (i.e. column).
   *)
  let qs' = List.concat qss in
  (* Join the substitutions for each argument in the same clause;
     [substs] is per-clause (i.e. row).
   *)
  let substs = Lib.List.transpose substss |> List.map (List.fold_left Subst.union Subst.empty) in
  let fcs' = List.map2 (sub_func_clause aus qs') substs fcs in
  (id, osubid, params, typ, fcs', opartial) $> fdef

let au_def (def: dl_def) : dl_def =
  match def with
  | FuncDef ({ it = (id, _, _, _, _, _); _ } as fdef) when List.mem id.it Common.step_relids ->
    FuncDef (au_func_def fdef)
  | _ -> def

let au_dl (dl: dl_def list): dl_def list = List.map au_def dl
