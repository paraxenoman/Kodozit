(* Kodozit.Seos Formal Theory @ Paraxenoman *)

Require Import Kodozit.Utils.
Require Import Stdlib.Strings.String.
Require Import Stdlib.Lists.List.
Require Import ExtLib.Structures.Monad.
Import ListNotations.
Import MonadNotation.
Open Scope list_scope.
Open Scope string_scope.
Open Scope bool_scope.
Open Scope monad_scope.

Definition Name : Type := string.
Definition TypeName : Type := string.
Definition VarName : Type := string.
Definition elem : Type := string.

Inductive prim : Type :=
  | Prm_Left : prim
  | Prm_Right : prim.

Local Definition prim_beq (p1 p2 : prim) : bool :=
  match p1, p2 with
  | Prm_Left, Prm_Left => true
  | Prm_Right, Prm_Right => true
  | _, _ => false
  end.

Inductive source_term : Type :=
  | ST_Sort : nat -> source_term
  | ST_Hole : string -> source_term
  | ST_TRep : source_term -> source_term
  | ST_Unit : source_term
  | ST_Elem : elem -> source_term
  | ST_Prim : prim -> source_term
  | ST_Sing : source_term -> source_term
  | ST_Nat : source_term
  | ST_Prod : list source_term -> source_term
  | ST_Comb : TypeName -> list source_term -> source_term
  | ST_Map : list (source_term * source_term) -> source_term
  | SE_Abbr : Name -> source_term
  | SE_TRep : source_term -> source_term
  | SE_Unit : source_term
  | SE_Elem : elem -> source_term
  | SE_Prim : prim -> source_term
  | SE_Sing : source_term -> source_term
  | SE_Nat : nat -> source_term
  | SE_Prod : list source_term -> source_term
  | SE_Comb : source_term -> list source_term -> source_term
  | SE_Map : list (source_term * source_term) -> source_term
  | SE_App : source_term -> source_term -> source_term.

Definition source_type := source_term.
Definition source_expr := source_term.

Inductive core_term : Type :=
  | CT_Sort : nat -> core_term
  | CT_Hole : string -> core_term
  | CT_TRep : core_term -> core_term
  | CT_Unit : core_term
  | CT_Elem : elem -> core_term
  | CT_Prim : prim -> core_term
  | CT_Sing : core_term -> core_term
  | CT_Nat : core_term
  | CT_Prod : list core_term -> core_term
  | CT_Comb : TypeName -> list core_term -> core_term
  | CT_Map : list (core_term * core_term) -> core_term
  | CE_TRep : core_term -> core_term
  | CE_Unit : core_term
  | CE_Elem : elem -> core_term
  | CE_Prim : prim -> core_term
  | CE_Sing : core_term -> core_term
  | CE_Nat : nat -> core_term
  | CE_Prod : list core_term -> core_term
  | CE_Comb : core_term -> list core_term -> core_term
  | CE_Map : list (core_term * core_term) -> core_term
  | CE_App : core_term -> core_term -> core_term.

Definition core_type := core_term.
Definition core_expr := core_term.

Inductive value : Type :=
  | NT_Sort : nat -> value
  | NT_Hole : string -> value
  | NT_TRep : value -> value
  | NT_Unit : value
  | NT_Elem : elem -> value
  | NT_Prim : prim -> value
  | NT_Sing : value -> value
  | NT_Nat : value
  | NT_Prod : value -> value -> list value -> value
  | NT_Comb : TypeName -> list value -> value
  | NT_Map : list (value * value) -> value
  | NE_TRep : value -> value
  | NE_Unit : value
  | NE_Elem : elem -> value
  | NE_Prim : prim -> value
  | NE_Sing : value -> value
  | NE_Nat : nat -> value
  | NE_Prod : value -> value -> list value -> value
  | NE_Comb : value -> list value -> value
  | NE_Map : list (value * value) -> value.

Definition norm_type := value.

Inductive core_command : Type :=
  | CC_DeclCombVariant : 
      TypeName -> core_type -> list string -> list core_type -> core_command
  | CC_CloseCombType : TypeName -> core_command
  | CC_Eval : core_expr -> core_command.

Definition core_prog : Type :=
  list core_command.

Inductive source_command : Type :=
  | SC_NewAbbr : Name -> source_term -> source_command
  | SC_DeclCombVariant :
      TypeName -> source_type -> list string -> list source_type -> source_command
  | SC_CloseCombType : TypeName -> source_command
  | SC_Eval : source_term -> source_command.

Definition source_prog : Type :=
  list source_command.

Inductive NameKind : Type :=
  | NK_Abbr
  | NK_Comb.

Inductive error : Type :=
  | InternalErr_MatchingFuelExhausted : error
  | Err_NotImplemented : error
  | Err_UnboundAbbr : Name -> error
  | Err_UnboundHole : string -> error
  | Err_DuplicateAbbr : Name -> error
  | Err_InvalidApp : core_term -> core_term -> error
  | Err_NameKindMismatch : Name -> NameKind -> NameKind -> error
  | TypeErr_InvalidApp : norm_type -> norm_type -> error
  | TypeErr_UseHole : norm_type -> error
  | TypeErr_UndeclaredHole : Name -> error
  | TypeErr_DuplicateHoleName : Name -> error
  | TypeErr_DeclaredHoleNotUsed : Name -> error
  | TypeErr_DuplicateType : TypeName -> error
  | TypeErr_InvalidProd : core_term -> error
  | TypeErr_DuplicateMapKey : norm_type -> error
  | TypeErr_DuplicateMapPatternKey : norm_type -> error
  | TypeErr_HoleInMapPatternKey : norm_type -> error
  | TypeErr_ExpectedCombType : TypeName -> error
  | TypeErr_UnknownCombType : TypeName -> error
  | TypeErr_CloseUnknownComb : TypeName -> error
  | TypeErr_CombAlreadyClosed : TypeName -> error
  | TypeErr_DuplicateCombSignature : TypeName -> norm_type -> error
  | TypeErr_UsePrimInDeclCombParam : list norm_type -> error
  | TypeErr_UsePrimInDeclCombCtor : norm_type -> error
  | TypeErr_CombClosed : TypeName -> error
  | TypeErr_UnknownCombSignature : core_type -> error
  | TypeErr_Mismatch : norm_type -> norm_type -> error
  | TypeErr_ListMismatch : list norm_type -> list norm_type -> error
  | TypeErr_ExpectedTypeInstead : value -> error
  | CoreTypeErr_ExpectedTypeInstead : core_term -> error
  | CoreTypeErr_DuplicateMapKey : core_type -> error
  | ExprErr_InvalidProd : core_term -> error
  | ExprErr_ExpectedAbbr : Name -> error
  | ExprErr_InvalidApp : value -> value -> error
  | ExprErr_UseHole : core_type -> error.

Inductive result (A : Type) : Type :=
  | Ok : A -> result A
  | Err : error -> result A.

Arguments Ok {A} _.
Arguments Err {A} _.

#[global]
Instance Monad_result : Monad result :=
{ ret :=
    fun {A : Type} (x : A) =>
      Ok x;

  bind :=
    fun {A B : Type}
        (r : result A)
        (f : A -> result B) =>
      match r with
      | Ok x  => f x
      | Err e => Err e
      end
}.

Fixpoint map_result 
    {I R: Type}
    (f : I -> result R)
    (Ts : list I)
    : result (list R) :=
  match Ts with
  | [] => Ok []
  | T1 :: rest =>
      T1' <- f T1 ;;
      rest' <- map_result f rest ;;
      Ok (T1' :: rest')
  end.

Definition map_result_unit 
    {I R: Type}
    (f : I -> result R)
    (Ts : list I)
    : result unit :=
    _ <- map_result f Ts;;
    Ok tt.

Definition validate_pair
      {A : Type}
      (f : A -> result unit)
      (p : (A * A))
    : result unit :=
        _ <- f (fst p) ;; f (snd p).

Inductive TypeBinding : Type :=
  | BindCombType : TypeName -> norm_type -> list string -> list norm_type -> TypeBinding
  | CloseCombType : TypeName -> TypeBinding.

Definition type_context : Type := list TypeBinding.

Fixpoint value_beq (v1 v2 : value) : bool :=
  match v1, v2 with
  | NT_Sort n1, NT_Sort n2 => Nat.eqb n1 n2
  | NT_Hole X, NT_Hole Y => eqb X Y
  | NT_TRep t1, NT_TRep t2 => value_beq t1 t2
  | NT_Unit, NT_Unit => true
  | NT_Elem e1, NT_Elem e2 => String.eqb e1 e2
  | NT_Prim p1, NT_Prim p2 => prim_beq p1 p2
  | NT_Sing iv1, NT_Sing iv2 => value_beq iv1 iv2
  | NT_Nat, NT_Nat => true
  | NT_Prod T11 T12 Ts1, NT_Prod T21 T22 Ts2 =>
      value_beq T11 T21 &&
      value_beq T12 T22 &&
      list_eqb value_beq Ts1 Ts2
  | NT_Comb X Ts1, NT_Comb Y Ts2 => eqb X Y && list_eqb value_beq Ts1 Ts2
  | NT_Map entries1, NT_Map entries2 =>
      permutation_eqb
        (pair_eqb
          value_beq
          value_beq)
        entries1
        entries2
  | NE_Unit, NE_Unit => true
  | NE_TRep t1, NE_TRep t2 => value_beq t1 t2
  | NE_Elem e1, NE_Elem e2 => String.eqb e1 e2
  | NE_Prim p1, NE_Prim p2 => prim_beq p1 p2
  | NE_Sing iv1, NE_Sing iv2 => value_beq iv1 iv2
  | NE_Nat n1, NE_Nat n2 => Nat.eqb n1 n2
  | NE_Prod a1 b1 vs1, NE_Prod a2 b2 vs2 => 
      value_beq a1 a2 &&
      value_beq b1 b2 &&
      list_eqb value_beq vs1 vs2
  | NE_Comb ctor1 args1, NE_Comb ctor2 args2 =>
      value_beq ctor1 ctor2 && list_eqb value_beq args1 args2
  | NE_Map lst1, NE_Map lst2 =>
      permutation_eqb (pair_eqb value_beq value_beq) lst1 lst2
  | _, _ => false
  end.

Local Definition value_mem
    (T : value)
    (Ts : list value)
  : bool :=
  existsb (value_beq T) Ts.

Local Definition eval_app (a b : value) : result value :=
  match a, b with
  | NE_Prod x y _, NE_Prim Prm_Left => Ok x
  | NE_Prod _ x2 xs, NE_Prim Prm_Right => Ok (last xs x2)
  | NE_Comb ctor _, NE_Prim Prm_Left => Ok ctor
  | NE_Comb _ args, NE_Prim Prm_Right =>
      match args with
      | [] => Ok NE_Unit
      | [x] => Ok x
      | (x1 :: x2 :: xs) => Ok (NE_Prod x1 x2 xs)
      end
  | _, _ => Err (ExprErr_InvalidApp a b)
  end.

Local Fixpoint eval (tm : core_term) : result value :=
  let fix eval_map_entries
      (entries : list (core_term * core_term))
      {struct entries}
    : result (list (value * value)) :=
    match entries with
    | [] => Ok []
    | (K, V) :: rest =>
        K' <- eval K ;;
        V' <- eval V ;;
        rest' <- eval_map_entries rest ;;
        Ok ((K', V') :: rest')
    end
  in
  match tm with
  | CT_Sort u => Ok (NT_Sort u)
  | CT_Hole n => Ok (NT_Hole n)
  | CT_Unit => Ok NT_Unit
  | CT_TRep T1 =>
      T1N <- eval T1 ;;
      Ok (NT_TRep T1N)
  | CT_Elem e => Ok (NT_Elem e)
  | CT_Prim p => Ok (NT_Prim p)
  | CT_Sing e => 
    v <- eval e;;
    Ok (NT_Sing v)
  | CT_Nat => Ok NT_Nat
  | CT_Prod Ts =>
      match Ts with
      | [] => Ok NT_Unit
      | [T1] => Err (TypeErr_InvalidProd tm)
      | T1 :: T2 :: rest => 
          NT1 <- eval T1;;
          NT2 <- eval T2;;
          TsN <- map_result eval rest ;;
          Ok (NT_Prod NT1 NT2 TsN)
      end
  | CT_Comb tn Ts =>
      TsN <- map_result eval Ts ;;
      Ok (NT_Comb tn TsN)
  | CT_Map entries =>
      entriesN <- eval_map_entries entries ;;
      Ok (NT_Map entriesN)
  | CE_Unit => Ok NE_Unit
  | CE_TRep T1 =>
      T1N <- eval T1 ;;
      Ok (NE_TRep T1N)
  | CE_Elem e => Ok (NE_Elem e)
  | CE_Prim p => Ok (NE_Prim p)
  | CE_Sing e => 
    v <- eval e;;
    Ok (NE_Sing v)
  | CE_Nat n => Ok (NE_Nat n)
  | CE_Prod xs =>
      match xs with
      | [] => Ok NE_Unit
      | [y] => Err (ExprErr_InvalidProd tm)
      | y1 :: y2 :: ys => 
          ny1 <- eval y1;;
          ny2 <- eval y2;;
          nys <- map_result eval ys ;;
          Ok (NE_Prod ny1 ny2 nys)
      end
  | CE_Map entries =>
      entriesN <- eval_map_entries entries ;;
      Ok (NE_Map entriesN)
  | CE_Comb ctor args =>
          ctor_value <- eval ctor ;;
          arg_values <- map_result eval args ;;
          Ok (NE_Comb ctor_value arg_values)
  | CE_App a b => 
      va <- eval a;;
      vb <- eval b;;
      eval_app va vb
  end.

Local Fixpoint infer_map_entries
    (f : core_term -> result norm_type)
    (seen_keys : list norm_type)
    (entries : list (core_expr * core_expr))
    : result (list (norm_type * norm_type)) :=
    match entries with
    | [] => Ok []
    | (key, val) :: rest =>
        match f key with
        | Err e => Err e
        | Ok normalized_key_sort =>
            match normalized_key_sort with
            | NT_Sort _ =>
                normalized_key <- eval key;;
                if value_mem normalized_key seen_keys
                then Err (CoreTypeErr_DuplicateMapKey key)
                else
                  match f val with
                  | Err e => Err e
                  | Ok normalized_value_type =>
                      match
                        infer_map_entries f (normalized_key :: seen_keys) rest
                      with
                      | Err e => Err e
                      | Ok rest_types =>
                          Ok
                            ((normalized_key,
                              normalized_value_type)
                             :: rest_types)
                      end
                  end
            | _ => Err (CoreTypeErr_ExpectedTypeInstead key)
            end
        end
    end.

Local Definition type_subst : Type := list (string * norm_type).

Local Fixpoint type_hole_lookup (subst : type_subst) (X : string) : option norm_type :=
  match subst with
  | [] => None
  | (Y, T) :: rest =>
      if eqb X Y then Some T else type_hole_lookup rest X
  end.

Local Fixpoint value_contains_hole
    (T : norm_type)
  : bool :=
  match T with
  | NT_Sort _ => false
  | NT_Hole _ => true
  | NT_TRep T1 =>
      value_contains_hole T1
  | NT_Elem _ => false
  | NT_Prim _ => false
  | NT_Unit => false
  | NT_Sing v => value_contains_hole v
  | NT_Nat => false
  | NT_Prod T1 T2 rest => existsb value_contains_hole (T1 :: T2 :: rest)
  | NT_Comb _ args => existsb value_contains_hole args
  | NT_Map entries =>
      existsb
        (fun entry =>
           let '(K, V) := entry in
           value_contains_hole K || value_contains_hole V)
        entries
  | NE_Unit => false
  | NE_TRep T1 =>
      value_contains_hole T1
  | NE_Elem _ => false
  | NE_Prim _ => false
  | NE_Sing v => value_contains_hole v
  | NE_Nat _ => false
  | NE_Prod v1 v2 rest => existsb value_contains_hole (v1 :: v2 :: rest)
  | NE_Comb ctor args => value_contains_hole ctor || existsb value_contains_hole args
  | NE_Map entries =>
      existsb
        (fun entry =>
           let '(K, V) := entry in
           value_contains_hole K || value_contains_hole V)
        entries
  end.

Local Fixpoint find_duplicate_map_key
    (seen_keys : list norm_type)
    (entries : list (norm_type * norm_type))
  : option norm_type :=
  match entries with
  | [] => None
  | (key, _) :: rest =>
      if value_mem key seen_keys then
        Some key
      else
        find_duplicate_map_key
          (key :: seen_keys)
          rest
  end.

Local Fixpoint match_norm_type_fuel
    (fuel : nat)
    (subst : type_subst)
    (ptrn actual : norm_type)
  : result type_subst :=
  let fix match_list_elements
      (fuel' : nat)
      (ptrns_orig actuals_orig : list norm_type)
      (subst0 : type_subst)
      (ptrns0 actuals0 : list norm_type)
      {struct ptrns0}
      : result type_subst :=
      match ptrns0, actuals0 with
      | [], [] => Ok subst0
      | ptrn0 :: ptrn_rest, actual0 :: actual_rest =>
          match match_norm_type_fuel fuel' subst0 ptrn0 actual0 with
          | Err e => Err e
          | Ok subst1 =>
              match_list_elements
                  fuel' ptrns_orig actuals_orig subst1 ptrn_rest actual_rest
          end
      | _, _ => Err (TypeErr_ListMismatch ptrns_orig actuals_orig)
      end
  in
  let fix find_and_remove_map_entry
      (ptrn_key : norm_type)
      (actual_entries : list (norm_type * norm_type))
      {struct actual_entries}
      : option (norm_type * list (norm_type * norm_type)) :=
      match actual_entries with
      | [] => None
      | (actual_key, actual_value) :: actual_rest =>
          if value_beq ptrn_key actual_key then
            Some (actual_value, actual_rest)
          else
            match
              find_and_remove_map_entry ptrn_key actual_rest
            with
            | None => None
            | Some (found_value, remaining_entries) =>
                Some (found_value, (actual_key, actual_value) :: remaining_entries)
            end
      end
  in
  let fix match_map_subset
      (fuel' : nat)
      (ptrn_map_orig actual_map_orig :
         list (norm_type * norm_type))
      (subst0 : type_subst)
      (ptrn_entries actual_entries :
         list (norm_type * norm_type))
      {struct ptrn_entries}
      : result type_subst :=
      match ptrn_entries with
      | [] => Ok subst0
      | (ptrn_key, ptrn_value) :: ptrn_rest =>
          if value_contains_hole ptrn_key then
            Err (TypeErr_HoleInMapPatternKey  ptrn_key)
          else
            match
              find_and_remove_map_entry ptrn_key actual_entries
            with
            | None => 
                Err
                  (TypeErr_Mismatch
                     (NT_Map ptrn_map_orig)
                     (NT_Map actual_map_orig))
            | Some (actual_value, actual_rest) =>
                match
                  match_norm_type_fuel fuel' subst0 ptrn_value actual_value
                with
                | Err e => Err e
                | Ok subst1 =>
                    match_map_subset
                      fuel'
                      ptrn_map_orig
                      actual_map_orig
                      subst1
                      ptrn_rest
                      actual_rest
                end
            end
      end
  in
  match fuel with
  | 0 => Err InternalErr_MatchingFuelExhausted
  | S fuel' =>
    if value_contains_hole actual then
      Err (TypeErr_UseHole actual)
    else
      match ptrn with
      | NT_Sort u1 =>
          match actual with
          | NT_Sort u2 =>
              if Nat.eqb u1 u2 then
                Ok subst
              else
                Err (TypeErr_Mismatch ptrn actual)
          | _ => Err (TypeErr_Mismatch ptrn actual)
          end
      | NT_Nat => 
          match actual with
          | NT_Nat => Ok subst
          | _ => Err (TypeErr_Mismatch ptrn actual)
          end
      | NT_Sing pv => 
          match actual with
          | NT_Sing av =>
              match_norm_type_fuel fuel' subst pv av
          | _ => Err (TypeErr_Mismatch ptrn actual)
          end
      | NT_Hole X =>
          match type_hole_lookup subst X with
          | Some T =>
              if value_beq T actual then
                Ok subst
              else
                Err (TypeErr_Mismatch T actual)
          | None =>
              Ok ((X, actual) :: subst)
          end
      | NT_TRep ptrn1 =>
          match actual with
          | NT_TRep actual1 =>
              match_norm_type_fuel fuel' subst ptrn1 actual1
          | _ => Err (TypeErr_Mismatch ptrn actual)
          end
      | NT_Elem e1 =>
          match actual with
          | NT_Elem e2 =>
              if eqb e1 e2 then
                Ok subst
              else
                Err (TypeErr_Mismatch ptrn actual)
          | _ => Err (TypeErr_Mismatch ptrn actual)
          end
      | NT_Prim p1 =>
          match actual with
          | NT_Prim p2 =>
              if prim_beq p1 p2 then
                Ok subst
              else
                Err (TypeErr_Mismatch ptrn actual)
          | _ => Err (TypeErr_Mismatch ptrn actual)
          end
      | NT_Unit => 
          match actual with
          | NT_Unit => Ok subst
          | _ => Err (TypeErr_Mismatch ptrn actual)
          end
      | NT_Prod ptrn1 ptrn2 ptrn_rest =>
          match actual with
          | NT_Prod actual1 actual2 actual_rest =>
              let ptrn_args :=
                ptrn1 :: ptrn2 :: ptrn_rest
              in
              let actual_args :=
                actual1 :: actual2 :: actual_rest
              in
              match_list_elements
                fuel'
                ptrn_args
                actual_args
                subst
                ptrn_args
                actual_args

          | _ => Err (TypeErr_Mismatch ptrn actual)
          end
      | NT_Comb ptrn_name ptrn_args =>
          match actual with
          | NT_Comb actual_name actual_args =>
              if eqb ptrn_name actual_name then
                match_list_elements
                  fuel'
                  ptrn_args
                  actual_args
                  subst
                  ptrn_args
                  actual_args
              else
                Err (TypeErr_Mismatch ptrn actual)
          | _ => Err (TypeErr_Mismatch ptrn actual)
          end
      | NT_Map ptrn_entries =>
          match actual with
          | NT_Map actual_entries =>
              match find_duplicate_map_key [] ptrn_entries with
              | Some duplicate_key =>
                  Err
                    (TypeErr_DuplicateMapPatternKey duplicate_key)
              | None =>
                  match find_duplicate_map_key [] actual_entries with
                  | Some duplicate_key =>
                      Err (TypeErr_DuplicateMapKey duplicate_key)

                  | None =>
                      match_map_subset
                        fuel'
                        ptrn_entries
                        actual_entries
                        subst
                        ptrn_entries
                        actual_entries
                  end
              end

          | _ => Err (TypeErr_Mismatch ptrn actual)
          end
      | NE_Unit => 
          match actual with
          | NE_Unit => Ok subst
          | _ => Err (TypeErr_Mismatch ptrn actual)
          end
      | NE_TRep ptrn1 =>
          match actual with
          | NE_TRep actual1 =>
              match_norm_type_fuel fuel' subst ptrn1 actual1
          | _ => Err (TypeErr_Mismatch ptrn actual)
          end
      | NE_Elem e1 =>
          match actual with
          | NE_Elem e2 => 
              if eqb e1 e2 then Ok subst 
              else Err (TypeErr_Mismatch ptrn actual)
          | _ => Err (TypeErr_Mismatch ptrn actual)
          end
      | NE_Prim p1 =>
          match actual with
          | NE_Prim p2 => 
              if prim_beq p1 p2 then Ok subst 
              else Err (TypeErr_Mismatch ptrn actual)
          | _ => Err (TypeErr_Mismatch ptrn actual)
          end
      | NE_Sing pv =>
          match actual with
          | NE_Sing av => 
              match_norm_type_fuel fuel' subst pv av
          | _ => Err (TypeErr_Mismatch ptrn actual)
          end
      | NE_Nat n1 =>
          match actual with
          | NE_Nat n2 => 
              if Nat.eqb n1 n2 then Ok subst 
              else Err (TypeErr_Mismatch ptrn actual)
          | _ => Err (TypeErr_Mismatch ptrn actual)
          end
      | NE_Prod ptrn1 ptrn2 ptrn_rest =>
          match actual with
          | NE_Prod actual1 actual2 actual_rest =>
              let ptrn_args :=
                ptrn1 :: ptrn2 :: ptrn_rest
              in
              let actual_args :=
                actual1 :: actual2 :: actual_rest
              in
              match_list_elements
                fuel'
                ptrn_args
                actual_args
                subst
                ptrn_args
                actual_args
          | _ => Err (TypeErr_Mismatch ptrn actual)
          end
      | NE_Comb ptrn_ctor ptrn_args =>
          match actual with
          | NE_Comb actual_ctor actual_args =>
              if negb (value_beq ptrn_ctor actual_ctor) then
                Err (TypeErr_Mismatch ptrn_ctor actual_ctor)
              else
                match_list_elements
                  fuel'
                  ptrn_args
                  actual_args
                  subst
                  ptrn_args
                  actual_args
          | _ => Err (TypeErr_Mismatch ptrn actual)
          end
      | NE_Map ptrn_entries =>
          match actual with
          | NE_Map actual_entries =>
              match find_duplicate_map_key [] ptrn_entries with
              | Some duplicate_key =>
                  Err
                    (TypeErr_DuplicateMapPatternKey duplicate_key)
              | None =>
                  match find_duplicate_map_key [] actual_entries with
                  | Some duplicate_key =>
                      Err (TypeErr_DuplicateMapKey duplicate_key)
                  | None =>
                      match_map_subset
                        fuel'
                        ptrn_entries
                        actual_entries
                        subst
                        ptrn_entries
                        actual_entries
                  end
              end
          | _ => Err (TypeErr_Mismatch ptrn actual)
          end
      end
  end.

Local Fixpoint norm_type_size
    (T : norm_type)
  : nat :=
  let fix type_list_size
      (Ts : list norm_type)
    : nat :=
    match Ts with
    | [] => 0
    | T1 :: rest =>
        norm_type_size T1 +
        type_list_size rest
    end
  in
  let fix map_entries_size
      (entries : list (norm_type * norm_type))
    : nat :=
    match entries with
    | [] => 0
    | (K, V) :: rest =>
        norm_type_size K +
        norm_type_size V +
        map_entries_size rest
    end
  in
  match T with
  | NT_Sort _ => 1
  | NT_Hole _ => 1
  | NT_TRep T1 => S (norm_type_size T1)
  | NT_Elem _ => 1
  | NT_Prim _ => 1
  | NT_Unit => 1
  | NT_Sing v => S (norm_type_size v)
  | NT_Nat => 1
  | NT_Prod T1 T2 rest =>
      S
        (norm_type_size T1 +
         norm_type_size T2 +
         type_list_size rest)
  | NT_Comb _ args => S (type_list_size args)
  | NT_Map entries => S (map_entries_size entries)
  | NE_TRep T1 => S (norm_type_size T1)
  | NE_Unit => 1
  | NE_Elem _ => 1
  | NE_Prim _ => 1
  | NE_Sing v => S (norm_type_size v)
  | NE_Nat _ => 1
  | NE_Prod v1 v2 rest =>
      S
        (norm_type_size v1 +
         norm_type_size v2 +
         type_list_size rest)
  | NE_Comb ctor args => 
      S (norm_type_size ctor + type_list_size args)
  | NE_Map entries => S (map_entries_size entries)
  end.

Definition match_norm_type
    (subst : type_subst)
    (ptrn actual : norm_type)
  : result type_subst :=
  match_norm_type_fuel 
      (S (norm_type_size ptrn + norm_type_size actual)) subst ptrn actual.

Local Fixpoint match_norm_type_list_aux
    (subst : type_subst)
    (ptrns actuals : list norm_type)
    (original_ptrns original_actuals :
       list norm_type)
    {struct ptrns}
  : result type_subst :=
  match ptrns, actuals with
  | [], [] => Ok subst
  | ptrn :: ptrn_rest,
    actual :: actual_rest =>
      subst' <-
        match_norm_type subst ptrn actual ;;
      match_norm_type_list_aux
        subst'
        ptrn_rest
        actual_rest
        original_ptrns
        original_actuals
  | _, _ =>
      Err
        (TypeErr_ListMismatch original_ptrns original_actuals)
  end.

Definition match_norm_type_list
    (subst : type_subst)
    (ptrns actuals : list norm_type)
  : result type_subst :=
  match_norm_type_list_aux
    subst
    ptrns
    actuals
    ptrns
    actuals.

Local Fixpoint normal_type_comb_lookup
    (Gamma : type_context)
    (ctor : norm_type)
    {struct Gamma}
  : option (TypeName * norm_type * list string * list norm_type) :=
  match Gamma with
  | [] => None
  | BindCombType TN defctor holenames defargs :: rest =>
      if value_beq ctor defctor then
        Some (TN, defctor, holenames, defargs)
      else
        normal_type_comb_lookup rest ctor
  | _ :: rest => normal_type_comb_lookup rest ctor
  end.

Local Definition infer_comb_type_decl_info
      (f : type_context -> core_expr -> result norm_type)
      (Gamma0 : type_context)
      (ctor : core_expr)
      : result (TypeName * norm_type * list string * list norm_type) :=
      match f Gamma0 ctor with
      | Err e => Err e
      | Ok ctortype =>
          match normal_type_comb_lookup Gamma0 ctortype with
          | None => Err (TypeErr_UnknownCombSignature ctor)
          | Some (tn, declared_ctor_type, holenames, argsptrn) =>
              Ok (tn, declared_ctor_type, holenames, argsptrn)
          end
      end.

Local Fixpoint holenames_in_subst_lookup
    (holenames : list string)
    (subst : type_subst)
  : result (list norm_type) :=
  match holenames with
  | [] => Ok []
  | X :: rest =>
      match type_hole_lookup subst X with
      | None => Err (Err_UnboundHole X)
      | Some T =>
          Ts <- holenames_in_subst_lookup rest subst ;;
          Ok (T :: Ts)
      end
  end.

Local Definition infer_comb_type_info
      (f : type_context -> core_expr -> result norm_type)
      (Gamma0 : type_context)
      (ctor : core_expr) 
      (arglst : list core_expr)
      : result (TypeName * norm_type * list norm_type * list norm_type) :=
  decl_info <- infer_comb_type_decl_info f Gamma0 ctor ;;
  let '(tn, ctortype, holenames, argsptrn) := decl_info in
  argtypes <- map_result (f Gamma0) arglst ;;
  argsubst <- match_norm_type_list [] argsptrn argtypes ;;
  typeargs <- holenames_in_subst_lookup holenames argsubst ;;
  Ok (tn, ctortype, typeargs, argtypes).

Local Definition infer_comb_prim_app
      (f : type_context -> core_expr -> result norm_type)
      (Gamma : type_context)
      (ctor : core_expr)
      (arglst : list core_expr)
      (prm : prim)
      : result norm_type :=
  info <- infer_comb_type_info f Gamma ctor arglst ;;
  let '(_, ctortype, _, argtypes) := info in
  match prm with
  | Prm_Left => Ok ctortype
  | Prm_Right =>
      match argtypes with
      | [] => Ok NT_Unit
      | [x] => Ok x
      | x1 :: x2 :: xs => Ok (NT_Prod x1 x2 xs)
      end
  end.

Local Definition infer_type_app
    (aty bty : norm_type)
  : result norm_type :=
  match aty, bty with
  | NT_Prod x _ _, NT_Prim Prm_Left =>
      Ok x
  | NT_Prod _ x2 xs, NT_Prim Prm_Right =>
      Ok (last xs x2)
  | _, _ =>
      Err (TypeErr_InvalidApp aty bty)
  end.

Fixpoint infer_value_sort_level (nt : value) : nat :=
    let infer_pair_sort_level (p : (value * value)) : nat :=
      max (infer_value_sort_level (fst p)) (infer_value_sort_level (snd p))
    in
    match nt with
    | NT_Sort u => S u
    | NT_Hole _ => 0
    | NT_Unit => 0
    | NT_Elem _ => 0
    | NT_Prim _ => 0
    | NT_Nat => 0
    | NT_TRep t => infer_value_sort_level t
    | NT_Sing v => infer_value_sort_level v
    | NT_Prod x1 x2 xs => list_max (map infer_value_sort_level (x1 :: x2 :: xs))
    | NT_Comb _ xs =>
        match xs with
        | [] => 0
        | xs => list_max (map infer_value_sort_level xs)
        end
    | NT_Map xs =>
        match xs with
        | [] => 0
        | xs => list_max (map infer_pair_sort_level xs)
        end
    | NE_TRep t => infer_value_sort_level t
    | NE_Unit => 0
    | NE_Elem _ => 0
    | NE_Prim _ => 0
    | NE_Sing v => infer_value_sort_level v
    | NE_Nat _ => 0
    | NE_Prod x1 x2 xs => list_max (map infer_value_sort_level (x1 :: x2 :: xs))
    | NE_Comb ctor args =>
        let ctor_level := infer_value_sort_level ctor in
        match args with
        | [] => ctor_level
        | _ =>
            Nat.max
              ctor_level
              (list_max (map infer_value_sort_level args))
        end
    | NE_Map xs =>
        match xs with
        | [] => 0
        | xs => list_max (map infer_pair_sort_level xs)
        end
    end.

Local Definition infer_sing_sort (t : value) := Ok (NT_Sort (infer_value_sort_level t)).

Local Fixpoint infer_prod_sort
    (f : core_term -> result norm_type)
    (level : nat)
    (entries : list core_type)
    {struct entries}
  : result norm_type :=
  match entries with
  | [] => Ok (NT_Sort level)
  | t :: rest =>
      tyt <- f t ;;
      match tyt with
      | NT_Sort u =>
          infer_prod_sort f (Nat.max level u) rest
      | other => Err (TypeErr_ExpectedTypeInstead other)
      end
  end.

Local Fixpoint infer_map_sort
    (f : core_term -> result norm_type)
    (seen_key_types : list norm_type)
    (level : nat)
    (entries : list (core_type * core_type))
    {struct entries}
  : result norm_type :=
  match entries with
  | [] => Ok (NT_Sort level)
  | (k, v) :: rest =>
      k_sort <- f k ;;
      match k_sort with
      | NT_Sort k_level =>
          nk <- eval k ;;
          if value_mem nk seen_key_types then
            Err (TypeErr_DuplicateMapKey nk)
          else
            v_sort <- f v ;;
            match v_sort with
            | NT_Sort v_level =>
                infer_map_sort
                  f
                  (nk :: seen_key_types)
                  (Nat.max level (Nat.max k_level v_level))
                  rest
            | other =>
                Err (TypeErr_ExpectedTypeInstead other)
            end
      | other =>
          Err (TypeErr_ExpectedTypeInstead other)
      end
  end.

Local Fixpoint comb_type_declared (Gamma : type_context) (TN : TypeName) : bool :=
  match Gamma with
  | [] => false
  | BindCombType TN' _ _ _ :: rest =>
      if eqb TN TN' then true else comb_type_declared rest TN
  | _ :: rest => comb_type_declared rest TN
  end.

Fixpoint infer
    (Gamma : type_context)
    (tm : core_term)
    {struct tm}
  : result norm_type :=
  match tm with
  | CT_Sort u => Ok (NT_Sort (S u))
  | CT_Hole n => Err (TypeErr_UseHole (NT_Hole n))
  | CT_Unit => Ok (NT_Sort 0)
  | CT_Elem _ => Ok (NT_Sort 0)
  | CT_Prim _ => Ok (NT_Sort 0)
  | CT_Sing e =>
      _ <- infer Gamma e;;
      v <- eval e;;
      infer_sing_sort v
  | CT_TRep t => 
        tyt <- infer Gamma t;;
        match tyt with
        | NT_Sort s => Ok (NT_Sort s)
        | _ => Err (CoreTypeErr_ExpectedTypeInstead t)
        end
  | CT_Nat => Ok (NT_Sort 0)
  | CT_Prod xs => 
      match xs with
      | [] => Ok (NT_Sort 0)
      | [y] => Err (TypeErr_InvalidProd tm)
      | y1 :: y2 :: ys => infer_prod_sort (infer Gamma) 0 xs
      end
  | CT_Comb tn xs =>
    if comb_type_declared Gamma tn then
      infer_prod_sort (infer Gamma) 0 xs
    else
      Err (TypeErr_UnknownCombType tn)
  | CT_Map xs => infer_map_sort (infer Gamma) [] 0 xs
  | CE_Unit => Ok NT_Unit
  | CE_TRep t =>
      TN <- infer Gamma t;;
      match TN with
      | NT_Sort _ => 
          T <- eval t;;
          if value_contains_hole T then
              Err (ExprErr_UseHole tm)
          else
              Ok (NT_TRep T)
      | _ => Err (CoreTypeErr_ExpectedTypeInstead t)
      end
  | CE_Elem e => Ok (NT_Elem e)
  | CE_Prim p => Ok (NT_Prim p)
  | CE_Sing e => 
    _ <- infer Gamma e;;
    v <- eval e;;
    if value_contains_hole v then
      Err (TypeErr_UseHole v)
    else
      Ok (NT_Sing v)
  | CE_Nat _ => Ok NT_Nat
  | CE_Prod xs => 
      match xs with
      | [] => Ok NT_Unit
      | [y] => Err (ExprErr_InvalidProd tm)
      | y1 :: y2 :: ys => 
          ny1 <- infer Gamma y1;;
          ny2 <- infer Gamma y2;;
          nys <- map_result (infer Gamma) ys ;;
          Ok (NT_Prod ny1 ny2 nys)
      end 
  | CE_Comb ctor arglst =>
      match infer_comb_type_info infer Gamma ctor arglst with
      | Err e => Err e
      | Ok (tn, _, typeargs, _) => 
            let trep_replace (T : norm_type) : norm_type :=
                match T with
                | NT_TRep T1 => T1
                | _ => T
                end
            in
            Ok (NT_Comb tn (map trep_replace typeargs))
      end
  | CE_Map entries =>
      entry_types <- infer_map_entries (infer Gamma) [] entries ;;
      Ok (NT_Map entry_types)
  | CE_App a b =>
      match a, b with
      | CE_Comb ctor arglst, CE_Prim prm =>
          infer_comb_prim_app infer Gamma ctor arglst prm
      | _, _ =>
          ta <- infer Gamma a ;;
          tb <- infer Gamma b ;;
          infer_type_app ta tb
      end
  end.

Definition eval_typed
    (Gamma : type_context)
    (tm : core_term)
  : result (value * norm_type) :=
    T <- infer Gamma tm ;;
    v <- eval tm ;;
    Ok (v, T).

Record machine_state : Type := {
  ms_type_ctx : type_context;
  ms_last_type : norm_type;
  ms_last_value : value
}.

Local Definition initial_state : machine_state :=
  {| ms_type_ctx := [];
     ms_last_type := NT_Unit;
     ms_last_value := NE_Unit |}.

Local Definition def_context : Type := list (Name * NameKind * core_term).

Local Fixpoint lookup_def
    (ctx : def_context)
    (X : Name)
  : option (NameKind * core_term) :=
  match ctx with
  | [] => None
  | (Y, K, T) :: rest =>
      if eqb X Y then Some (K, T) else lookup_def rest X
  end.

Local Definition def_declared
    (ctx : def_context)
    (X : Name)
  : bool :=
  match lookup_def ctx X with
  | Some _ => true
  | None => false
  end.

Record elaboration_state : Type := {
  es_defs : def_context;
}.

Local Definition initial_elaboration_state : elaboration_state :=
  {| es_defs := [] |}.

Record elaborated_command : Type := {
  ec_elaboration_state : elaboration_state;
  ec_core_command : option core_command
}.

Local Fixpoint elaborate_term
    (ctx : def_context)
    (e : source_term)
    {struct e}
  : result core_term :=
  let fix elaborate_term_list
      (es : list source_term)
      : result (list core_term) :=
      match es with
      | [] => Ok []
      | e1 :: rest =>
          e1' <- elaborate_term ctx e1 ;;
          rest' <- elaborate_term_list rest ;;
          Ok (e1' :: rest')
      end
  in
  let fix elaborate_entries
      (entries : list (source_term * source_term))
      : result (list (core_term * core_term)) :=
      match entries with
      | [] => Ok []
      | (K, V) :: rest =>
          K' <- elaborate_term ctx K ;;
          V' <- elaborate_term ctx V ;;
          rest' <- elaborate_entries rest ;;
          Ok ((K', V') :: rest')
      end
  in
  match e with
  | ST_Sort u => Ok (CT_Sort u)
  | ST_Hole n => Ok (CT_Hole n)
  | ST_TRep T1 =>
      T1' <- elaborate_term ctx T1 ;;
      Ok (CT_TRep T1')
  | ST_Unit => Ok CT_Unit
  | ST_Elem e => Ok (CT_Elem e)
  | ST_Prim p => Ok (CT_Prim p)
  | ST_Sing e => 
      ee <- elaborate_term ctx e;;
      Ok (CT_Sing ee)
  | ST_Nat => Ok CT_Nat
  | ST_Prod xs => 
      xs' <- elaborate_term_list xs ;;
      Ok (CT_Prod xs')
  | ST_Comb tn xs =>
      match lookup_def ctx tn with
      | Some (NK_Comb, _ ) =>
          xs' <- elaborate_term_list xs ;;
          Ok (CT_Comb tn xs')
      | Some (NK_Abbr, _ ) =>
          Err (TypeErr_ExpectedCombType tn)
      | None =>
          Err (TypeErr_UnknownCombType tn)
      end
  | ST_Map xs =>
      xs' <- elaborate_entries xs;;
      Ok (CT_Map xs')
  | SE_Abbr X =>
      match lookup_def ctx X with
      | None => Err (Err_UnboundAbbr X)
      | Some (NK_Comb, _) => Err (Err_NameKindMismatch X NK_Comb NK_Abbr)
      | Some (NK_Abbr, e') => Ok e'
      end
  | SE_Unit => Ok CE_Unit
  | SE_TRep T1 =>
      T1' <- elaborate_term ctx T1 ;;
      Ok (CE_TRep T1')
  | SE_Elem x => Ok (CE_Elem x)
  | SE_Prim p => Ok (CE_Prim p)
  | SE_Sing e => 
      ee <- elaborate_term ctx e ;;
      Ok (CE_Sing ee)
  | SE_Nat n => Ok (CE_Nat n)
  | SE_Prod es =>
      es' <- elaborate_term_list es ;;
      Ok (CE_Prod es')
  | SE_Comb ctor args =>
      ctor' <- elaborate_term ctx ctor ;;
      args' <- elaborate_term_list args ;;
      Ok (CE_Comb ctor' args')
  | SE_Map entries =>
      entries' <- elaborate_entries entries ;;
      Ok (CE_Map entries')
  | SE_App a b =>
      a' <- elaborate_term ctx a ;;
      b' <- elaborate_term ctx b ;;
      Ok (CE_App a' b')
  end.

Local Definition elaborate_command
    (est : elaboration_state)
    (cmd : source_command)
  : result elaborated_command :=
  let ctx := es_defs est in
  match cmd with
  | SC_NewAbbr X rhs =>
      if def_declared ctx X then
        Err (Err_DuplicateAbbr X)
      else
        rhs' <- elaborate_term ctx rhs ;;
        Ok
          {| ec_elaboration_state :=
               {| es_defs := (X, NK_Abbr, rhs') :: ctx |};
             ec_core_command := None |}
  | SC_DeclCombVariant tn ctor holenames args =>
      ctx' <-
        match lookup_def ctx tn with
        | None => Ok ((tn, NK_Comb, CE_Unit) :: ctx)
        | Some (NK_Comb, _ ) => Ok ctx
        | Some (NK_Abbr, _ ) => Err (TypeErr_DuplicateType tn)
        end ;;
      ctor' <- elaborate_term ctx' ctor ;;
      args' <- map_result (elaborate_term ctx') args ;;
      Ok
        {| ec_elaboration_state := {| es_defs := ctx' |};
           ec_core_command :=
             Some
               (CC_DeclCombVariant
                  tn
                  ctor'
                  holenames
                  args') |}
  | SC_CloseCombType tn =>
      match lookup_def ctx tn with
      | Some (NK_Comb, _ ) =>
          Ok
            {| ec_elaboration_state := est;
               ec_core_command := Some (CC_CloseCombType tn) |}
      | _ =>
          Err (TypeErr_CloseUnknownComb tn)
      end
  | SC_Eval e =>
      e' <- elaborate_term ctx e ;;
      Ok
        {| ec_elaboration_state := est;
           ec_core_command := Some (CC_Eval e') |}
  end.

Local Fixpoint comb_type_closed (Gamma : type_context) (TN : TypeName) : bool :=
  match Gamma with
  | [] => false
  | CloseCombType TN' :: rest =>
      if eqb TN TN' then true else comb_type_closed rest TN
  | _ :: rest => comb_type_closed rest TN
  end.

Local Fixpoint value_contains_named_hole
    (X : string)
    (T : norm_type)
  : bool :=
  match T with
  | NT_Hole Y => eqb X Y
  | NT_TRep T1 =>
      value_contains_named_hole X T1
  | NT_Sort _ => false
  | NT_Elem _ => false
  | NT_Prim _ => false
  | NT_Unit => false
  | NT_Sing v => value_contains_named_hole X v
  | NT_Nat => false
  | NT_Prod T1 T2 rest => existsb (value_contains_named_hole X) (T1 :: T2 :: rest)
  | NT_Comb _ args => existsb (value_contains_named_hole X) args
  | NT_Map entries =>
      existsb
        (fun entry =>
           let '(K, V) := entry in
           value_contains_named_hole X K || value_contains_named_hole X V)
        entries
  | NE_Unit => false
  | NE_TRep T1 =>
      value_contains_named_hole X T1
  | NE_Elem _ => false
  | NE_Prim _ => false
  | NE_Sing v => value_contains_named_hole X v
  | NE_Nat _ => false
  | NE_Prod v1 v2 rest => existsb (value_contains_named_hole X) (v1 :: v2 :: rest)
  | NE_Comb ctor args => value_contains_named_hole X ctor 
                         || existsb (value_contains_named_hole X) args
  | NE_Map entries =>
      existsb
        (fun entry =>
           let '(K, V) := entry in
           value_contains_named_hole X K || value_contains_named_hole X V)
        entries
  end.

Local Fixpoint value_contains_prim
    (T : norm_type)
  : bool :=
  match T with
  | NT_Sort _ => false
  | NT_Hole _ => false
  | NT_TRep T1 => value_contains_prim T1
  | NT_Elem _ => false
  | NT_Prim _ => true
  | NT_Unit => false
  | NT_Sing v => value_contains_prim v
  | NT_Nat => false
  | NT_Prod T1 T2 rest => existsb value_contains_prim (T1 :: T2 :: rest)
  | NT_Comb _ args => existsb value_contains_prim args
  | NT_Map entries =>
      existsb
        (fun entry =>
           let '(K, V) := entry in
           value_contains_prim K || value_contains_prim V)
        entries
  | NE_TRep T1 => value_contains_prim T1
  | NE_Unit => false
  | NE_Elem _ => false
  | NE_Prim _ => true
  | NE_Sing v => value_contains_prim v
  | NE_Nat _ => false
  | NE_Prod v1 v2 rest => existsb value_contains_prim (v1 :: v2 :: rest)
  | NE_Comb ctor args => value_contains_prim ctor || existsb value_contains_prim args
  | NE_Map entries =>
      existsb
        (fun entry =>
           let '(K, V) := entry in
           value_contains_prim K || value_contains_prim V)
        entries
  end.

Fixpoint validate_map_pattern_keys
    (T : norm_type)
  : result unit :=
  let fix validate_entries
      (seen_keys : list norm_type)
      (entries : list (norm_type * norm_type))
    : result unit :=
    match entries with
    | [] => Ok tt
    | (key, value) :: rest =>
        if value_contains_hole key then
          Err
            (TypeErr_HoleInMapPatternKey key)
        else if
          value_mem key seen_keys
        then
          Err
            (TypeErr_DuplicateMapPatternKey key)
        else
          _ <- map_result validate_map_pattern_keys [key; value] ;;
          validate_entries
            (key :: seen_keys)
            rest
    end
  in
  match T with
  | NT_Sort _ => Ok tt
  | NT_Hole _ => Ok tt
  | NT_TRep T1 => validate_map_pattern_keys T1
  | NT_Elem _ => Ok tt
  | NT_Prim _ => Ok tt
  | NT_Unit => Ok tt
  | NT_Nat => Ok tt
  | NT_Sing v => validate_map_pattern_keys v
  | NT_Prod T1 T2 rest => map_result_unit validate_map_pattern_keys (T1 :: T2 :: rest)
  | NT_Comb _ args => map_result_unit validate_map_pattern_keys args
  | NT_Map entries => validate_entries [] entries
  | NE_Unit => Ok tt
  | NE_TRep T1 => validate_map_pattern_keys T1
  | NE_Elem _ => Ok tt
  | NE_Prim _ => Ok tt
  | NE_Sing v => validate_map_pattern_keys v
  | NE_Nat _ => Ok tt
  | NE_Prod v1 v2 rest => map_result_unit validate_map_pattern_keys (v1 :: v2 :: rest)
  | NE_Comb ctor args => map_result_unit validate_map_pattern_keys (ctor :: args)
  | NE_Map entries => validate_entries [] entries
  end.

Local Definition holename_mem
    (X : string)
    (holenames : list string)
  : bool :=
  existsb (fun Y => eqb X Y) holenames.

Local Fixpoint validate_unique_holenames_aux
    (seen : list string)
    (holenames : list string)
  : result unit :=
  match holenames with
  | [] =>
      Ok tt
  | X :: rest =>
      if holename_mem X seen then
        Err (TypeErr_DuplicateHoleName X)
      else
        validate_unique_holenames_aux
          (X :: seen)
          rest
  end.

Local Definition validate_unique_holenames (holenames : list string)
  : result unit :=
  validate_unique_holenames_aux [] holenames.

Local Definition hole_occurs_in_norm_types
    (X : string)
    (Ts : list norm_type)
  : bool :=
  existsb (value_contains_named_hole X) Ts.

Local Fixpoint validate_declared_holes_used
    (holenames : list string)
    (args : list norm_type)
  : result unit :=
  match holenames with
  | [] =>
      Ok tt
  | X :: rest =>
      if hole_occurs_in_norm_types X args then
        validate_declared_holes_used rest args
      else
        Err (TypeErr_DeclaredHoleNotUsed X)
  end.

Local Fixpoint validate_value_holes_declared
    (holenames : list string)
    (T : norm_type)
  : result unit :=
  match T with
  | NT_Sort _ => Ok tt
  | NT_Hole X =>
      if holename_mem X holenames then
        Ok tt
      else
        Err (TypeErr_UndeclaredHole X)
  | NT_TRep T1 => validate_value_holes_declared holenames T1
  | NT_Elem _ => Ok tt
  | NT_Prim _ => Ok tt
  | NT_Unit => Ok tt
  | NT_Nat => Ok tt
  | NT_Sing v => validate_value_holes_declared holenames v
  | NT_Prod T1 T2 Ts => map_result_unit (validate_value_holes_declared holenames) (T1 :: T2 :: Ts)
  | NT_Comb _ Ts => map_result_unit (validate_value_holes_declared holenames) Ts
  | NT_Map entries => 
      map_result_unit (validate_pair (validate_value_holes_declared holenames)) entries
  | NE_Unit => Ok tt
  | NE_TRep T1 => validate_value_holes_declared holenames T1
  | NE_Elem _ => Ok tt
  | NE_Prim _ => Ok tt
  | NE_Sing v => validate_value_holes_declared holenames v
  | NE_Nat _ => Ok tt
  | NE_Prod v1 v2 vs => map_result_unit (validate_value_holes_declared holenames) (v1 :: v2 :: vs)
  | NE_Comb ctor args => map_result_unit (validate_value_holes_declared holenames) (ctor :: args)
  | NE_Map entries => 
      map_result_unit (validate_pair (validate_value_holes_declared holenames)) entries
  end.

Local Fixpoint validate_type_pattern
    (T : norm_type)
  : result unit :=
  match T with
  | NT_Hole _
  | NT_Sort _
  | NT_Unit
  | NT_Elem _
  | NT_Nat
  | NT_Sing _
  | NT_Prim _ => Ok tt
  | NT_TRep T1 => validate_type_pattern T1
  | NT_Prod T1 T2 Ts => map_result_unit validate_type_pattern (T1 :: T2 :: Ts)
  | NT_Comb _ Ts => map_result_unit validate_type_pattern Ts
  | NT_Map entries => map_result_unit (validate_pair validate_type_pattern) entries
  | _ => Err (TypeErr_ExpectedTypeInstead T)
  end.

Local Fixpoint validate_type_pattern_list
    (holenames : list string)
    (args : list norm_type)
  : result unit :=
  match args with
  | [] => Ok tt
  | T :: rest =>
      _ <- validate_type_pattern T;;
      if value_contains_prim T then
        Err (TypeErr_UsePrimInDeclCombParam args)
      else
        _ <- validate_value_holes_declared holenames T ;;
        _ <- validate_map_pattern_keys T;;
        validate_type_pattern_list holenames rest
  end.

Local Definition exec_core_command
    (st : machine_state)
    (cmd : core_command)
  : result machine_state :=
  let Gamma := ms_type_ctx st in
  match cmd with
  | CC_DeclCombVariant tn ctortype holenames args =>
      if comb_type_closed Gamma tn then
        Err (TypeErr_CombClosed tn)
      else
        match infer (ms_type_ctx st) ctortype with
        | Err e => Err e
        | Ok normalized_ctor_sort =>
            match normalized_ctor_sort with
            | NT_Sort _ =>
                match eval ctortype with
                | Err e => Err e
                | Ok nrmctortype =>
                    if value_contains_hole nrmctortype then
                      Err (TypeErr_UseHole nrmctortype)
                    else
                    if value_contains_prim nrmctortype then
                      Err (TypeErr_UsePrimInDeclCombCtor nrmctortype)
                    else
                      match validate_map_pattern_keys nrmctortype with
                      | Err e => Err e
                      | Ok _ =>
                          match normal_type_comb_lookup Gamma nrmctortype with
                          | Some (oldtn, _, _, _) =>
                              Err (TypeErr_DuplicateCombSignature oldtn nrmctortype)
                          | None =>
                              _ <- validate_unique_holenames holenames;;
                              nrmargs <- map_result eval args ;;
                              _ <- validate_type_pattern_list holenames nrmargs;;
                              _ <- validate_declared_holes_used holenames nrmargs;;
                              Ok
                                {| ms_type_ctx :=
                                     BindCombType tn nrmctortype holenames nrmargs
                                     :: Gamma;
                                   ms_last_type := ms_last_type st;
                                   ms_last_value := ms_last_value st |}
                          end 
                      end
                end
            | _ => Err (CoreTypeErr_ExpectedTypeInstead ctortype)
            end
        end
  | CC_Eval e =>
    vT <- eval_typed Gamma e ;;
    let '(v, T) := vT in
    Ok 
      {| ms_type_ctx := Gamma;
         ms_last_type := T;
         ms_last_value := v |}
  | CC_CloseCombType tn =>
      if negb (comb_type_declared Gamma tn) then
        Err (TypeErr_CloseUnknownComb tn)
      else if comb_type_closed Gamma tn then
        Err (TypeErr_CombAlreadyClosed tn)
      else
        Ok
          {| ms_type_ctx := CloseCombType tn :: Gamma;
             ms_last_type := ms_last_type st;
             ms_last_value := ms_last_value st |}
  end.

Local Fixpoint run_source_prog_aux
    (est : elaboration_state)
    (mst : machine_state)
    (prg : source_prog)
    {struct prg}
  : result machine_state :=
  match prg with
  | [] =>
      Ok mst
  | cmd :: rest =>
      ec <- elaborate_command est cmd ;;
      match ec_core_command ec with
      | None =>
          run_source_prog_aux
            (ec_elaboration_state ec)
            mst
            rest
      | Some core_cmd =>
          mst' <- exec_core_command mst core_cmd ;;
          run_source_prog_aux
            (ec_elaboration_state ec)
            mst'
            rest
      end
  end.

Record Prg_Result : Type := {
  prog_type : norm_type;
  prog_val : value
}.

Definition run_prog
    (input_program : source_prog)
  : result Prg_Result :=
  st <-
    run_source_prog_aux initial_elaboration_state initial_state input_program ;;
  Ok
    {| prog_type := ms_last_type st;
       prog_val := ms_last_value st |}.
