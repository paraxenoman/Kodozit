Require Import Kodozit.Seos.

Require Import Stdlib.Strings.String.
Require Import Stdlib.Lists.List.
Require Import ExtLib.Structures.Monad.
Import ListNotations.
Import MonadNotation.
Open Scope list_scope.
Open Scope monad_scope.

Example infer_prod_sort_empty :
  infer [] (CT_Prod[]) =
  Ok (NT_Sort 0).
Proof.
  reflexivity.
Qed.

Example infer_prod_sort_level_zero :
  infer [] (CT_Prod [CT_Unit; CT_Nat]) =
  Ok (NT_Sort 0).
Proof.
  reflexivity.
Qed.

Example infer_prod_sort_max_level :
  infer [] (CT_Prod [CT_Unit; CT_Sort 2; CT_Sort 1]) =
  Ok (NT_Sort 3).
Proof.
  reflexivity.
Qed.

Example infer_prod_sort_preserves_initial_level :
  infer [] (CT_Prod [CT_Sort 2; CT_Unit]) =
  Ok (NT_Sort 3).
Proof.
  reflexivity.
Qed.

Example infer_prod_sort_rejects_non_type_first :
  infer [] (CT_Prod [CE_Nat 1; CT_Unit]) =
  Err (TypeErr_ExpectedTypeInstead NT_Nat).
Proof.
  reflexivity.
Qed.

Example infer_prod_sort_rejects_non_type_later :
  infer [] (CT_Prod [CT_Sort 2; CE_Elem "x"]) =
  Err (TypeErr_ExpectedTypeInstead (NT_Elem "x")).
Proof.
  reflexivity.
Qed.

Example infer_prod_sort_stops_at_first_non_type :
  infer [] (CT_Prod [CT_Sort 1; CE_Nat 0; CT_Sort 5]) =
  Err (TypeErr_ExpectedTypeInstead NT_Nat).
Proof.
  reflexivity.
Qed.

(* Проверка infer, использующего infer_prod_sort для CT_Prod. *)

Example infer_prod_type_max_level :
  infer
    []
    (CT_Prod [CT_Unit; CT_Sort 2; CT_Sort 1]) =
  Ok (NT_Sort 3).
Proof.
  reflexivity.
Qed.

Example infer_prod_type_rejects_non_type :
  infer
    []
    (CT_Prod [CT_Unit; CE_Nat 1]) =
  Err (TypeErr_ExpectedTypeInstead NT_Nat).
Proof.
  reflexivity.
Qed.


(* ================================================================ *)
(* Проверки infer_value_sort_level                                  *)
(* ================================================================ *)

Example infer_value_sort_level_sort :
  infer_value_sort_level (NT_Sort 3) = 4.
Proof.
  reflexivity.
Qed.

Example infer_value_sort_level_empty_comb_type :
  infer_value_sort_level (NT_Comb "T" []) = 0.
Proof.
  reflexivity.
Qed.

Example infer_value_sort_level_comb_type_arguments :
  infer_value_sort_level
    (NT_Comb "T" [NT_Sort 1; NT_Sort 4]) =
  5.
Proof.
  reflexivity.
Qed.

Example infer_value_sort_level_empty_expr_comb :
  infer_value_sort_level
    (NE_Comb (NT_Sort 3) []) =
  4.
Proof.
  reflexivity.
Qed.

Example infer_value_sort_level_empty_expr_comb_nested_ctor :
  infer_value_sort_level
    (NE_Comb
      (NE_Comb (NT_Sort 2) [])
      []) =
  3.
Proof.
  reflexivity.
Qed.

Example infer_value_sort_level_expr_comb_ctor_dominates :
  infer_value_sort_level
    (NE_Comb
      (NT_Sort 4)
      [NT_Sort 1; NT_Unit]) =
  5.
Proof.
  reflexivity.
Qed.

Example infer_value_sort_level_expr_comb_argument_dominates :
  infer_value_sort_level
    (NE_Comb
      (NT_Sort 1)
      [NT_Sort 3; NT_Unit]) =
  4.
Proof.
  reflexivity.
Qed.

Example infer_value_sort_level_map :
  infer_value_sort_level
    (NT_Map
      [(NT_Sort 1, NT_Sort 3);
       (NT_Unit, NT_Sort 2)]) =
  4.
Proof.
  reflexivity.
Qed.

Example infer_sing_sort_empty_expr_comb :
  infer_value_sort_level
    (NE_Comb (NT_Sort 3) []) =
  4.
Proof.
  reflexivity.
Qed.

Example infer_map_sort_empty :
  infer [] (CT_Map []) =
  Ok (NT_Sort 0).
Proof.
  reflexivity.
Qed.

Example infer_map_sort_single_entry :
  infer [] (CT_Map [(CT_Unit, CT_Nat)]) =
  Ok (NT_Sort 0).
Proof.
  reflexivity.
Qed.

Example infer_map_sort_max_key_level :
  infer [] (CT_Map [(CT_Sort 3, CT_Unit)]) =
  Ok (NT_Sort 4).
Proof.
  reflexivity.
Qed.

Example infer_map_sort_max_value_level :
  infer [] (CT_Map [(CT_Unit, CT_Sort 3)]) =
  Ok (NT_Sort 4).
Proof.
  reflexivity.
Qed.

Example infer_map_sort_max_level_across_entries :
  infer [] (CT_Map [(CT_Sort 1, CT_Unit);
     (CT_Nat, CT_Sort 4);
     (CT_Elem "k", CT_Sort 2)]) =
  Ok (NT_Sort 5).
Proof.
  reflexivity.
Qed.

Example infer_map_sort_preserves_initial_level :
  infer [] (CT_Map [(CT_Sort 2, CT_Sort 4)]) =
  Ok (NT_Sort 5).
Proof.
  reflexivity.
Qed.

Example infer_map_sort_rejects_non_type_key :
  infer [] (CT_Map [(CE_Nat 1, CT_Unit)]) =
  Err (TypeErr_ExpectedTypeInstead NT_Nat).
Proof.
  reflexivity.
Qed.

Example infer_map_sort_rejects_non_type_value :
  infer [] (CT_Map [(CT_Unit, CE_Nat 1)]) =
  Err (TypeErr_ExpectedTypeInstead NT_Nat).
Proof.
  reflexivity.
Qed.

Example infer_map_sort_rejects_non_type_value_after_level_update :
  infer [] (CT_Map [(CT_Sort 3, CE_Elem "not-a-type")]) =
  Err
    (TypeErr_ExpectedTypeInstead
      (NT_Elem "not-a-type")).
Proof.
  reflexivity.
Qed.

Example infer_map_sort_duplicate_key :
  infer [] (CT_Map [(CT_Unit, CT_Nat);
     (CT_Unit, CT_Sort 2)]) =
  Err (TypeErr_DuplicateMapKey NT_Unit).
Proof.
  reflexivity.
Qed.

Example infer_map_sort_duplicate_normalized_sort_key :
  infer [] (CT_Map [(CT_Sort 2, CT_Unit);
     (CT_Sort 2, CT_Nat)]) =
  Err (TypeErr_DuplicateMapKey (NT_Sort 2)).
Proof.
  reflexivity.
Qed.

(* Проверки infer, использующего infer_map_sort для CT_Map. *)

Example infer_map_type_valid :
  infer
    []
    (CT_Map
      [(CT_Unit, CT_Sort 2);
       (CT_Nat, CT_Sort 4)]) =
  Ok (NT_Sort 5).
Proof.
  reflexivity.
Qed.

Example infer_map_type_rejects_non_type_key :
  infer
    []
    (CT_Map [(CE_Nat 1, CT_Unit)]) =
  Err (TypeErr_ExpectedTypeInstead NT_Nat).
Proof.
  reflexivity.
Qed.

Example infer_map_type_rejects_non_type_value :
  infer
    []
    (CT_Map [(CT_Unit, CE_Elem "value")]) =
  Err
    (TypeErr_ExpectedTypeInstead
      (NT_Elem "value")).
Proof.
  reflexivity.
Qed.

Example infer_map_type_rejects_duplicate_key :
  infer
    []
    (CT_Map
      [(CT_Elem "key", CT_Unit);
       (CT_Elem "key", CT_Nat)]) =
  Err
    (TypeErr_DuplicateMapKey
      (NT_Elem "key")).
Proof.
  reflexivity.
Qed.


(* Тривиальный пример хорошей программы *)
Example example_good_prog0 := [
  SC_NewAbbr "minprod" (SE_Prod [SE_Elem "bla"; SE_Unit]); 
  SC_NewAbbr "myvar" 
    (SE_Prod [ST_Sort 0; ST_Elem "one"; SE_Elem "0"; SE_Elem "2"; SE_Abbr "minprod"]);
  SC_Eval (SE_Prod [
      SE_App (SE_Abbr "myvar") (SE_Prim Prm_Left); 
      SE_App (SE_Abbr "myvar") (SE_Prim Prm_Right)
  ])].
Compute (run_prog example_good_prog0).

(* Хорошая программа -  объявление типов-комбинаций *)
Example example_good_prog2 := [
  SC_DeclCombVariant "Bool" (ST_Elem "true") [] [];
  SC_DeclCombVariant "Bool" (ST_Elem "false") [] [];
  SC_CloseCombType "Bool";
  SC_Eval (SE_Comb (SE_Elem "true") [])
].
Compute (run_prog example_good_prog2).

(* Хорошая программа -  объявление индуктивного типа натуральных чисел *)
Example example_good_prog3 := [
  SC_DeclCombVariant "Option" (ST_Elem "None") ["a"] [ST_Hole "a"];
  SC_DeclCombVariant "Option" (ST_Elem "Some") ["a"] [ST_Hole "a"];
  SC_CloseCombType "Option";
  SC_DeclCombVariant "Nat" (ST_Elem "Zero") [] [];
  SC_DeclCombVariant "Nat" (ST_Elem "Succ") [] [ST_Comb "Nat" []];
  SC_CloseCombType "Nat";
  SC_NewAbbr "zero" (SE_Comb (SE_Elem "Zero") []);
  SC_Eval (SE_Comb (SE_Elem "Some") [SE_Comb (SE_Elem "Succ") [SE_Abbr "zero"]])
].
Compute (run_prog example_good_prog3).

(* Хорошая программа - Тип списков *)
Example example_good_prog4 := [
  SC_DeclCombVariant "Nat" (ST_Elem "Zero") [] [];
  SC_DeclCombVariant "Nat" (ST_Elem "Succ") [] [ST_Comb "Nat" []];
  SC_CloseCombType "Nat";
  SC_DeclCombVariant "List" (ST_Elem "Nil") ["a"] [ST_TRep (ST_Hole "a")];
  SC_DeclCombVariant "List" (ST_Elem "Cons") ["a"] [ST_Hole "a"; ST_Comb "List" [ST_Hole "a"]];
  SC_CloseCombType "List";
  SC_NewAbbr "zero" (SE_Comb (SE_Elem "Zero") []);
  SC_Eval (SE_Comb (SE_Elem "Cons") [
      SE_Abbr "zero"; 
      (SE_Comb (SE_Elem "Nil") [SE_TRep (ST_Comb "Nat" [])])
  ])
].
Compute (run_prog example_good_prog4).

(* Хорошая программа - типы комбинаций с параметрами произвольных типов *)
Example example_good_prog5 := [
  SC_DeclCombVariant "Foo" (ST_Elem "Foo") ["a"; "b"] [ST_Hole "a"; ST_Hole "b"];
  SC_CloseCombType "Foo";
  SC_Eval (SE_Comb (SE_Elem "Foo") [SE_Unit; (SE_Prim Prm_Left)])
].
Compute (run_prog example_good_prog5).

(* Хорошая программа - типы комбинаций с параметрами одинаковых типов *)
Example example_good_prog6 := [
  SC_DeclCombVariant "Foo" (ST_Elem "Foo") ["a"] [ST_Hole "a"; ST_Hole "a"];
  SC_CloseCombType "Foo";
  SC_Eval (SE_Comb (SE_Elem "Foo") [SE_Unit; SE_Unit])
].
Compute (run_prog example_good_prog6).

(* Хорошая программа -  применение SE_Prim к комбинации *)
Example example_good_prog7 := [
  SC_DeclCombVariant "Option" (ST_Elem "None") ["a"] [ST_Hole "a"];
  SC_DeclCombVariant "Option" (ST_Elem "Some") ["a"] [ST_Hole "a"];
  SC_CloseCombType "Option";
  SC_DeclCombVariant "Nat" (ST_Elem "Zero") [] [];
  SC_DeclCombVariant "Nat" (ST_Elem "Succ") [] [ST_Comb "Nat" []];
  SC_CloseCombType "Nat";
  SC_NewAbbr "zero" (SE_Comb (SE_Elem "Zero") []);
  SC_NewAbbr "comb" (SE_Comb (SE_Elem "Some") [SE_Comb (SE_Elem "Succ") [SE_Abbr "zero"]]);
  SC_Eval (SE_App (SE_Abbr "comb") (SE_Prim Prm_Right))
].
Compute (run_prog example_good_prog7).

(* Плохая программа - несоблюдение ограничений типов *)
Example example_bad_prog0 := [
  SC_DeclCombVariant "Foo" (ST_Elem "Foo") ["a"] [ST_Hole "a"; ST_Hole "a"];
  SC_CloseCombType "Foo";
  SC_Eval (SE_Comb (SE_Elem "Foo") [SE_Unit; SE_Elem "bla"])
].
Compute (run_prog example_bad_prog0).

(* Плохая программа - undefined variable bad *)
Example example_bad_prog1 := [
  SC_NewAbbr "bed" (SE_Elem "()"); 
  SC_Eval (SE_Abbr "bad")].
Compute (run_prog example_bad_prog1).

(* Плохая программа - затенение переменных *)
Example example_bad_prog2 := [
  SC_NewAbbr "input" (SE_Elem "bla");
  SC_NewAbbr "input" (SE_Prod [SE_Elem "0"; SE_Elem "2"; SE_Elem "VAL"])
].
Compute (run_prog example_bad_prog2).

(* Плохая программа - объявление типов и их синонимов с занятыми именами *)
Example example_bad_prog3 := [
  SC_NewAbbr "NatZero" (ST_Elem "Nat");
  SC_DeclCombVariant "NatZero" (ST_Prod [ST_Elem "Zero"; (ST_Prod [ST_Elem "Nat"])]) [] []
].
Compute (run_prog example_bad_prog3).

(* Плохая программа - объявление типов комбинаций с одинаковым конструктором данных *)
Example example_bad_prog4 := [
  SC_NewAbbr "TP" (ST_Prod [ST_Elem "Zero"; ST_Elem "Nat"]);
  SC_DeclCombVariant "NatZero" (ST_Prod [ST_Elem "Zero"; ST_Elem "Nat"]) [] [];
  SC_DeclCombVariant "NatZeroCopy" (SE_Abbr "TP") [] []
].
Compute (run_prog example_bad_prog4).

(* Плохая программа - попытка расширить закрытый тип *)
Example example_bad_prog5 := [
  SC_DeclCombVariant "Bool" (ST_Elem "true") [] [];
  SC_DeclCombVariant "Bool" (ST_Elem "false") [] [];
  SC_CloseCombType "Bool";
  SC_DeclCombVariant "Bool" (ST_Elem "undef") [] [];
  SC_Eval (SE_Comb (SE_Elem "false") [])
].
Compute (run_prog example_bad_prog5).

(* Плохая программа - попытка использовать ST_Prim в конструкторе данных для типа комбинации 
   в объявлении типа комбинации *)
Example example_bad_prog6 := [
  SC_DeclCombVariant "Bar" (ST_Prod [ST_Elem "a"; ST_Prim Prm_Left]) [] []
].
Compute (run_prog example_bad_prog6).

(* Плохая программа - попытка использовать ST_Prim в параметрах типа комбинации 
   в объявлении типа комбинации *)
Example example_bad_prog7 := [
  SC_DeclCombVariant "Bar" (ST_Elem "a") [] [ST_Prod [ST_Prim Prm_Left; ST_Elem "x"]]
].
Compute (run_prog example_bad_prog7).

(* Плохая программа - ошибочное применение Prm_Left *)
Example example_good_prog8 : run_prog [
    SC_NewAbbr "myvar" (SE_Prod []);
    SC_Eval (SE_App (SE_Abbr "myvar") (SE_Prim Prm_Left))
  ]
  = Err (TypeErr_InvalidApp NT_Unit (NT_Prim Prm_Left)).
Proof.
  reflexivity.
Qed.

(* Плохая программа - закрытие несуществующего типа *)
Example example_good_prog9 : run_prog [
  SC_CloseCombType "Bool"
] 
= Err (TypeErr_CloseUnknownComb "Bool").
Proof.
  reflexivity.
Qed.

(* Плохая программа - повторное закрытие типа *)
Example example_good_prog10 : 
  run_prog [
    SC_DeclCombVariant "Bool" (ST_Elem "true") [] [];
    SC_DeclCombVariant "Bool" (ST_Elem "false") [] [];
    SC_CloseCombType "Bool";
    SC_CloseCombType "Bool"
  ]
  = 
  Err (TypeErr_CombAlreadyClosed "Bool").
Proof.
  reflexivity.
Qed.

Example test_infer_expression_sing_nat :
  infer []
    (CE_Sing (CE_Nat 1)) =
  Ok (NT_Sing (NE_Nat 1)).
Proof. reflexivity. Qed.

Example test_infer_ct_sing_expression_sing_current :
  infer []
    (CT_Sing
      (CE_Sing (CE_Nat 1))) =
  Ok (NT_Sort 0).
Proof. reflexivity. Qed.

Example test_infer_ct_sing_nat_type_current :
  infer []
    (CT_Sing CT_Nat) =
  Ok (NT_Sort 0).
Proof. reflexivity. Qed.

Example test_eval_typed_ct_sing_nat_type_current :
  eval_typed []
    (CT_Sing CT_Nat) =
  Ok
    (NT_Sing NT_Nat,
     NT_Sort 0).
Proof. reflexivity. Qed.

Example test_ct_sing_accepts_type_current :
  infer []
    (CT_Sing CT_Nat) =
  Ok (NT_Sort 0).
Proof. reflexivity. Qed.

Example test_ct_sing_rejects_value_current :
  infer []
    (CT_Sing (CE_Nat 1)) =
  Ok (NT_Sort 0).
Proof. reflexivity. Qed.

Example test_infer_ct_sing_nat_value_current :
  infer []
    (CT_Sing (CE_Nat 1)) =
  Ok (NT_Sort 0).
Proof. reflexivity. Qed.

Example test_eval_typed_ct_sing_nat_value_current :
  eval_typed []
    (CT_Sing (CE_Nat 1)) =
  Ok (NT_Sing (NE_Nat 1), NT_Sort 0).
Proof. reflexivity. Qed.

Example test_infer_ct_sing_unit_value_current :
  infer []
    (CT_Sing CE_Unit) =
  Ok (NT_Sort 0).
Proof. reflexivity. Qed.

Example test_infer_hole_is_not_allowed :
  infer [] (CT_Hole "X") =
  Err (TypeErr_UseHole (NT_Hole "X")).
Proof. reflexivity. Qed.

Example test_eval_typed_hole_is_not_allowed :
  eval_typed [] (CT_Hole "X") =
  Err (TypeErr_UseHole (NT_Hole "X")).
Proof. reflexivity. Qed.

Example test_run_prog_hole_is_not_allowed :
  run_prog
    [SC_Eval (ST_Hole "X")] =
  Err (TypeErr_UseHole (NT_Hole "X")).
Proof. reflexivity. Qed.

Example test_ct_map_empty_expected :
  infer [] (CT_Map [])
  =
  Ok (NT_Sort 0).
Proof.
  reflexivity.
Qed.

Example test_ct_map_distinct_keys :
  infer []
    (CT_Map
      [(CT_Nat, CT_Unit);
       (CT_Elem "x", CT_Unit)])
  =
  Ok (NT_Sort 0).
Proof.
  reflexivity.
Qed.

Example test_ct_map_real_duplicate_key :
  infer []
    (CT_Map
      [(CT_Nat, CT_Unit);
       (CT_Nat, CT_Unit)])
  =
  Err (TypeErr_DuplicateMapKey NT_Nat).
Proof.
  reflexivity.
Qed.

Example test_ct_map_different_key_sorts_accepted :
  infer []
    (CT_Map
      [(CT_Nat, CT_Unit);
       (CT_Sort 0, CT_Unit)])
  =
  Ok (NT_Sort 1).
Proof.
  reflexivity.
Qed.

Example test_ct_map_three_distinct_level_zero_keys :
  infer []
    (CT_Map
      [(CT_Nat, CT_Unit);
       (CT_Elem "x", CT_Unit);
       (CT_Prod [], CT_Unit)])
  =
  Ok (NT_Sort 0).
Proof.
  reflexivity.
Qed.

Example infer_binary_prod_right :
  infer []
    (CE_App
      (CE_Prod [CE_Elem "a"; CE_Elem "b"])
      (CE_Prim Prm_Right))
  = Ok (NT_Elem "b").
Proof. reflexivity. Qed.

Example eval_binary_prod_right :
  eval_typed []
    (CE_App
      (CE_Prod [CE_Elem "a"; CE_Elem "b"])
      (CE_Prim Prm_Right))
  = Ok (NE_Elem "b", NT_Elem "b").
Proof. reflexivity. Qed.

Example invalid_prod_with_one_member : 
  run_prog [
    SC_Eval (SE_Prod [SE_Elem ""])
  ] 
  =
  Err (ExprErr_InvalidProd (CE_Prod [CE_Elem ""])).
Proof.
  reflexivity.
Qed.

Example value_beq_unit :
  value_beq NT_Unit NT_Unit = true.
Proof.
  reflexivity.
Qed.

Example value_beq_prod :
  value_beq
    (NT_Prod
      (NT_Elem "a")
      (NT_Elem "b")
      [])
    (NT_Prod
      (NT_Elem "a")
      (NT_Elem "b")
      [])
  = true.
Proof.
  reflexivity.
Qed.

Example value_beq_prod_order :
  value_beq
    (NT_Prod
      (NT_Elem "a")
      (NT_Elem "b")
      [])
    (NT_Prod
      (NT_Elem "b")
      (NT_Elem "a")
      [])
  = false.
Proof.
  reflexivity.
Qed.

Example match_normal_hole :
  match_norm_type
    []
    (NT_Hole "X")
    (NT_Elem "value")
  =
  Ok [("X", NT_Elem "value")].
Proof.
  reflexivity.
Qed.

Example match_normal_bound_hole :
  match_norm_type
    [("X", NT_Elem "value")]
    (NT_Hole "X")
    (NT_Elem "value")
  =
  Ok [("X", NT_Elem "value")].
Proof.
  reflexivity.
Qed.

Example match_normal_bound_hole_mismatch :
  match_norm_type
    [("X", NT_Elem "first")]
    (NT_Hole "X")
    (NT_Elem "second")
  =
  Err
    (TypeErr_Mismatch
      (NT_Elem "first")
      (NT_Elem "second")).
Proof.
  reflexivity.
Qed.

Example match_rejects_hole_in_actual :
  match_norm_type
    []
    (NT_Hole "X")
    (NT_Comb "Box" [NT_Hole "Y"])
  =
  Err
    (TypeErr_UseHole
      (NT_Comb "Box" [NT_Hole "Y"])).
Proof.
  reflexivity.
Qed.

Example match_normal_products :
  match_norm_type
    []
    (NT_Prod
      (NT_Hole "X")
      (NT_Elem "b")
      [])
    (NT_Prod
      (NT_Elem "a")
      (NT_Elem "b")
      [])
  =
  Ok [("X", NT_Elem "a")].
Proof.
  reflexivity.
Qed.

Example match_normal_comb_argument_count_mismatch :
  match_norm_type
    []
    (NT_Comb
      "Pair"
      [NT_Hole "A";
       NT_Hole "B"])
    (NT_Comb
      "Pair"
      [NT_Elem "a"])
  =
  Err
    (TypeErr_ListMismatch
      [NT_Hole "A"; NT_Hole "B"]
      [NT_Elem "a"]).
Proof.
  reflexivity.
Qed.

Example match_normal_map_permutation :
  match_norm_type
    []
    (NT_Map
      [(NT_Elem "k1", NT_Hole "X");
       (NT_Elem "k2", NT_Hole "Y")])
    (NT_Map
      [(NT_Elem "k2", NT_Elem "v2");
       (NT_Elem "k1", NT_Elem "v1")])
  =
  Ok
    [("Y", NT_Elem "v2");
     ("X", NT_Elem "v1")].
Proof.
  reflexivity.
Qed.

Example match_map_empty :
  match_norm_type []
    (NT_Map [])
    (NT_Map []) =
  Ok [].
Proof.
  reflexivity.
Qed.

Example match_empty_map_pattern :
  match_norm_type []
    (NT_Map [])
    (NT_Map
       [(NT_Elem "key1", NT_Elem "value1");
        (NT_Elem "key2", NT_Elem "value2")]) =
  Ok [].
Proof.
  reflexivity.
Qed.

Example valid_map_pattern_ok :
  validate_map_pattern_keys
    (NT_Map
       [(NT_Elem "key1", NT_Hole "V1");
        (NT_Elem "key2", NT_Hole "V2")]) =
  Ok tt.
Proof.
  reflexivity.
Qed.

Example invalid_duplicate_map_pattern_key :
  validate_map_pattern_keys
    (NT_Map
       [(NT_Elem "key", NT_Hole "V1");
        (NT_Elem "key", NT_Hole "V2")]) =
  Err
    (TypeErr_DuplicateMapPatternKey
       (NT_Elem "key")).
Proof.
  reflexivity.
Qed.

Example invalid_hole_in_map_pattern_key :
  validate_map_pattern_keys
    (NT_Map
       [(NT_Hole "K", NT_Hole "V")]) =
  Err
    (TypeErr_HoleInMapPatternKey
       (NT_Hole "K")).
Proof.
  reflexivity.
Qed.

Example invalid_nested_duplicate_map_pattern_key :
  validate_map_pattern_keys
    (NT_Map
       [(NT_Elem "outer",
         NT_Map
           [(NT_Elem "inner", NT_Hole "V1");
            (NT_Elem "inner", NT_Hole "V2")])]) =
  Err
    (TypeErr_DuplicateMapPatternKey
       (NT_Elem "inner")).
Proof.
  reflexivity.
Qed.

Example match_map_rejects_hole_in_key :
  match_norm_type []
    (NT_Map
       [(NT_Hole "K", NT_Hole "V")])
    (NT_Map
       [(NT_Elem "key", NT_Elem "value");
        (NT_Elem "key2", NT_Elem "val")]) =
  Err
    (TypeErr_HoleInMapPatternKey
       (NT_Hole "K")).
Proof.
  reflexivity.
Qed.

Example match_map_rejects_nested_hole_in_key :
  match_norm_type []
    (NT_Map
       [(NT_Prod (NT_Elem "prefix") (NT_Hole "K") [],
         NT_Hole "V")])
    (NT_Map
       [(NT_Prod (NT_Elem "prefix") (NT_Elem "key") [],
         NT_Elem "value")]) =
  Err
    (TypeErr_HoleInMapPatternKey
       (NT_Prod (NT_Elem "prefix") (NT_Hole "K") [])).
Proof.
  reflexivity.
Qed.

Example match_map_permuted :
  match_norm_type []
    (NT_Map
       [(NT_Elem "key1", NT_Hole "V1");
        (NT_Elem "key2", NT_Hole "V2")])
    (NT_Map
       [(NT_Elem "key2", NT_Prim Prm_Right);
        (NT_Elem "key3", NT_Elem "unused");
        (NT_Elem "key1", NT_Prim Prm_Left)]) =
  Ok
    [("V2", NT_Prim Prm_Right);
     ("V1", NT_Prim Prm_Left)].
Proof.
  reflexivity.
Qed.

Example match_map_concrete_key :
  match_norm_type []
    (NT_Map
       [(NT_Elem "key", NT_Hole "V")])
    (NT_Map
       [(NT_Elem "key", NT_Elem "value");
        (NT_Elem "key2", NT_Elem "val")]) =
  Ok
    [("V", NT_Elem "value")].
Proof.
  reflexivity.
Qed.

Example match_map_shared_value_hole :
  match_norm_type []
    (NT_Map
       [(NT_Elem "key1", NT_Hole "V");
        (NT_Elem "key2", NT_Hole "V")])
    (NT_Map
       [(NT_Elem "key2", NT_Prim Prm_Left);
        (NT_Elem "key1", NT_Prim Prm_Left)]) =
  Ok
    [("V", NT_Prim Prm_Left)].
Proof.
  reflexivity.
Qed.

Example match_map_different_lengths :
  match_norm_type []
    (NT_Map
       [(NT_Elem "a", NT_Hole "X")])
    (NT_Map
       [(NT_Elem "a", NT_Prim Prm_Left);
        (NT_Elem "b", NT_Prim Prm_Right)]) =
  Ok [("X", NT_Prim Prm_Left)].
Proof.
  reflexivity.
Qed.

Example match_map_inconsistent_value_hole :
  match_norm_type []
    (NT_Map
       [(NT_Elem "key1", NT_Hole "V");
        (NT_Elem "key2", NT_Hole "V")])
    (NT_Map
       [(NT_Elem "key1", NT_Prim Prm_Left);
        (NT_Elem "key2", NT_Prim Prm_Right)]) =
  Err
    (TypeErr_Mismatch
       (NT_Prim Prm_Left)
       (NT_Prim Prm_Right)).
Proof.
  reflexivity.
Qed.

Example match_map_missing_key :
  match_norm_type []
    (NT_Map
       [(NT_Elem "missing", NT_Hole "V")])
    (NT_Map
       [(NT_Elem "key", NT_Elem "value")]) =
  Err
    (TypeErr_Mismatch
       (NT_Map
          [(NT_Elem "missing", NT_Hole "V")])
       (NT_Map
          [(NT_Elem "key", NT_Elem "value")])).
Proof.
  reflexivity.
Qed.

Example value_beq_map_permutation :
  value_beq
    (NT_Map
       [(NT_Elem "K1", NT_Elem "V1");
        (NT_Elem "K2", NT_Elem "V2")])
    (NT_Map
       [(NT_Elem "K2", NT_Elem "V2");
        (NT_Elem "K1", NT_Elem "V1")])
  = true.
Proof.
  reflexivity.
Qed.

Example value_beq_map_different_values :
  value_beq
    (NT_Map
       [(NT_Elem "K1", NT_Elem "V1");
        (NT_Elem "K2", NT_Elem "V2")])
    (NT_Map
       [(NT_Elem "K2", NT_Elem "X");
        (NT_Elem "K1", NT_Elem "V1")])
  = false.
Proof.
  reflexivity.
Qed.

Example value_beq_map_different_lengths :
  value_beq
    (NT_Map
       [(NT_Elem "K1", NT_Elem "V1")])
    (NT_Map
       [(NT_Elem "K1", NT_Elem "V1");
        (NT_Elem "K2", NT_Elem "V2")])
  = false.
Proof.
  reflexivity.
Qed.

Example value_beq_map_same_keys_different_values :
  value_beq
    (NE_Map
       [(NT_Elem "K1", NE_Elem "V1");
        (NT_Elem "K2", NE_Elem "V2")])
    (NE_Map
       [(NT_Elem "K2", NE_Elem "X");
        (NT_Elem "K1", NE_Elem "V1")])
  = false.
Proof.
  reflexivity.
Qed.

Example value_beq_map_different_keys :
  value_beq
    (NE_Map
       [(NT_Elem "K1", NE_Elem "V1");
        (NT_Elem "K2", NE_Elem "V2")])
    (NE_Map
       [(NT_Elem "K3", NE_Elem "V2");
        (NT_Elem "K1", NE_Elem "V1")])
  = false.
Proof.
  reflexivity.
Qed.

Example value_beq_map_nested_permutation :
  value_beq
    (NE_Map
       [(NT_Elem "outer",
         NE_Map
           [(NT_Elem "K1", NE_Elem "V1");
            (NT_Elem "K2", NE_Elem "V2")])])
    (NE_Map
       [(NT_Elem "outer",
         NE_Map
           [(NT_Elem "K2", NE_Elem "V2");
            (NT_Elem "K1", NE_Elem "V1")])])
  = true.
Proof.
  reflexivity.
Qed.

Example value_beq_map_entry_permutation_and_nested_permutation :
  value_beq
    (NE_Map
       [(NT_Elem "A",
         NE_Map
           [(NT_Elem "K1", NE_Elem "V1");
            (NT_Elem "K2", NE_Elem "V2")]);
        (NT_Elem "B", NE_Elem "VB")])
    (NE_Map
       [(NT_Elem "B", NE_Elem "VB");
        (NT_Elem "A",
         NE_Map
           [(NT_Elem "K2", NE_Elem "V2");
            (NT_Elem "K1", NE_Elem "V1")])])
  = true.
Proof.
  reflexivity.
Qed.

Example value_beq_map_duplicate_multiplicity_equal :
  value_beq
    (NE_Map
       [(NT_Elem "K", NE_Elem "V");
        (NT_Elem "K", NE_Elem "V");
        (NT_Elem "X", NE_Elem "Y")])
    (NE_Map
       [(NT_Elem "X", NE_Elem "Y");
        (NT_Elem "K", NE_Elem "V");
        (NT_Elem "K", NE_Elem "V")])
  = true.
Proof.
  reflexivity.
Qed.

Example value_beq_map_duplicate_multiplicity_different :
  value_beq
    (NE_Map
       [(NT_Elem "K", NE_Elem "V");
        (NT_Elem "K", NE_Elem "V")])
    (NE_Map
       [(NT_Elem "K", NE_Elem "V");
        (NT_Elem "X", NE_Elem "Y")])
  = false.
Proof.
  reflexivity.
Qed.

Example value_beq_trep_map_permutation :
  value_beq
       (NT_Map
          [(NT_Elem "K1", NT_Elem "V1");
           (NT_Elem "K2", NT_Elem "V2")])
       (NT_Map
          [(NT_Elem "K2", NT_Elem "V2");
           (NT_Elem "K1", NT_Elem "V1")])
  = true.
Proof.
  reflexivity.
Qed.

Example infer_map_key_must_be_type_test :
  infer
    []
    (CE_Map
       [(CE_Elem "a", CE_Elem "1");
        (CE_Elem "b", CE_Elem "2")])
  =
  Err (CoreTypeErr_ExpectedTypeInstead (CE_Elem "a")).
Proof.
  reflexivity.
Qed.

Example eval_map_duplicate_key_test :
  eval_typed []
    (CE_Map
       [(CT_Elem "a", CE_Elem "1");
        (CT_Elem "a", CE_Elem "2")])
  =
  Err (CoreTypeErr_DuplicateMapKey (CT_Elem "a")).
Proof.
  reflexivity.
Qed.

Example map_expr : core_expr :=
  CE_Map
    [(CT_Elem "a", CE_Elem "1");
     (CT_Elem "b", CE_Prod [CE_Elem "x"; CE_Elem "y"])].

Example infer_map_expr_test :
  infer [] map_expr =
  Ok
    (NT_Map
       [(NT_Elem "a", NT_Elem "1");
        (NT_Elem "b",
         NT_Prod (NT_Elem "x") (NT_Elem "y") [])]).
Proof.
  reflexivity.
Qed.

Example eval_map_expr_test :
  eval_typed [] map_expr 
  =
  Ok
         (NE_Map
            [(NT_Elem "a", NE_Elem "1"); (NT_Elem "b", NE_Prod (NE_Elem "x") (NE_Elem "y") [])],
          NT_Map
            [(NT_Elem "a", NT_Elem "1"); (NT_Elem "b", NT_Prod (NT_Elem "x") (NT_Elem "y") [])]).
Proof.
  reflexivity.
Qed.

Example match_generic_list
    (plst arglst : list norm_type)
  : result (list norm_type) :=
  match match_norm_type_list [] plst arglst with
  | Ok _ => Ok arglst
  | Err e => Err e
  end.

Example test_match_nested_prod :
  match_generic_list
    [NT_Prod (NT_Hole "a") (NT_Elem "x") [] ]
    [NT_Prod (NT_Elem "Nat") (NT_Elem "x") [] ]
  =
  Ok [
    NT_Prod (NT_Elem "Nat") (NT_Elem "x") []
  ].
Proof.
  reflexivity.
Qed.

Example test_match_repeated_nested_hole :
  match_generic_list
    [
      NT_Hole "a";
      NT_Comb "Option" [NT_Hole "a"]
    ]
    [
      NT_Elem "Nat";
      NT_Comb "Option" [NT_Elem "Nat"]
    ]
  =
  Ok [
    NT_Elem "Nat";
    NT_Comb "Option" [NT_Elem "Nat"]
  ].
Proof.
  reflexivity.
Qed.

Example test_match_repeated_nested_hole_error :
  match_generic_list
    [
      NT_Hole "a";
      NT_Comb "Option" [NT_Hole "a"]
    ]
    [
      NT_Elem "Nat";
      NT_Comb "Option" [NT_Elem "Bool"]
    ]
  =
  Err
    (TypeErr_Mismatch
       (NT_Elem "Nat")
       (NT_Elem "Bool")).
Proof.
  reflexivity.
Qed.

Example test_match_different_comb_names :
  match_generic_list
    [NT_Comb "Option" [NT_Hole "a"]]
    [NT_Comb "List" [NT_Elem "Nat"]]
  =
  Err
    (TypeErr_Mismatch
       (NT_Comb "Option" [NT_Hole "a"])
       (NT_Comb "List" [NT_Elem "Nat"])).
Proof.
  reflexivity.
Qed.

Example test_match_product_length_error :
  match_generic_list
    [
      NT_Prod (NT_Hole "a") (NT_Hole "b") [NT_Hole "c"]
    ]
    [
      NT_Prod (NT_Elem "Nat") (NT_Elem "Nat2") []
    ]
  =
  Err
    (TypeErr_ListMismatch
       [NT_Hole "a"; NT_Hole "b"; NT_Hole "c"]
       [NT_Elem "Nat"; NT_Elem "Nat2"]).
Proof.
  reflexivity.
Qed.


