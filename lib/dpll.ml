open List

(** Ce fichier contient les fonctions à compléter. *)

(** Fonctions utilitaires. *)

(** filter_map : ('a -> 'b option) -> 'a list -> 'b list
   disponible depuis la version 4.08.0 de OCaml dans le module List :
   pour chaque élément de `list', appliquer `filter' :
   - si le résultat est `Some e', ajouter `e' au résultat ;
   - si le résultat est `None', ne rien y ajouter.
   Attention, cette implémentation inverse l'ordre de la liste
*)
let filter_map filter list =
  let rec aux list ret =
    match list with
    | []   -> ret
    | h::t -> match (filter h) with
      | None   -> aux t ret
      | Some e -> aux t (e::ret)
  in aux list []

(* Ceci est un exemple de test unitaire pour la fonction filter_map. *)
let%test "filter_map" =
  (filter_map (fun x -> if x mod 2 = 0 then Some (x * 2) else None) [1; 2; 3; 4]) = [8; 4]

(* Voici d'autres exemples de tests unitaires dont vous pouvez vous inspirer pour tester vos fonctions. *)
let rec big_list n acc =
  if n <= 0 then acc else big_list (n-1) (n::acc)

(* On teste d'abord sur une petite liste.*)
let%test "length vide" = (length [] = 0)
let%test "length 1" = (length [1] = 1)
let%test "length 3" = (length [1;2;3] = 3)
(* Puis sur une grande liste pour vérifier qu'il n'y a pas de débordement de pile. *)
let%test "length big" = let big = 10000000 in (length (big_list big []) = big)


(** Voici une proposition de types pour une implémentation simple.
    Vous pouvez éventuellement changer les types dans un deuxième temps. *)
type literal = int
type clause = literal list
type cnf = clause list
type interpretation = int list
type resultat = Sat of interpretation | Unsat

(** Avec ce choix de type cette fonction est l'identité. *)
let cnf_of_int_list_list (l: int list list) : cnf = l

(** print_modele : resultat -> unit afficher le résultat *)
let print_modele: resultat -> unit = function
  | Unsat   -> print_string "UNSAT\n"
  | Sat modele -> print_string "SAT\n";
     let modele_trie = sort (fun i j -> (abs i) - (abs j)) modele in
     List.iter (fun i -> print_int i; print_string " ") modele_trie;
     print_string "0\n"

(** simplifie : literal -> cnf -> cnf 
   applique la simplification de l'ensemble des clauses en mettant
   le littéral l à vrai
   
   Principe de fonctionnement :
   - Itérer sur chaque clause grâce à filter_map
    -> Si la clause contient le litéral, alors on ne la renvoie pas car elle est considérée comme vraie par l'interprétation de l
    -> Sinon, on vérifie qu'elle ne contient pas sa polarité inverse grâce à list_filter, renvoyant donc la clause privée de la négation (interpretée à faux)
*)
let simplifie l clauses =
  filter_map (fun clause ->
    if List.mem l clause then None
    else Some (List.filter (fun x -> x <> -l) clause)
  ) clauses
;;

(** solveur_split_rec : cnf -> interpretation -> resultat
   exemple d'utilisation de `simplifie' cette fonction ne doit pas être modifiée, sauf si vous changez 
   le type de la fonction simplifie *)
let rec solveur_split_rec clauses interpretation =
  (* l'ensemble vide de clauses est satisfiable *)
  if clauses = [] then Sat interpretation else
  (* la clause vide n'est jamais satisfiable *)
  if mem [] clauses then Unsat else
  (* branchement *) 
  let l = hd (hd clauses) in
  let branche = solveur_split_rec (simplifie l clauses) (l::interpretation) in
  match branche with
  | Unsat -> solveur_split_rec (simplifie (-l) clauses) ((-l)::interpretation)
  | _    -> branche

let solveur_split clauses = solveur_split_rec clauses []

(** Solveur dpll récursif *)

(** pur : cnf -> literal option
    - si `clauses' contient au moins un littéral pur, retourne
      ce littéral ;
    - sinon renvoie None 
    
    
    Principe de fonctionnement :
    - Aplatir la liste grâce à flatten pour recupérer tous les litéraux en une liste unique
    - Pour chaque literal, chercher sa polarité inverse dans la liste
      -> S'il n'existe pas le rajouter à la liste retour
      -> Sinon passer à la prochaine itération
*)
let pur clauses =
  let entiere = List.flatten clauses in
  let rec aux clause =
    match clause with
    | [] -> None
    | literal :: reste -> if List.mem (-literal) entiere = false then Some literal else aux reste
  in aux entiere;; 

(** unitaire : cnf -> literal option
    - si `clauses' contient au moins une clause unitaire, retourne
      le littéral de cette clause unitaire ;
    - sinon renvoie None

    Ici nous avons créé une fonction auxiliaire à unitaire, appelée sans_doublons, car il semble y avoir une incompatibilité de version pour l'utilisation de List.sort_uniq compare
    
    Principe de fonctionnement :
    - Itérer sur la liste des clauses
    - Supprimer les doublons de chaque clause pour sécuriser en cas de litéral unitaire logique (x ∨ x), (x ∧ x)
    - Si la clause ne contient qu'un seul élément alors on retourne le litéral car par définition unitaire
*)
let sans_doublons l =
  let rec aux res l =
    match l with
    | [] -> res
    | h :: t -> if List.mem h res = false then aux (res @[h]) t else aux res t
  in aux [] l;;
  
let unitaire clauses =
  let rec aux_unitaire clauses = 
    match clauses with
    | [] -> None
    | clause :: reste ->
      match sans_doublons clause with
      | [x] -> Some x
      | _   -> aux_unitaire reste
  in aux_unitaire clauses
;;

(** solveur_dpll_rec : cnf -> interpretation -> resultat

  Principe de fonctionnement :
    - Si aucune clause : SAT.
    - Si une clause vide est présente : UNSAT.
    - Si un littéral unitaire l existe, simplifier par l et poursuivre.
    - Si un littéral pur l existe, simplifier par l et poursuivre.
    - Choisir un littéral l (tête de la première clause), essayer avec l ;
      en cas d’échec, essayer avec sa polarité inverse.
*)
let rec solveur_dpll_rec clauses interpretation =
  (* l'ensemble vide de clauses est satisfiable *)
  if clauses = [] then Sat interpretation else
  (* la clause vide n'est jamais satisfiable *)
  if mem [] clauses then Unsat else
  match unitaire clauses with
    (* Si un littéral unitaire est trouvé, simplifier par ce littéral *)
   | Some l -> solveur_dpll_rec (simplifie l clauses) (l :: interpretation)
   | None ->
     (match pur clauses with
      (* Si un littéral pur est trouvé, simplifier par ce littéral *)
      | Some l -> solveur_dpll_rec (simplifie l clauses) (l :: interpretation)
      | None ->
        let l = hd (hd clauses) in
        match solveur_dpll_rec (simplifie l clauses) (l :: interpretation) with
        | Sat _ as res -> res
        (* Si l'évaluation avec l échoue, essayer avec sa négation *)
        | Unsat -> solveur_dpll_rec (simplifie (-l) clauses) ((-l) :: interpretation))

let solveur_dpll clauses = solveur_dpll_rec clauses []


(* Tests Unitaires *)

let%test "sans_doublons_basic" = sans_doublons [1;1;2;-2;2] = [1;2;-2]

let%test "simplifie_l_1" =
  let clauses = [[1; -2; 3]; [-1; 2]; [4]] in
  (* simplifie avec l = 1 supprime la première clause (satisfaite)
     et enlève -1 de la seconde. *)
  (* NB: filter_map défini ci-dessus inverse l'ordre des clauses. *)
  simplifie 1 clauses = [[4]; [2]]

let%test "simplifie_l_neg2" =
  let clauses = [[1; -2; 3]; [-1; 2]; [4]] in
  (* simplifie avec l = -2 supprime la première clause (contient -2)
     et enlève 2 de la seconde. *)
  (* NB: ordre inversé par filter_map. *)
  simplifie (-2) clauses = [[4]; [-1]]

(* Tests pour pur *)
let%test "pur_some" =
  let clauses = [[1;2]; [-1;3]; [4]] in
  (* Les littéraux purs possibles sont 2, 3, 4; l'implémentation retourne le premier trouvé, ici 2. *)
  pur clauses = Some 2

let%test "pur_none" =
  let clauses = [[1; -2]; [-1; 2]] in
  pur clauses = None

(* Tests pour unitaire *)
let%test "unitaire_some" =
  let clauses = [[1;1]; [2; -1]; [-3]] in
  (* La première clause devient unitaire après dédoublonnage *)
  unitaire clauses = Some 1

let%test "unitaire_none" =
  let clauses = [[1;2]; [-1;-2]] in
  unitaire clauses = None

(* Vérification de satisfaction d'une interprétation sur une CNF *)
let clause_satisfaite interpretation clause =
  List.exists (fun lit -> List.mem lit interpretation) clause

let cnf_satisfaite interpretation clauses =
  List.for_all (clause_satisfaite interpretation) clauses

(* Tests pour solveur_dpll (avec unitaires et purs) *)
let%test "dpll_sat" =
  let phi = [[1; -2; 3]; [-1; 2]; [3; -4]; [4]] in
  (* Clause [4] est unitaire, puis le reste est satisfaisable. *)
  match solveur_dpll phi with
  | Unsat -> false
  | Sat i -> cnf_satisfaite i phi

let%test "dpll_unsat" =
  (* Formule contradictoire simple *)
  let phi = [[2]; [-2]] in
  match solveur_dpll phi with
  | Unsat -> true
  | Sat _ -> false

let%test "dpll_vide_sat" =
  (* Aucune clause -> SAT avec interprétation vide *)
  match solveur_dpll [] with
  | Sat i -> i = []
  | Unsat -> false