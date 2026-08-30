open Utilities



(******************************************************************************)
(*                                                                            *)
(*       TESS: Type-Evaluating Semantic System v.0.5  March, 2011             *) 
(*                                                                            *)
(*                David Van Bruwaene (dav33@cornell.edu)                      *)
(*                                                                            *)
(*        Copyright 2011 David Van Bruwaene. All rights reserved.             *)
(*              In development. Please do not distribute.                     *)
(*                                                                            *)
(******************************************************************************)
(******************************************************************************)
(*                                                                            *)
(*  Consists of a minimalist parser and  semantic interpreter                 *)
(*  with QR and applicative/external arguments by asymmetric                  *)
(*  Davidsonian logical form. Version of Cooper Storage from Kobele/Stabler   *)
(*  Rudimentary facility for creating editing and testing lexicons.           *)
(*  Output in ASCII, Dot, TikzTree, Linguex and ord. LaTeX.                   *)
(*                                                                            *)
(******************************************************************************)

(******************************************************************************)
(*Installation-Specific Parameters*********************************************)
let outputfilex = "/Users/davidvanbruwaene/Documents/lateximages/codegenerated/gnscrs/"
;;
let preamble = "\\documentclass[12pt,draft]{article}
\\usepackage{formalsemantics}
\\begin{document}
"
;;
let enddoc = "
\\end{document}"
;;
(******************************************************************************)


(******************************************************************************)
(*Use calls********************************************************************)


(******************************************************************************)
(*Type Declarations************************************************************)

(*Categorical features/selectors*)
type selectee =  
  | ST
  | PhV (*verbal phase*)
  | PhN (*nominal phase*)
  | DP
  | Det
  | Ld (*introduces grammatical object*)
  | NP
  | N
  | Nmbr
  | Sg (*singular*)
  | Pl (*plural*)
  | Col (*collective*)
  | EXPL
  | Adj
  | VP
  | VB
  | Lv
  | LvP
  | SubVP
  | SubVB
  | SubLv
  | LAppl
  | LApplP
  | HAppl
  | HApplP
  | Va
  | Lt (*introduces subordinate clauses*)
  | PASS
  | C
  | P
  | Lp
  | AGRS (*attract grammatical subject*)
  | AGRO (*attract grammatical object*)
  | AGRIO (*attract grammatical indirect object*)
  | CGRO (*comitative grammatical object???*)
  | CGRIO
  | PERF
  | PROG 
  | K (*case*)
  | K2
  | Q
  | Q2
  | H (*happening*)
  | X
  | Y
  | I
  | T1
  | T2
  | T3
  | T4
  | T5
  | T6
  | T7
  | T8
  | T9
  | E1
  | E2
  | E3
  | E4
  | E5
  | E6
  | E7
  | E8
  | E9
  | None;;

(*Lexical label conversion*)
let selectee_index = 
[
  (ST, "s");
  (PhV, "phV"); (*verbal phase*)
  (PhN, "phN"); (*nominal phase*)
  (DP, "DP");
  (Det, "D");
  (Ld, "d");
  (NP, "NP");
  (N, "n");
  (Nmbr, "num");
  (Sg, "sg"); (*singular*)
  (Pl, "pl"); (*plural*)
  (Col, "col"); (*collective*)
  (EXPL, "expl");
  (Adj, "Adj");
  (VP, "VP");
  (VB,"V");
  (Lv, "v");
  (LvP, "Vactive"); (*active voice*)
  (SubVP, "subVP");
  (SubVB, "subV");
  (SubLv, "subv");
  (LApplP, "LApplP");
  (HAppl, "HAppl");
  (HApplP, "HApplP");
  (LAppl, "LAppl");
  (Va,   "Va");
  (Lt, "t");
  (PASS, "pass");
  (C, "c");
  (P, "P");
  (Lp, "p");
  (AGRS, "agrS");
  (AGRO, "agrO");
  (AGRIO, "agrIO");
  (CGRO, "cgrO");
  (CGRIO, "cgrIO");
  (PERF, "perf");
  (PROG, "prog");
  (K, "k");
  (K2, "k'");
  (Q, "q");
  (Q2, "q'");
  (H, "h");(*happening*)
  (X, "x");
  (Y, "y");
  (I, "i");
  (T1, "t1");
  (T2, "t2");
  (T3, "t3");
  (T4, "t4");
  (T5, "t5");
  (T6, "t6");
  (T7, "t7");
  (T8, "t8");
  (T9, "t9");
  (E1, "e1");
  (E2, "e2");
  (E3, "e3");
  (E4, "e4");
  (E5, "e5");
  (E6, "e6");
  (E7, "e7");
  (E8, "e8");
  (E9, "e9");
  (None, "nil");
];;

(*Selectees*)  
type selector = 
  | Cat (*category item*)
  | Right (*merge on right*)
  | Left (*merge on left*) 
  | CRight (*copy to merge on right*)
  | CLeft (*copy to merge on left*)
  | Minus (*available to be moved*)
  | SMinus (*available for covert movement*)
  | Pos (*trigger movement (merge with moved term)*)
  | SPos (*trigger silent/covert movement (replace subtree with moved term)*)
  | Join (*triggers conjunctive joining of sequences of mis-typed expressions*)
  | MinusJoin (*triggers conjunctive joining of sequences of mis-typed expressions*);;
 
(*Categories/features*)
type feature = selectee * selector;;

(*phonological units*)
type lexeme = string;;

(*terms*)
type term = lexeme list * feature list;;

(*phrase---The primary syntactic type*)
type phrase = 
| Terminal of term 
| LNode of phrase * phrase  
| RNode of phrase * phrase;;

(******************************************************************************)
(*Types for logical forms*)
(*Semantic Types*)
type value = E  | S  | TF | CF of value * value | EMPTY;;

(*Generalized quantifiers*) 
(*(type <1,1>, as opposed to polyadic quantifiers or type <1,2>) *)
type gq = All | Some | The | Each | Most | With ;;

type variable = string;;

(*Major semantic type*)
type expression = 
  (*Expressions in LF*)
  | Name of string (*Proper Names*)
  | LV of variable (*Lambda expression variable*)
  | V of variable (*Variables*)
  | PV of variable (*Plural Variables*)
  | T of string * expression list (*Relations*)   
  | Neg of expression           (*Negation*)
  | Impl of expression * expression (*Implies*)
  | Bicond of expression * expression (*Bi-conditional*)
  | Conj of expression * expression	(*Conjunction*)	 
  | Disj of expression * expression (*Disjunction*)
  | Plus of  expression * expression (*sum of variables*)
  | Ex of expression * expression (*existential quantifier*)
  | Un of expression * expression (*universal quantifier*)
  | RECIP of expression * expression (*reciprocator*)
  | R of expression * expression (*Restricted quantifier*)
  | Run of expression * expression * expression (*restricted universal quantifier*)
  | Rex of expression * expression * expression (*restricted existential quantifier*)
  | Fu of expression (*fusion*)
  | D of gq * expression * expression * expression (*Determiners*)
  | Com of gq * expression * expression * expression (*Comitative quantifiers*)
  | Num of int * expression * expression * expression (*Numerals*)
  | PQ of gq * expression * expression (*polyadic quantifier for Dalrymple's RECIP*)
  | PlurPart of expression * expression (*plural part*)
  | AtPlurPart of expression * expression (*atomic plural part*)
  | Part of expression * expression (*mereological part*)
  | Identity of expression * expression
  | NonIdentity of expression * expression 
(*For interpreter*)
  | Vcs of unit (*Vacuous*)
  | Lambda of (value * (expression -> expression)) 
  | SClose of  expression
  | EClose of  expression;;

type stage = expression * phrase * expression;;

(******************************************************************************)

(*Linguistic Categories********************************************************)

(*Inflective variants of root words*)
module  Inflctn =
struct
  type t = lexeme
  let compare = compare
end
module Inflection = Set.Make(Inflctn);;

(*Lexicon with semantic, syntactic, and morphological content*)
module  Lxcn =
struct
  type t = {
    morphology: Inflection.t;
    syntactic_cat: term;
    expression: expression}  
  let compare = compare
end
module  Lexicon = Set.Make(Lxcn);;

(*Derivations at each stage*)
module  Derivation =
struct
  type t = 
   | Lexical of stage
   | Move of stage * t
   | Merge of stage * t list
  let compare = compare
end
module  Derivation_set = Set.Make(Derivation);;

(******************************************************************************)
(*EXCEPTIONS*******************************************************************)

exception StrangeChart;; (*used in various tree-makers*)
exception Not_terminal;; (*used in getlex, etc.*)
exception FailedLambdaApplication;; (*used in apply and function_application*)
exception Uninterpretable;; (*used in readable_LF and tex_writer*) 
exception ApplicationFailure;; (*used in type_driven engine*)
exception No_head;; (*Used in get_feature*)
exception EmptyFeatureList;; (*used in checkfeature*)
exception NoMerge;; (*used in merge*)
exception NoMinus;; (*used in moveleft/covertmove*)
exception SMCViolation;; (*used in moveleft/covertmove*)
exception FailedMove;; (*used in move*)
exception StorageFailure;; (*used in merge*)
exception Not_mg_tree;; (*used in lfmakers*)
exception NoExpression;;(*used in close*)
exception Emptytype;;(*used in read_type*)

(******************************************************************************)
(*Helper Functions*************************************************************)
(******************************************************************************)

(******************************************************************************)
(*Variable Generators**********************************************************)

let abstraction =
   object 
     val mutable x = Stack.create ()
     method add (y: expression) = Stack.push y x
     method take =  Stack.pop x
     method borrow = try Stack.top x with Stack.Empty -> (V "Empty Store") 
     method reset = Stack.clear x
   end;;

let genabstracvar = 
  let n = ref 0 in
  fun switch -> 
    match switch with 
    | 0 -> let x = "mu_{"^(string_of_int !n)^"}" in  x
    | 1 -> n := (!n)+1; let x =  "mu_{"^(string_of_int !n)^"}" in  x
    | 13 -> n := 0; "" (*reset*)
    | _ -> "x_{"^(string_of_int (!n+1))^"}";;

let stage_index = 
  let m = ref 0 in
  fun switch -> 
    match switch with 
    | 0 -> !m
    | 1 -> m := (!m)+1; !m
    | 2 -> m := (!m)-1; !m
    | 13 -> m := 0; !m (*reset*)
    | _ -> !m;;

let gensingular = 
  let n = ref 0 in
  fun switch -> 
    match switch with 
    | 0 -> let x = "x_{"^(string_of_int !n)^"}" in  x
    | 1 -> n := (!n)+1; let x =  "x_{"^(string_of_int !n)^"}" in  x
    | 13 -> n := 0; "" (*reset*)
    | _ -> "x_{"^(string_of_int (!n+1))^"}";;

let genevent = 
  let n = ref 0 in
  fun switch ->
    match switch with 
    | 0 -> let x = "s_{"^(string_of_int !n)^"}" in  x
    | 1 -> n := (!n)+1; let x =  "s_{"^(string_of_int !n)^"}" in  x
    | 13 -> n := 0; "" (*reset*)
    | _ -> "x_{"^(string_of_int (!n+1))^"}";;

let genpredicate = 
  let n = ref 0 in
  fun switch -> 
    match switch with 
    | 0 -> let x = "P_{"^(string_of_int !n)^"}" in  x
    | 1 -> n := (!n)+1; let x =  "P_{"^(string_of_int !n)^"}" in  x
    | 13 -> n := 0; "" (*reset*)
    | _ -> "x_{"^(string_of_int (!n+1))^"}";;

let genplural = 
  let n = ref 0 in
  fun switch -> 
    match switch with 
    | 0 -> let x = "xx_{"^(string_of_int !n)^"}" in  x
    | 1 -> n := (!n)+1; let x =  "xx_{"^(string_of_int !n)^"}" in  x
    | 13 -> n := 0; "" (*reset*)
    | _ -> "x_{"^(string_of_int (!n+1))^"}";;

let genplurevent = 
  let n = ref 0 in
  fun switch -> 
    match switch with 
    | 0 -> let x = "ss_{"^(string_of_int !n)^"}" in  x
    | 1 -> n := (!n)+1; let x =  "ss_{"^(string_of_int !n)^"}" in  x
    | 13 -> n := 0; "" (*reset*)
    | _ -> "x_{"^(string_of_int (!n+1))^"}";;

let genint = 
  let n = ref 0 in
  fun switch -> 
    match switch with 
    | 0 -> let x = string_of_int !n in  x
    | 1 -> n := (!n)+1; let x = string_of_int !n in x     
    | 13 -> n := 0; "" (*reset*)
    | _ -> string_of_int !n;;

let reset_all_var = function () ->
ignore (abstraction#reset);
ignore (stage_index 13);;
ignore (genabstracvar 13);
ignore (gensingular 13); 
ignore (genevent 13); 
ignore (genpredicate 13);
ignore (genplural 13); 
ignore (genplurevent 13);
();;

(******************************************************************************)
(*Operations on logical forms**************************************************)
(*
let rec f_all_exp = fun f exp  -> 
 match exp with
  | LV x -> f exp
  | V string -> f exp
  | Name string -> f exp
  | Vcs () -> f exp
  | Fu term ->  f (Fu (f_all_exp f term))
  | T (string,lambdalist) -> f (T ( string ,(List.rev (List.fold_left (fun prev cur -> (f_all_exp f cur)::prev) [] lambdalist)))) 
  | Ex (string,lambda) -> f (Ex ((f_all_exp f string),(f_all_exp f lambda)))
  | Rex (string,lambda1,lambda2) -> f ((Rex ((f_all_exp f string ), (f_all_exp f lambda1 ), (f_all_exp f lambda2 ))))
  | Un (string,lambda) -> f (Un ((f_all_exp f string ),(f_all_exp f lambda )))
  | Run (string,lambda1,lambda2) ->  f (Run ((f_all_exp f string ), (f_all_exp f lambda1 ), (f_all_exp f lambda2 )))
  | R (lambda1 , lambda2 ) ->  f (R ((f_all_exp f lambda1 ), (f_all_exp f lambda2 )))
  | D (The,string,lambda1,lambda2) -> f (D (The, (f_all_exp f string ), (f_all_exp f lambda1 ), (f_all_exp f lambda2 )))
  | D (Some,string,lambda1,lambda2) -> f (D (Some, (f_all_exp f string ), (f_all_exp f lambda1 ), (f_all_exp f lambda2 )))
  | D (Most,string,lambda1,lambda2) -> f (D (Most, (f_all_exp f string ), (f_all_exp f lambda1 ), (f_all_exp f lambda2 )))
  | D (Each,string,lambda1,lambda2) -> f (D (Each, (f_all_exp f string ), (f_all_exp f lambda1 ), (f_all_exp f lambda2 )))
  | D (All,string,lambda1,lambda2) -> f (D (All, (f_all_exp f string ), (f_all_exp f lambda1 ), (f_all_exp f lambda2 )))
  | RECIP (lambda1,lambda2) -> f (RECIP ((f_all_exp f lambda1 ), (f_all_exp f lambda2 )))
  | Plus (lambda1,lambda2) -> f (Plus ((f_all_exp f lambda1 ), (f_all_exp f lambda2 )))
  | Com (With,lambda1,lambda2,lambda3) -> f (Com (With, (f_all_exp f lambda1 ), (f_all_exp f lambda2 ), (f_all_exp f lambda3 )))
  | Num (number,string,lambda1,lambda2) -> f (Num (number, (f_all_exp f string ), (f_all_exp f lambda1 ), (f_all_exp f lambda2 )))
  | Conj (l,r)-> f (Conj ((f_all_exp f l ), (f_all_exp f r )))
  | Disj (l,r)-> f (Disj ((f_all_exp f l ), (f_all_exp f r )))
  | Part (l,r)-> f (Part ((f_all_exp f l ), (f_all_exp f r )))
  | Identity (l,r)-> f (Identity ((f_all_exp f l ), (f_all_exp f r )))
  | NonIdentity (l,r)-> f (NonIdentity ((f_all_exp f l ), (f_all_exp f r )))
  | PlurPart (l,r)-> f (PlurPart ((f_all_exp f l ), (f_all_exp f r )))
  | AtPlurPart (l,r)-> f (AtPlurPart ((f_all_exp f l ), (f_all_exp f r )))
  | Impl (l,r)-> f (Impl ((f_all_exp f l ), (f_all_exp f r )))
  | Bicond (l,r)-> f (Bicond ((f_all_exp f l ), (f_all_exp f r )))
  | SClose log -> SClose  (f_all_exp f log)
  | EClose log -> EClose (f_all_exp f log)
  |_ -> f exp;; *)

(*
(*does t1 occur in t2?*)
let exp_occurs_in = fun t1 t2 ->
  let switch = ref false in 
  let probe = function exp -> if exp = t1 then (switch := true;exp)  else exp in
(ignore (f_all_exp probe  t2)); !switch;;

(*does t1 occur free as an expression in any of the subexpressions in the logform t2?*)
let  exp_occurs_free = fun exp log ->
  let switch = ref false in 
  let rec isfree = fun t1 t2 bndlst ->
  let probe = function log -> match log with
    | Lambda (vl,exp,log) -> Lambda (vl,exp, (isfree t1 log (exp::bndlst)))
    | exp -> if (List.mem t1 bndlst) then log else 
      if (exp_occurs_in t1 exp) = true then (switch := true;log) else log in
 f_all_exp probe log in
ignore (isfree exp log []); !switch ;;


(*Get the type of a  logicalform*)
let rec read_type = function logform -> 
  let strip_first = function tp -> match tp with
  | CF (tp1,tp2) -> tp2
  | EMPTY -> raise Emptytype
  | TF -> raise Emptytype
  | S -> raise Emptytype
  | E -> raise Emptytype in
match logform with
  | Lambda (tp, var, log) -> CF (tp, (read_type log)) 
  | Apply (log1 , log2) -> (try strip_first (read_type log1) with Emptytype -> (read_type log1))
  | Conjoin loglist -> TF
  | SClose log -> CF (S, (read_type log)) 
  | EClose log -> CF (E, (read_type log)) 
  | Transform ((ft, exp), log) -> read_type log
  | V str -> if not (str = "") then if String.get str 0 = 's' then S else E else E
  | Vcs () -> EMPTY
  | _ -> TF ;;

(*respects bindings*)
let saturate = fun subee subor inthis ->
  let probe = function cur -> if (cur = subor) && (exp_occurs_free cur inthis) then subee else cur in
 (f_all_exp probe  inthis);;


(*lambda conversion*)
let rec conversion = fun logform1 logform2 ->
match logform1,logform2 with
  | _ , Vcs () -> logform1
  | LV _,_-> Apply (logform1,logform2)
  | Lambda (vl,exp1,_), Apply ((Lambda (vlb,expb,logb)),log3) ->  conversion logform1 
     (conversion (Lambda (vlb,expb,logb)) log3)
  | Lambda (vl,exp1,(Conjoin cnjcts)), _ ->  if (read_type logform2) = vl then 
       conversion (Conjoin cnjcts) logform2 else logform1
  | Lambda (vl,exp1,log1), _ -> if (read_type logform2) = vl then (saturate logform2 exp1 log1) else logform1
  | Conjoin cnjcts, _ -> Conjoin (List.map (function cur -> conversion cur logform2) cnjcts) 
  | Apply (Lambda (vl,exp1,loga), Lambda (vlb,expb,logb)), _ ->  conversion (Lambda (vl,exp1,loga)) 
     (conversion (Lambda (vlb,expb,logb)) logform2)
  | Apply (log1,log2), _ -> conversion (conversion log1 log2) logform2
  | SClose log1, _ -> SClose (conversion log1 logform2) 
  | EClose log1, _ -> EClose (conversion log1 logform2) 
  | Transform ((ft, exp) , log1), _ -> Transform ((ft, exp) ,(conversion log1 logform2))
  | _,_ -> Apply (logform1,logform2);;

let rec simplify = fun phi -> f_all_exp (function cur -> match cur with 
     | Apply (psi1,psi2) -> conversion (simplify psi1) (simplify psi2)
     | _ -> cur) phi;;*)

(******************************************************************************)
(*Miscellaneous****************************************************************)

(*Create set of morphological variants from list*)
let infl= fun lst -> List.fold_left (fun cur next ->Inflection.union cur next) 
  Inflection.empty (List.map (function x->Inflection.singleton (String.lowercase_ascii x)) lst);;

let get_stage = function
  | Derivation.Lexical ((stage,_ ,_ ) ) -> stage
  | Derivation.Move ((stage,_ , _ ), _ ) -> stage
  | Derivation.Merge ((stage,_ , _ ) , _ ) -> stage;;  

let get_term = function
  | Derivation.Lexical ((_,trm , _) ) -> trm
  | Derivation.Move ((_,trm , _), _ ) -> trm
  | Derivation.Merge ((_,trm , _) , _ ) -> trm;;  

let get_expr = function
  | Derivation.Lexical ((_,_ , expr ) ) -> expr
  | Derivation.Move ((_,_ , expr ), _ ) -> expr
  | Derivation.Merge ((_,_ , expr ) , _ ) -> expr;;  

let change_index = fun stage newindex -> match stage with
  | Derivation.Lexical ((ind,trm , b) ) -> Derivation.Lexical ((newindex,trm , b) )
  | Derivation.Move ((ind,trm , b), c ) -> Derivation.Move ((newindex,trm , b), c )
  | Derivation.Merge ((ind,trm , b) , c ) -> Derivation.Merge ((newindex,trm , b) , c );;  

let allpairs f set1 set2 = 
Derivation_set.fold (fun cur1 prev1 ->
	 Derivation_set.fold
	(fun cur2 prev2 ->
	 Derivation_set.union (f cur1 cur2) prev2) set2 prev1) 
         set1 Derivation_set.empty;;

let allind f set  = Derivation_set.fold 
  (fun cur prev -> Derivation_set.union (f cur)  prev) set Derivation_set.empty;;

(******************************************************************************)
(*Make input*******************************************************************)

let makelexcat = fun ftrs expr ->
  let rec makelex = fun  morph ->
  match morph with
    | ((word, logformword , inflc)::tl ) -> 
     {Lxcn.morphology = infl(inflc);
      Lxcn.syntactic_cat = ([word],ftrs);
      Lxcn.expression = expr logformword}::makelex tl 
    | []->[] in
function x -> makelex x;;

(******************************************************************************)
(*Function Application*********************************************************)
(*naive function application*)
let rec naiveapply = fun first second -> match first with
  | Lambda (_ , fnctn) -> fnctn second 
  |_-> first;;

let rec make_dummy = function tipe -> match tipe with
  | TF -> Vcs ()
  | E -> V ""
  | S -> V ""
  | CF ( lf , rt ) -> Lambda (lf , function x -> (make_dummy rt))
  | _ -> Vcs ();;

let rec read_type = function expr -> match expr with
  | Lambda (vl, _ ) -> CF (vl, read_type (naiveapply expr (make_dummy vl)))
  | V str -> if not (str = "") then if  String.get str 0 = 's' then S else E else E 
  | Vcs () -> EMPTY
  | _ -> TF;;

(*Typed function application*)
let rec apply = fun first second -> match first with
  | Lambda (tipe , fnctn) -> if tipe = (read_type second) then 
      fnctn second else first 
  |_-> first;;

let  function_application  = fun lexp rexp -> 
if lexp = Vcs () then rexp else
if rexp = Vcs () then lexp else
match (read_type lexp), (read_type rexp)
with
  | CF (a,b) ,c -> if a = c then 
     (apply lexp rexp) else Vcs ()  (*FA*)
  | a, CF (b,c) -> if a = b then 
     (apply rexp lexp) else  Vcs () (*FA converse*)
  | _ -> Vcs ();; 

(******************************************************************************)
(*Pretty-Output****************************************************************)
(******************************************************************************)

(******************************************************************************)
(*Lexical label conversion*****************************************************)

(*Outputs ASCII symbols*)
let ftrtostr = function 
  | (slee,Cat) -> List.assoc slee selectee_index
  | (slee,Left) -> "="^(List.assoc slee selectee_index)^"(l)"
  | (slee,Right) -> "="^(List.assoc slee selectee_index)^"(r)"
  | (slee,CLeft) ->  "<="^(List.assoc slee selectee_index)^"(r)"
  | (slee,CRight) ->  "=>"^(List.assoc slee selectee_index)^"(r)"
  | (slee,Minus) ->  "-_"^(List.assoc slee selectee_index)
  | (slee,SMinus) ->  "-"^(List.assoc slee selectee_index)
  | (slee,Pos) -> "+_"^(List.assoc slee selectee_index)
  | (slee,SPos) -> "+"^(List.assoc slee selectee_index)
  | (slee,Join) -> "&"^(List.assoc slee selectee_index)
  | (slee,MinusJoin) -> "&_"^(List.assoc slee selectee_index);;

(*Outputs text-mode LaTeX symbols*)
let ftrtotex = function
  | (slee,Cat) -> List.assoc slee selectee_index
  | (slee,Left) -> "$=$"^(List.assoc slee selectee_index)^"$(\\textsf{l})$"
  | (slee,Right) -> "$=$"^(List.assoc slee selectee_index)^"$(\\textsf{r})$"
  | (slee,CLeft) ->  "$\\Leftarrow$"^(List.assoc slee selectee_index)^
    "$(\\textsf{r})$"
  | (slee,CRight) ->  "$\\Rightarrow$"^(List.assoc slee selectee_index)^
    "$(\\textsf{r})$"
  | (slee,Minus) ->  "$-$\\ul{"^(List.assoc slee selectee_index)^"}"
  | (slee,SMinus) ->  "$-$"^(List.assoc slee selectee_index)
  | (slee,Pos) -> "$\\pm$"^(List.assoc slee selectee_index)
  | (slee,SPos) -> "$+$"^(List.assoc slee selectee_index)
  | (slee,Join) -> "$\\binampersand\\type{"^(List.assoc slee selectee_index)^"}"
  | (slee,MinusJoin) -> "$\\ul{\\binampersand}\\type{"^(List.assoc slee selectee_index)^"}";;

(*Convert feature terms into ASCII*)
let lexitmtostr = function
  | (dh::dtl,wh::wtl)-> (List.fold_left 
      (fun prev cur -> prev^"."^(ftrtostr cur)) (ftrtostr wh) wtl)^"."^ 
      (List.fold_left (fun prev cur -> prev^"."^cur) dh dtl) 
  | (dh::dtl,[]) -> List.fold_left (fun prev cur -> prev^"."^cur) dh dtl
  | ([],wh::wtl)-> List.fold_left 
      (fun prev cur -> prev^"."^(ftrtostr cur)) (ftrtostr wh) wtl
  | _ -> "\\emp";;

(*Convert feature terms into text-mode LaTeX*)
let lexitmtotex = function
  | (dh::dtl,wh::wtl)->(List.fold_left 
      (fun prev cur -> prev^"."^(ftrtotex cur)) (ftrtotex wh) wtl)^
      "."^(List.fold_left (fun prev cur -> prev^"."^cur) dh dtl)
  | (dh::dtl,[])->List.fold_left (fun prev cur -> prev^"."^cur) dh dtl
  | ([],wh::wtl)->List.fold_left 
      (fun prev cur -> prev^"."^(ftrtotex cur)) (ftrtotex wh) wtl  
  | _ -> "\\emp";;

(******************************************************************************)
(**************Type-label conversion******************************************)

(*Outputs ASCII symbols*)
let rec typetostring = fun tipe -> match tipe with
  | E-> "e"
  | S -> "s"
  | TF-> "t"
  | CF(a,b)-> "<"^(typetostring( a))^","^(typetostring(b))^">"
  | EMPTY-> "Empty";;

(*Outputs text-mode LaTeX symbols*)
let  typetotex = fun tpe -> 
let rec totex = fun tipe -> match tipe with
  | E-> "\\mtt{e}"
  | S -> "\\mtt{s}"
  | TF-> "\\mtt{t}"
  | CF(a,b)-> "{\\<"^(totex a)^"\\text{,}"^(totex b)^">}"
  | EMPTY-> "\\mtt{EMPTY}" in
match tpe with
  | CF(a,b) -> "\\ensuremath{<}"^(totex a)^"\\text{,}"^(totex b)^"\\!\\!\\ensuremath{>}"
  | _ -> totex tpe;;

(******************************************************************************)
(*Lexer************************************************************************)
(******************************************************************************)

(*Leaves of derivation process*)
let lexical lxcn = fun sym  -> 
try 
  let lexent = List.find (function x-> Inflection.mem 
    (String.lowercase_ascii sym) (x.Lxcn.morphology)) lxcn in
  let ntrp =  lexent.Lxcn.expression in
  let trmnl = Terminal lexent.Lxcn.syntactic_cat in
  Derivation_set.singleton (Derivation.Lexical (Vcs (),trmnl , ntrp ))
with _ -> Derivation_set.empty;;

(*Leaves of derivation process for syntax only*)
let mgleaves lxcn = fun sym  -> 
try 
  let lexent = List.find (function x-> Inflection.mem 
    (String.lowercase_ascii sym) (x.Lxcn.morphology)) lxcn in
  let trmnl =  Terminal lexent.Lxcn.syntactic_cat in
  Derivation_set.singleton (Derivation.Lexical (Vcs (), trmnl , Vcs ()))
with _ -> Derivation_set.empty;;


(******************************************************************************)
(*Minimalist helper functions**************************************************)

(*Returns the head of a term*)
let rec head = function term -> match term with
  | Terminal hd ->  hd
  | RNode (_,t2)-> head t2
  | LNode (t1,_)-> head t1;;

(*Returns a copy of a tree with the head changed to newhead*)
let rec chead = fun term newhead -> match term with
  | Terminal _ ->  Terminal newhead
  | RNode (t1,t2) -> RNode (t1,(chead t2 newhead))
  | LNode (t1,t2) -> LNode ((chead t1 newhead),t2);;

(*Returns the first feature of the head of a term*)
let get_feature = function term -> 
  try List.hd (snd (head term))
  with Failure "hd" -> raise No_head;;

(*Returns a copy of the tree with the first feature of the head removed*)
  let rec checkfeature = function tree -> match tree with
  | Terminal (d,_::tl) -> Terminal (d,tl)
  | LNode (t1,t2) -> LNode (checkfeature t1,t2)
  | RNode (t1,t2) -> RNode (t1,checkfeature t2)
  |_-> raise EmptyFeatureList;;

(*Returns a copy of the tree with the first feature of the head changed*)
  let rec changefeature = fun tree newft -> match tree with
  | Terminal (d,_::tl) -> Terminal (d,newft::tl)
  | LNode (t1,t2) -> LNode (changefeature t1 newft,t2)
  | RNode (t1,t2) -> RNode (t1,changefeature t2 newft)
  |_-> raise EmptyFeatureList;;

let get_snd_feature = fun syn -> try get_feature (checkfeature syn) with _ -> get_feature syn;;
let check_two_feature = fun syn -> try checkfeature (checkfeature syn) with _ -> checkfeature syn;;
let check_snd_feature = fun syn -> try changefeature (checkfeature syn) (get_feature syn) with _ -> syn;;


(*Checks to see if all feature lists of a tree's leaves are empty but the head which is ST *)
let isclosed = function tr -> 
  let rec checked = function stree -> match stree with
    | Terminal (d,w) -> (w = [] && not ((d,w) = (head tr))) || 
      ((d,w) = (head tr) && w = [(ST,Cat)])
    | RNode (t1,t2) -> checked t1  && checked t2 
    | LNode (t1,t2) -> checked t1  && checked t2  in
checked tr ;;

(*Determines if stree is a (possibly non-unique) maximal projection in tree *)
let ismaxproject = fun stree tree ->
  let rec findmaxproject = fun tr -> match tr with
    | Terminal _ -> if tr = stree then [tr] else []
    | RNode (t1,t2) -> if tr = stree then tr::(findmaxproject t1)  else (findmaxproject  t1) 
    | LNode (t1,t2) -> if tr = stree then tr::(findmaxproject  t2) else (findmaxproject  t2)
  in
not ((findmaxproject  tree)=[]);;
 
(*Replaces subtree stree with newstree in tree*)
let rec replstree = fun tree stree newstree ->
if tree=stree then newstree else
 match tree with
  | Terminal _ -> tree
  | RNode (t1,t2) -> RNode (replstree t1 stree newstree,replstree t2 stree newstree)
  | LNode (t1,t2) -> LNode (replstree t1 stree newstree,replstree t2 stree newstree);;

(*Find unique matching maximal projection if available*)
let moving_term = fun tr selctr -> 
let matchposmin = fun lftr rftr -> match (lftr,rftr) with
  | ((a,Minus)::_,(b,selctr)::_) ->  a = b 
  | ((a,SMinus)::_,(b,selctr)::_) ->  a = b 
  |_-> false in
let rec findminus = fun tree stree -> 
match (tree,(head tree), (head stree)) with    
  | (Terminal _, (_,ft1), (_,ft2)) ->  if matchposmin ft1 ft2 then [tree] else []
  | (RNode (lteknon,rteknon),(_,ft1), (_,ft2)) -> 
       if matchposmin ft1 ft2 then tree::(findminus lteknon stree)@(findminus rteknon stree) else 
      (findminus lteknon stree)@(findminus rteknon stree) 
  | (LNode (lteknon,rteknon),(_,ft1), (_,ft2)) -> 
if matchposmin ft1 ft2 then tree::(findminus lteknon stree)@(findminus rteknon stree) else 
    (findminus lteknon stree)@(findminus rteknon stree) in
  match List.filter (function x -> 
    ismaxproject x tr) (findminus tr tr) with 
  | []-> raise NoMinus
  | [t2]  -> t2
  |_-> raise SMCViolation;;

(*Gets moving subtree for whichever kind of move applies, if any*)
let move_me = fun tr -> 
try moving_term tr Pos with _ -> 
try moving_term tr SPos with _ -> raise FailedMove;;  

let switch_to_minus = fun ftr -> match ftr with
  | (a,Pos) -> (a,Minus)
  | (a,SPos) -> (a,SMinus)
  |_-> raise FailedMove;;

(*QR***********************************************************************)
(*Returns list of logforms with head feature ft*)
let rec recall_stage = fun ft cur_stage  ->
 match cur_stage with
  | Derivation.Lexical (ind ,syn , sem)  -> if (get_feature syn) = ft then [Derivation.Lexical (ind,(checkfeature syn),sem)] else []
  | Derivation.Move ((ind , syn, sem),stg) -> if  (get_feature syn) = ft then Derivation.Move ((ind,(checkfeature syn),sem),stg)::(recall_stage ft stg ) else (recall_stage ft stg )
  | Derivation.Merge ((ind , syn,sem), stglst) -> if (get_feature syn) = ft then Derivation.Merge ((ind,(checkfeature syn),sem), stglst)::(List.flatten (List.map (recall_stage ft) stglst))
    else List.flatten (List.map (recall_stage ft) stglst);;

let rec snd_ft_recall_stage = fun ft cur_stage  ->
 match cur_stage with
  | Derivation.Lexical (ind ,syn , sem)  -> if (get_snd_feature syn) = ft then [Derivation.Lexical (ind,(check_two_feature syn),sem)] else []
  | Derivation.Move ((ind , syn, sem),stg) -> if  (get_snd_feature syn) = ft then Derivation.Move ((ind,(check_two_feature syn),sem),stg)::(snd_ft_recall_stage ft stg ) else (snd_ft_recall_stage ft stg )
  | Derivation.Merge ((ind , syn,sem), stglst) -> if (get_snd_feature syn) = ft then Derivation.Merge ((ind,(check_two_feature syn),sem), stglst)::(List.flatten (List.map (snd_ft_recall_stage ft) stglst))
    else List.flatten (List.map (snd_ft_recall_stage ft) stglst);;

let get_fst_feature_stage = fun feature stage  ->
match stage with 
  | Derivation.Lexical (ind, syn , sem) -> get_feature syn
  | Derivation.Move ((ind, syn, sem),stg) -> get_feature syn 
  | Derivation.Merge ((ind, syn, sem),stg) -> get_feature syn;;

let get_snd_feature_stage = fun feature stage  ->
match stage with 
  | Derivation.Lexical (ind, syn , sem) -> get_snd_feature syn
  | Derivation.Move ((ind, syn, sem),stg) -> get_snd_feature syn 
  | Derivation.Merge ((ind, syn, sem),stg) -> get_snd_feature syn;;

let repl_syn_stage = fun  stage newsyn  ->
match stage with 
  | Derivation.Lexical (ind, _ , sem) -> Derivation.Lexical (ind, newsyn , sem)
  | Derivation.Move ((ind, syn, sem),stg) ->    Derivation.Move ((ind, newsyn, sem),stg)
  | Derivation.Merge ((ind, syn, sem),stg) ->    Derivation.Merge ((ind, newsyn, sem),stg);;

let check_all_features = fun fetr stag ->
let rec chk_ft = fun feature stage substage -> 
  let shtage = if (get_fst_feature_stage feature stage) = feature then repl_syn_stage stage (check_snd_feature (get_term stage)) else stage in
match shtage with 
  | Derivation.Lexical (ind, syn , sem) -> shtage
  | Derivation.Move ((ind, syn, sem),stg) -> Derivation.Move ((ind,syn,sem),  chk_ft feature stg substage)
  | Derivation.Merge ((ind, syn, sem),stg) -> Derivation.Merge ((ind,syn,sem), List.map (function cur -> chk_ft feature cur substage) stg) in
chk_ft fetr stag stag;; 


let snd_ft_check_all_features = fun fetr stag ->
let rec chk_ft = fun feature stage substage -> 
  let shtage = if (get_snd_feature_stage feature stage) = feature then repl_syn_stage stage (check_snd_feature (get_term stage)) else stage in
match shtage with 
  | Derivation.Lexical (ind, syn , sem) -> shtage
  | Derivation.Move ((ind, syn, sem),stg) -> Derivation.Move ((ind,syn,sem),  chk_ft feature stg substage)
  | Derivation.Merge ((ind, syn, sem),stg) -> Derivation.Merge ((ind,syn,sem), List.map (function cur -> chk_ft feature cur substage) stg) in
chk_ft fetr stag stag;; 


(******************************************************************************)
(*Merge************************************************************************)
(******************************************************************************)

let merge = fun lstage rstage -> 
try
  let stage_number = Vcs () in
  let left = (get_term lstage) in
  let right = (get_term rstage) in
  let lexpr = (get_expr lstage) in
  let rexpr = (get_expr rstage) in
  let whjn = ref (0,[]) in 
  let maybe_index = fun hed ->  match hed with
     | (_,hd::(sl,Minus)::_ ) -> (sl,Minus)
     | (_,hd::(sl,SMinus)::_ ) -> (sl,SMinus)
     | (_,hd::(sl,MinusJoin)::_ ) -> (sl,MinusJoin)
     | _ -> (None,Cat)  in 
  let ftr = (maybe_index (head right)) in
  let ftl = (maybe_index (head left)) in
  let varb = abstraction#borrow in 
  let eee = if (snd ftr) = Minus then 
  ( whjn := (10,snd (head right)); function_application lexpr rexpr )
  else if (snd ftr) = SMinus then 
  ( whjn := (11,[]); function_application lexpr varb ) 
  else if (snd  ftl) = MinusJoin then (whjn := (1,[]);  rexpr )
  else if (snd ftr) = MinusJoin then (whjn := (2,[]);  lexpr)
  else (whjn := (0,[]); function_application lexpr rexpr) in
  let childs = [ lstage ; if (fst !whjn) = 11 then change_index  rstage  varb else rstage] in
match (head left) , (head right) with
  | (_, (a, Left)::_) , (_, (b, Cat)::_) ->   if a = b then 
    let newtrm = if (fst !whjn) = 2 then  RNode (checkfeature left, checkfeature(checkfeature right)) 
    else if (fst !whjn) = 1 then      RNode (checkfeature(checkfeature left), checkfeature right) 
    else if (fst !whjn) = 10 then RNode (checkfeature left, checkfeature (Terminal (["t"],(snd !whjn))))
else if (fst !whjn) = 11 then RNode (checkfeature left, checkfeature (Terminal (["t"],(snd !whjn))))
else  RNode (checkfeature left, checkfeature right) in 
      Derivation_set.singleton
      (Derivation.Merge ((stage_number , newtrm , eee), childs ))
      else raise NoMerge 
  | (_, (a, Right)::_), (_, (b, Cat)::_)  -> if a = b then 
  let newtrm = if (fst !whjn) = 2 then  LNode (checkfeature left, checkfeature(checkfeature right)) 
    else if (fst !whjn) = 1 then      LNode (checkfeature(checkfeature left), checkfeature right) 
    else if (fst !whjn) = 10 then LNode (checkfeature left, checkfeature (Terminal (["t"],(snd !whjn))))
else if (fst !whjn) = 11 then LNode (checkfeature left, checkfeature (Terminal (["t"],(snd !whjn))))
    else LNode (checkfeature left, checkfeature right) in 
      Derivation_set.singleton
      (Derivation.Merge ((stage_number , newtrm , eee), childs ))
      else raise NoMerge 
  | (w1, (a, CLeft)::d1), (w2, (b, Cat)::d2) -> if a = b then
   let newtrm = if (fst !whjn) = 2 then LNode ( chead left (w1@w2, d1), chead right ([], (List.tl d2))) 
     else if (fst !whjn) = 1 then LNode  (chead left (w1@w2, (List.tl d1)),chead right ([], d2)) 
     else if (fst !whjn)= 10 then  LNode ( chead left (w1@w2, d1), checkfeature (Terminal (["t"],(snd !whjn))))
 else if (fst !whjn)= 11 then  LNode ( chead left (w1@w2, d1), checkfeature (Terminal (["t"],(snd !whjn))))
else  LNode ( chead left (w1@w2, d1),chead right ([], d2)) in
      Derivation_set.singleton
      (Derivation.Merge ((stage_number , newtrm , eee), childs ))
      else raise NoMerge 
 | (w1, (a, CRight)::d1), (w2, (b, Cat)::d2) -> if a = b then 
 let newtrm = if (fst !whjn) = 2 then  LNode (chead left (w2@w1, d1),  chead right ([], (List.tl d2)))
   else if (fst !whjn) = 1 then  LNode (chead left (w2@w1, (List.tl d1)), chead right ([], d2))
   else if (fst !whjn) = 10 then LNode (chead left (w2@w1, d1),checkfeature (Terminal (["t"],(snd !whjn))))
else if (fst !whjn) = 11 then LNode (chead left (w2@w1, d1),checkfeature (Terminal (["t"],(snd !whjn))))
else LNode (chead left (w2@w1, d1), chead right ([], d2)) in
      Derivation_set.singleton
      (Derivation.Merge ((stage_number , newtrm , eee), childs ))
      else raise NoMerge 
  |_->raise NoMerge 
with NoMerge  ->  Derivation_set.empty;;

(******************************************************************************)
(*Move*************************************************************************)
(******************************************************************************)

let njoin = fun curexp conjs -> match conjs with
  | [] -> Vcs ()
  | ls ->  (Lambda (E, function e -> (List.fold_left (fun prev cur -> Conj ((apply (get_expr cur) e),prev)) (apply curexp e) ls)));;

let vjoin = fun curexp conjs -> match conjs with
  | [] -> Vcs ()
  | ls ->  (Lambda (E, function x -> (Lambda (S, function s -> (List.fold_left (fun prev cur -> Conj ((apply (apply (get_expr cur) s) x),prev)) (apply (apply curexp s)x) ls)))));;

let vpjoin = fun curexp conjs -> match conjs with
  | [] -> Vcs ()
  | ls ->  (Lambda (S, function s -> (List.fold_left (fun prev cur -> Conj ((apply (get_expr cur) s),prev)) (apply curexp s) ls)));;

let join = fun stage ->
  let trm = (get_term stage) in
  let expr = (get_expr stage) in
  match (head trm) with
  |  ( _ , (NP, Join)::_) -> let newexpress = njoin expr (recall_stage (NP, MinusJoin) stage) in    
      (Derivation.Move ((get_stage stage,checkfeature trm, newexpress), check_all_features (NP, Join) stage ))
  |  ( _ , (VB, Join)::_)  ->  let newexpress = vjoin expr (recall_stage (VB, MinusJoin) stage) in     
      (Derivation.Move ((get_stage stage,checkfeature trm, newexpress), check_all_features (VB, Join) stage ))
  |  ( _ , (VP, Join)::_) -> let newexpress = vpjoin expr (recall_stage (VP, MinusJoin) stage) in    
      (Derivation.Move ((get_stage stage,checkfeature trm, newexpress), check_all_features  (VP, Join) stage ))
 | _ -> stage;; 

let close = fun stage ->
  let trm = (get_term stage) in
  let expr = (get_expr stage) in
  match (head trm), expr with
  |  ( _ ,(PhV,Cat )::_), SClose lf ->  let x = (V (genevent 1)) in abstraction#add x;
      (Derivation.Move  ((get_stage stage,checkfeature trm , (apply lf x)), stage ))
  |  ( _ ,(PhN,Cat)::_), EClose lf ->  let x = (V (gensingular 1)) in abstraction#add x;
      (Derivation.Move  ((get_stage stage,checkfeature trm , (apply lf x)), stage ))
 | _, _ ->  stage;; 


(*Interpreted overt and covert move operations with cooper storage and restricted quantification*)
let move = function stage ->
try
  let try_move = 
  let tmr = (get_term stage) in
  let feature = (get_feature tmr) in
  let selector = snd (feature) in
  let selectee = fst (feature) in
  if not (selector = SPos || selector = Pos || selector = Join || selectee = PhV || selectee = PhN)
  then stage else 
  if selector = Join then join stage else
  if (selectee = PhV || selectee = PhN) then close stage else
   let stage_number = (get_stage stage) in
   let moved_term = move_me tmr in
   let f = get_feature moved_term in
   let moved_stages = snd_ft_recall_stage f stage in
   let moved_stage = begin match moved_stages with | hd::[] -> hd | _-> raise FailedMove end in
   let q =get_expr moved_stage in
   let x = get_stage moved_stage in
  let eh = get_expr stage in 
   let composed = 
     try  apply q (apply eh x)
     with _ -> eh in
   let tamper = snd_ft_check_all_features f stage   in
 if selector = SPos 
 then let newtrm = checkfeature (replstree tmr (moved_term) (checkfeature moved_term)) in
 Derivation.Move ( (stage_number,newtrm,  composed), tamper)
 else let newtrm = RNode ((replstree (get_term moved_stage) (Terminal (head (get_term moved_stage))) (Terminal (fst (head (get_term moved_stage)),[])    )), 
     checkfeature (replstree tmr (moved_term) (checkfeature moved_term))) in
  Derivation.Move ((stage_number,newtrm , composed), tamper) in
 Derivation_set.singleton try_move 
with _ ->  Derivation_set.empty ;;




(******************************************************************************)
(*Derivation*******************************************************************)
(******************************************************************************)

(******************************************************************************)
(*Perform derivation***********************************************************)

(*Generate phrase-structure chart*)
let populate_chart = fun lxcn sentence ->  
let n = (List.length sentence) in 
let chart = ref (Array.make_matrix (n+1) (n+1) Derivation_set.empty)  in
reset_all_var ();
for j = 1 to n do
  !chart.(j-1).(j) <- lexical lxcn (List.nth sentence (j-1) ) ;
  for i = (j-2) downto 0 do
   for k = (i+1) to (j-1) do
 !chart.(i).(j) <- Derivation_set.union !chart.(i).(j)  (allpairs merge !chart.(i).(k)  !chart.(k).(j)); 
 !chart.(i).(j) <- (allind move !chart.(i).(j))
   done     
  done;
done; !chart;;

(*Retrieve logical form list from chart*)
let  make_logical_form chart (ii, jj) = List.map (function x -> 
    (get_expr x))  (Derivation_set.elements (chart.(ii).(jj)));;

(*Retrieve syntax tree list from chart*)
let  make_syntax_tree chart (ii, jj) = List.map (function x -> 
   get_term x)  (Derivation_set.elements (chart.(ii).(jj)));;

(*Retrieve derivation tree list from chart*)
let  make_derivation_tree chart (ii, jj) = List.map (function x -> 
   x)  (Derivation_set.elements (chart.(ii).(jj)));;

(******************************************************************************)
(*Pretty phrase-structure trees************************************************)

(*Builds ordinary tree with phrase-structure information*)
let make_lf_type_syn chart (ii, jj) =
  let initial = make_derivation_tree chart (ii,jj) in
  let rec build_tree = function tr -> match tr with
  | Derivation.Lexical ((int,trm ,expr) ) -> Leaf ((lexitmtostr (head trm))^
         "_{"^(typetostring (read_type expr))^"}")
  | Derivation.Move ((int,trm , exp) , subtree ) -> Node ( (lexitmtostr (head trm))^
         "_{"^(typetostring (read_type  exp))^"}" , [build_tree subtree] )
  | Derivation.Merge ((int,trm , exp) , [lsubtree ; rsubtree ]) -> Node 
    ( (lexitmtostr (head trm))^"_{"^(typetostring (read_type exp))^"}" , 
    [build_tree lsubtree; build_tree rsubtree] )
  | _ -> raise Not_mg_tree in
List.map build_tree initial;;

(*Builds Tikz-qtree with phrase-structure information*)
let make_lf_qtype_qsyn chart (ii, jj) =
  let initial = make_derivation_tree chart (ii,jj) in
  let rec build_tree = function tr -> match tr with
  | Derivation.Lexical ((int,trm ,expr) ) -> Node ((lexitmtotex (head trm)), 
        [Leaf (typetotex (read_type expr))])
  |  Derivation.Move ((int,trm , exp) , subtree ) -> Node ( (lexitmtotex (head trm))^
         "$_{"^(typetotex (read_type exp ))^"}$" , [build_tree subtree] )
  | Derivation.Merge ((int, trm , exp) , [lsubtree ; rsubtree ]) -> Node 
    ( (lexitmtotex (head trm))^"$_{"^(typetotex (read_type exp ))^"}$" , 
    [build_tree lsubtree; build_tree rsubtree] )
  | _ -> raise Not_mg_tree in
List.map build_tree initial;;

(*Builds ordinary tree with phrase-structure information*)
let make_lf_type chart (ii, jj) =
  let initial = make_derivation_tree chart (ii,jj) in
  let rec build_tree = function tr -> match tr with
  | Derivation.Lexical ((int,trm ,expr) ) ->  Leaf (typetotex (read_type expr))
  |  Derivation.Move ((int,trm , exp) , subtree ) -> Node ((typetostring (read_type exp )) , [build_tree subtree] )
  | Derivation.Merge ((int,trm , exp ) , [lsubtree ; rsubtree ]) -> Node 
    ((typetostring (read_type exp)),
    [build_tree lsubtree; build_tree rsubtree] )
  | _ -> raise Not_mg_tree in
List.map build_tree initial;;

(*Builds qtree with phrase-structure information*)
let make_lf_qtype chart (ii, jj) =
  let initial = make_derivation_tree chart (ii,jj) in
  let rec build_tree = function tr -> match tr with
  | Derivation.Lexical ((int,trm ,expr) ) ->  Leaf (typetotex (read_type expr))
  |  Derivation.Move ((int,trm , exp) , subtree ) -> Node ((typetotex (read_type exp )) , [build_tree subtree] )
  | Derivation.Merge ((int,trm , exp ) , [lsubtree ; rsubtree ]) -> Node 
    ((typetotex (read_type exp )),
    [build_tree lsubtree; build_tree rsubtree] )
  | _ -> raise Not_mg_tree in
List.map build_tree initial;;

(*******************************************************************************)
(*Isolate syntax from semantics*************************************************)
(*******************************************************************************)

let mgmerge = fun lstage rstage -> 
try
   let stage_number = Vcs () in
  let left = (get_term lstage) in
  let right = (get_term rstage) in
  let whjn = ref (0,[]) in 
  let maybe_index = fun hed ->  match hed with
     | (_,hd::(sl,Minus)::_ ) -> (sl,Minus)
     | (_,hd::(sl,SMinus)::_ ) -> (sl,SMinus)
     | (_,hd::(sl,MinusJoin)::_ ) -> (sl,MinusJoin)
     | _ -> (None,Cat)  in 
  let ftr = (maybe_index (head right)) in
  let ftl = (maybe_index (head left)) in
  let eee = if (snd ftr) = Minus then 
  ( whjn := (10,snd (head right)); (Vcs ()) )
  else if (snd ftr) = SMinus then 
  ( whjn := (11,[]); (Vcs ()) )
  else if (snd  ftl) = MinusJoin then (whjn := (1,[]);  (Vcs ()) )
  else if (snd ftr) = MinusJoin then (whjn := (2,[]);  (Vcs ()))
  else (whjn := (0,[]); (Vcs ())) in
  let childs = [ lstage ; rstage] in
match (head left) , (head right) with
  | (_, (a, Left)::_) , (_, (b, Cat)::_) ->   if a = b then 
    let newtrm = if (fst !whjn) = 2 then  RNode (checkfeature left, checkfeature(checkfeature right)) 
    else if (fst !whjn) = 1 then      RNode (checkfeature(checkfeature left), checkfeature right) 
    else if (fst !whjn) = 10 then RNode (checkfeature left, checkfeature (Terminal (["t"],(snd !whjn))))
else if (fst !whjn) = 11 then RNode (checkfeature left, checkfeature (Terminal (["t"],(snd !whjn))))
else  RNode (checkfeature left, checkfeature right) in 
      Derivation_set.singleton
      (Derivation.Merge ((stage_number , newtrm , eee), childs ))
      else raise NoMerge 
  | (_, (a, Right)::_), (_, (b, Cat)::_)  -> if a = b then 
  let newtrm = if (fst !whjn) = 2 then  LNode (checkfeature left, checkfeature(checkfeature right)) 
    else if (fst !whjn) = 1 then      LNode (checkfeature(checkfeature left), checkfeature right) 
    else if (fst !whjn) = 10 then LNode (checkfeature left, checkfeature (Terminal (["t"],(snd !whjn))))
else if (fst !whjn) = 11 then LNode (checkfeature left, checkfeature (Terminal (["t"],(snd !whjn))))
    else LNode (checkfeature left, checkfeature right) in 
      Derivation_set.singleton
      (Derivation.Merge ((stage_number , newtrm , eee), childs ))
      else raise NoMerge 
  | (w1, (a, CLeft)::d1), (w2, (b, Cat)::d2) -> if a = b then
   let newtrm = if (fst !whjn) = 2 then LNode ( chead left (w1@w2, d1), chead right ([], (List.tl d2))) 
     else if (fst !whjn) = 1 then LNode  (chead left (w1@w2, (List.tl d1)),chead right ([], d2)) 
     else if (fst !whjn)= 10 then  LNode ( chead left (w1@w2, d1), checkfeature (Terminal (["t"],(snd !whjn))))
 else if (fst !whjn)= 11 then  LNode ( chead left (w1@w2, d1), checkfeature (Terminal (["t"],(snd !whjn))))
else  LNode ( chead left (w1@w2, d1),chead right ([], d2)) in
      Derivation_set.singleton
      (Derivation.Merge ((stage_number , newtrm , eee), childs ))
      else raise NoMerge 
 | (w1, (a, CRight)::d1), (w2, (b, Cat)::d2) -> if a = b then 
 let newtrm = if (fst !whjn) = 2 then  LNode (chead left (w2@w1, d1),  chead right ([], (List.tl d2)))
   else if (fst !whjn) = 1 then  LNode (chead left (w2@w1, (List.tl d1)), chead right ([], d2))
   else if (fst !whjn) = 10 then LNode (chead left (w2@w1, d1),checkfeature(Terminal (["t"],(snd !whjn))))
 else if (fst !whjn) = 11 then LNode (chead left (w2@w1, d1),checkfeature(Terminal (["t"],(snd !whjn))))
else LNode (chead left (w2@w1, d1), chead right ([], d2)) in
      Derivation_set.singleton
      (Derivation.Merge ((stage_number , newtrm , eee), childs ))
      else raise NoMerge 
  |_->raise NoMerge 
with NoMerge  ->  Derivation_set.empty;;


let mgjoin = fun stage ->
  let trm = (get_term stage) in
  match (head trm) with
  |  ( _ , (NP, Join)::_) ->   
      (Derivation.Move ((get_stage stage,checkfeature trm, Vcs ()), check_all_features  (NP, Join) stage ))
  |  ( _ , (VB, Join)::_)  ->     
      (Derivation.Move ((get_stage stage,checkfeature trm, Vcs ()), check_all_features  (VB, Join) stage ))
  |  ( _ , (VP, Join)::_) ->
      (Derivation.Move ((get_stage stage,checkfeature trm, Vcs ()), check_all_features  (VP, Join) stage ))
 | _ -> stage;; 

let mgclose = fun stage ->
  let trm = (get_term stage) in
  match (head trm) with
  |  ( _ ,(PhV,Cat )::_) ->  
      (Derivation.Move  ((get_stage stage,checkfeature trm , (Vcs ())), stage ))
  |  ( _ ,(PhN,Cat)::_) -> 
      (Derivation.Move  ((get_stage stage,checkfeature trm , (Vcs ())), stage ))
 | _->  stage;; 


let mgmove = function stage ->
try
  let try_move = 
  let tmr = (get_term stage) in
  let feature = (get_feature tmr) in
  let selector = snd (feature) in
  let selectee = fst (feature) in
  if not (selector = SPos || selector = Pos || selector = Join || selectee = PhV || selectee = PhN)
  then stage else 
  if selector = Join then mgjoin stage else
  if (selectee = PhV || selectee = PhN) then mgclose stage else
   let stage_number = (get_stage stage) in
   let moved_term = move_me tmr in
   let f = get_feature moved_term in
   let moved_stages = snd_ft_recall_stage  f stage in
   let moved_stage = begin match moved_stages with | hd::[] -> hd | _-> raise FailedMove end in
   let composed =  Vcs ()  in
    let tamper = snd_ft_check_all_features f stage   in
 if selector = SPos 
then let newtrm = checkfeature (replstree tmr (moved_term) (checkfeature moved_term)) in
 Derivation.Move ( (stage_number,newtrm,  composed), tamper)
 else let newtrm = RNode ((replstree (get_term moved_stage) (Terminal (head (get_term moved_stage))) (Terminal (fst (head (get_term moved_stage)),[])    )), 
     checkfeature (replstree tmr (moved_term) (checkfeature moved_term))) in
  Derivation.Move ((stage_number,newtrm , composed), tamper) in
 Derivation_set.singleton try_move 
with _ ->  Derivation_set.empty ;;








(******************************************************************************)
(*Generate syntax-only phrase-structure tree***********************************)

let mggentree = fun lxcn sentence  ->  
  let explsent = lex sentence in
  let n = (List.length explsent) in 
let chart = ref (Array.make_matrix (n+1) (n+1) Derivation_set.empty)  in
reset_all_var ();
for j = 1 to n do
 !chart.(j-1).(j) <- mgleaves lxcn (List.nth explsent (j-1));
 for i = (j-2) downto 0 do
   for k = (i+1) to (j-1) do
 !chart.(i).(j) <- Derivation_set.union !chart.(i).(j)  (allpairs mgmerge  !chart.(i).(k)  !chart.(k).(j)) ; 
 !chart.(i).(j) <- (allind mgmove !chart.(i).(j))
   done     
  done;
done;
List.map (fun x -> get_term x) (Derivation_set.elements(!chart.(0).(n)));;

(*converts code for minimalist trees into standard tree format*)
  let rec mgtreetostandardtree = fun tree -> 
match tree with
  | Terminal x -> Leaf (lexitmtostr x) 
  | RNode (l,r) -> Node ("\\rnode",[(mgtreetostandardtree l);
    (mgtreetostandardtree r)])
  | LNode (l,r) -> Node ("\\lnode",[(mgtreetostandardtree l);
    (mgtreetostandardtree r)]);;

(*converts code for minimalist trees into standard tree format for dot*)
  let rec dottreetostandardtree = fun tree -> 
match tree with
  | Terminal x -> Leaf (lexitmtostr x) 
  | RNode (l,r) -> Node (">",[(dottreetostandardtree l);
    (dottreetostandardtree r)])
  | LNode (l,r) -> Node ("<",[(dottreetostandardtree l);
    (dottreetostandardtree r)]);;

(******************************************************************************)
(*Tree Writers*****************************************************************)
(******************************************************************************)

(******************************************************************************)
(* tree writer for the AT&T dot format from John Hale**************************)

(*Syntactic labels only*)
let dot_of_tree title t =
  let rec dot_of_node i = function
      Leaf name ->  (("n"^(string_of_int i)^" [label = \""^name^"\"];\n"),i)
    | Node (parent,kids) ->
	let (rootbyindexlist,maximum) = List.fold_left (fun (sofar,index) kid ->
	  let (result,newindex) = dot_of_node (index+1) kid in
	  ((result,(index+1))::sofar,newindex)
					)
	    ([],i)
	    kids in
	let thisnode = ("n"^(string_of_int i)^" [label = \""^parent^"\"];\n") in
	let downarrows = List.fold_left (fun already (subtree,index) ->
	  ("n"^(string_of_int i)^"-> n"^(string_of_int index)^";\n"^already)
			)
	    ""
	    rootbyindexlist in
	let subtreedot = List.fold_left (fun already (subtree,index) ->
	                                     subtree^already)
	    ""
	    rootbyindexlist in
	(thisnode^downarrows^subtreedot,maximum)
 in
  ("digraph \""^title^"\" {\n node [shape = plaintext]; \n edge [arrowhead = none]; \n"^(Stdlib.fst (dot_of_node 0 t))^"}");;

(*Write tree on external file*)
let writetree name t =
  let oc = open_out name in
  output_string oc (dot_of_tree name t);
  close_out oc;;

(******************************************************************************)
(*Tree writers for LaTex Tikz-Qtree package************************************)

let next_letters = fun ltrs int ->  String.make int (Char.chr ((Char.code ltrs.[0])+1));;

(*Syntactic categories*)
let q_of_tree = fun (tr: tree list) -> 
  let nodelabel = ref (next_letters "```" 2) in
  let nlabln = List.length (explode !nodelabel) in
  let rec drawtree = fun t -> if List.hd (explode !nodelabel) = 'z' then nodelabel := (next_letters "```" (nlabln+1))
else nodelabel := (next_letters !nodelabel nlabln); 
    match (List.hd t) with
| Node (nm,chldrn) -> "  [  "^(joinstring (List.map (function child -> 
  drawtree [child]) chldrn))^" ].\\node("^(!nodelabel)^"){"^(uptospace nm)^"};" 
| Leaf str -> " \\node("^(!nodelabel)^"){"^stripbrac(str)^"}; " in
drawtree tr;;

(*Write qtree on external file*)
let writeqtree name trlst =
  let oc = open_out name in
  output_string oc (preamble^"

\\begin{tikzpicture}[tess,scale=1] 
\\Tree "^(q_of_tree trlst)^"  
  %\\draw[ dotted,thick,->] (t)..controls +(north east:5) and +(east:5) .. (det);
\\end{tikzpicture}

"^enddoc);
  close_out oc;;

(*syntactic categories and type labels*)
let q_of_syn_tree = fun (tr: tree list) -> 
 let nodelabel = ref (next_letters "```" 2) in
  let nlabln = List.length (explode !nodelabel) in
  let rec drawtree = fun t ->  if List.hd (explode !nodelabel) = 'z' then nodelabel := (next_letters "```" (nlabln + 1))
else nodelabel := (next_letters !nodelabel nlabln); 
match (List.hd t) with
  | Node (nm,chldrn) -> "  [  "^(joinstring (List.map (function child -> drawtree [child]) chldrn))^" ].\\node("^(!nodelabel)^"){"^nm^"};" 
  | Leaf str -> " \\node("^(!nodelabel)^"){"^stripbrac(str)^"}; " in
drawtree tr;;

(*Write qtree on external file with syntactic categories*)

(*Write qtree on external file with syntactic categories*)
let writesynqtree sty name trlst =
  let oc = open_out name in
  output_string oc (preamble^"

\\begin{tikzpicture}["^sty^",scale=1] 
\\Tree "^(q_of_syn_tree trlst)^"  
  %\\draw[ dotted,thick,->] (t)..controls +(north east:5) and +(east:5) .. (det);
\\end{tikzpicture}

"^enddoc);
  close_out oc;;
(**************************************************************)
(*Inline Bracketed Tree Writers********************************)
(**************************************************************)

(*Bracketed tree format*)
let rec newbar = function lst -> 
match lst with 
  | Node ("N\\1",ch)::tl->Node ("N$'$",(newbar ch))::(newbar tl) 
  | Node ("V\\1",ch)::tl->Node ("V$'$",(newbar ch))::(newbar tl)
  | Node (lbl,ch)::tl->Node (lbl,(newbar ch))::(newbar tl) 
  | Leaf lbl::tl-> Leaf lbl::(newbar tl) 
  | _ -> [];;

(*readable inline tree*)
let rec il_of_tree = function t -> match List.hd (newbar t) with
  | Node ("S t",[(Node ("Index",[Leaf var]));chldrn]) -> 
      "_{"^(stripbrac var)^"} "^(joinstring (List.map 
      (function child -> il_of_tree [child]) [chldrn])) 
  | Node ("S",[(Node ("Index",[Leaf var]));chldrn]) ->
      "_{"^(stripbrac var)^"} "^(joinstring (List.map 
      (function child -> il_of_tree [child]) [chldrn])) 
  | Node (nm,chldrn) -> 
   "[_{"^(uptospace nm)^"} "^(collapsetostring (List.map 
    (function child -> il_of_tree [child]) chldrn))^"]"
  | Leaf str -> str;;

(* tree writer for LaTex bracket syntax notation*)
let rec brac_of_tree = function t -> match (List.hd t) with
  | Node ("S t",[(Node ("Index",[Leaf var]));chldrn]) ->
      "_{"^(stripbrac var)^"} \\ "^(collapsetostring (List.map 
      (function child -> brac_of_tree [child]) [chldrn]))
  | Node ("S",[(Node ("Index",[Leaf var]));chldrn]) -> 
      "_{"^(stripbrac var)^"} \\ "^(collapsetostring (List.map 
      (function child -> brac_of_tree [child]) [chldrn]))
  | Node (nm,chldrn) -> "[_{ \\text{"^(uptospace nm)^"}} "^(collapsetostring 
      (List.map (function child -> brac_of_tree [child]) chldrn))^"]"
  | Leaf str -> " \\ \\text{"^str^"} ";;

let writebractree name t =
  let oc = open_out name in
  output_string oc (preamble^"$"^(brac_of_tree (newbar t) )^"$"^enddoc);
  close_out oc;;

(*Inline Bracketed Linguex Writer******************************)
(**************************************************************)

(* tree writer for LaTex Linguex bracket syntax notation*)
let linguex_of_tree tlst = 
let n = List.length tlst in
let output = ref "" in
let rec transl = function tr -> match tr with
  | Node (str,childs) -> "[{"^str^"}  "^(collapsetostring (List.map transl childs))^"  ]  "
  | Leaf str -> "  {"^str^"}  "
in
for i = 0 to (n-1) do
output := (!output^"\\exi. "^(transl (List.nth tlst i))^" 

")
done; !output;;

(*Writes the LaTex file*)
let writelinguexbrac name t =
  let oc = open_out name in
  output_string oc (preamble^"

 "^(linguex_of_tree  t )^"

"^enddoc);
  close_out oc;;

(*******************************************************************************)
(*Logical Form Writers**********************************************************)
(*******************************************************************************)

(*******************************************************************************)
(*ASCII writer******************************************************************)

let rec readableLF  = function lf -> match lf with
  | V string -> string
  | PV string -> string
  | Name string -> string
  | Vcs () -> "!!!VACUOUS!!!"
  | Neg term -> "not"^(readableLF term)
  | Fu term -> "Fu("^(readableLF term)^")"
  | T (string,lambdalist) -> string^"("^(String.concat "," 
      (List.map readableLF lambdalist))^")" 
  | Ex (string,lambda) -> "E "^(readableLF string)^" ("^(readableLF lambda)^")"
  | Rex (string,lambda1,lambda2) -> "[Exists "^(readableLF string)^": "^
     (readableLF lambda1)^"]("^(readableLF lambda2)^")"
  | Un (string,lambda) -> "Forall "^(readableLF string)^" ("^(readableLF lambda)^")"
  | Run (string,lambda1,lambda2) -> "[Forall "^(readableLF string)^": "^
      (readableLF lambda1)^"]("^(readableLF lambda2)^")"
  | R (lambda1 , lambda2 ) -> "["^(readableLF lambda1)^"]("^
      (readableLF lambda2)^")"
  | D (The,string,lambda1,lambda2) -> "[The("^(readableLF string)^"): "^
      (readableLF lambda1)^"] ("^(readableLF lambda2)^")"
  | D (Some,string,lambda1,lambda2) -> "[Some("^(readableLF string)^"): "^
      (readableLF lambda1)^"] ("^(readableLF lambda2)^")"
  | D (Most,string,lambda1,lambda2) -> "[Most("^(readableLF string)^"): "^ 
      (readableLF lambda1)^"] ("^(readableLF lambda2)^")"
  | D (Each,string,lambda1,lambda2) -> "[Each("^(readableLF string)^"): "^
      (readableLF lambda1)^"] ("^(readableLF lambda2)^")"
  | D (All,string,lambda1,lambda2) -> "[All("^(readableLF string)^"): "^
      (readableLF lambda1)^"] ("^(readableLF lambda2)^")"
  | RECIP (lambda1,lambda2) -> "RECIP("^(readableLF lambda1)^", "^
      (readableLF lambda2)^")"
  | Plus (lambda1,lambda2) -> "["^(readableLF lambda1)^" (+) "^
      (readableLF lambda2)^"]"
  | Com (With,lambda1,lambda2,lambda3) -> "[With("^(readableLF lambda1)^"): "^
      (readableLF lambda2)^"] ("^(readableLF lambda3)^")"
  | Num (number,string,lambda1,lambda2) -> "["^(string_of_int number)^
      "("^(readableLF string)^"): "^(readableLF lambda1)^"] ("^(readableLF lambda2)^")"
  | Conj (l,r)-> "("^(readableLF l)^" & "^(readableLF r)^")"
  | Disj (l,r)-> "("^(readableLF l)^" or "^(readableLF r)^")"
  | Part (l,r)-> (readableLF l)^" =< "^(readableLF r)
  | Identity (l,r)-> (readableLF l)^" = "^(readableLF r)
  | NonIdentity (l,r)-> (readableLF l)^" \\= "^(readableLF r)
  | PlurPart (l,r)-> (readableLF l)^" plurpart "^(readableLF r)
  | AtPlurPart (l,r)-> (readableLF l)^" Atplurpart "^(readableLF r)
  | Impl (a,c)-> "("^(readableLF a)^" ->  "^(readableLF c)^")"
  | Bicond (a,c)-> "("^(readableLF a)^" <->  "^(readableLF c)^")"
  (*For interpreter*)
  | Lambda (vl , expr) -> "[LAMBDA of "^(typetostring vl)^"to ???]"
  | SClose  expr -> "SCLOSE["^(readableLF expr)^"]"
  | EClose  expr -> "ECLOSE["^(readableLF expr)^"]"
  |_->raise Uninterpretable;;

(*LaTeX writer*)
let rec tex_writer  = function lf -> match lf with
  | V string -> string
  | Name string -> string
  | Vcs () -> "!!!VACUOUS!!!"
  | PV vrble -> vrble
  | Neg term -> "\\neg"^(tex_writer term)
  | Fu term -> "$ Fu$("^(tex_writer term)^")"
  | T (string,lambdalist) -> "$"^string^"$"^"("^(String.concat "," 
     (List.map tex_writer lambdalist))^")" 
  | Ex (lambda1,lambda2) -> "\\Exists  {"^(tex_writer lambda1)^"} \\ ("^(tex_writer lambda2)^")"
  | R (lambda1 , lambda2 ) -> "["^(tex_writer lambda1)^"]("^
     (tex_writer lambda2)^")"
  | Rex (string,lambda1,lambda2) -> "[ \\Exists {"^(tex_writer string)^"}: "^
     (tex_writer lambda1)^"]("^(tex_writer lambda2)^")"
  | Un (string,lambda) -> "\\Forall  {"^(tex_writer string)^"} \\ ("^(tex_writer lambda)^")"
  | Run (string,lambda1,lambda2) -> "[ \\Forall {"^(tex_writer string)^"}: "^
     (tex_writer lambda1)^"]("^(tex_writer lambda2)^")"
  | D (The,string,lambda1,lambda2) -> "[\\dfn ("^(tex_writer string)^"): \\ "^
     (tex_writer lambda1)^"] \\ ("^(tex_writer lambda2)^")" 
  | D (Some,string,lambda1,lambda2) -> "[$Some $("^(tex_writer string)^"): \\ "^
     (tex_writer lambda1)^"] \\ ("^(tex_writer lambda2)^")"
  | D (All,string,lambda1,lambda2) -> "[$All $("^(tex_writer string)^"): \\ "^
     (tex_writer lambda1)^"] \\ ("^(tex_writer lambda2)^")"
  | D (Most,string,lambda1,lambda2) -> "[$Most $("^(tex_writer string)^"): \\ "^
     (tex_writer lambda1)^"] \\ ("^(tex_writer lambda2)^")"
  | D (Each,string,lambda1,lambda2) -> "[$Each $("^(tex_writer string)^"): \\ "^
     (tex_writer lambda1)^"] \\ ("^(tex_writer lambda2)^")"
  | Plus (lambda1,lambda2) -> "["^(tex_writer lambda1)^" \\oplus "^(tex_writer lambda2)^"]"
  | RECIP (lambda1,lambda2) -> "$RECIP$("^(tex_writer lambda1)^", "^
     (tex_writer lambda2)^")"
  | Com (With,lambda1,lambda2,lambda3) -> "[$With $("^(tex_writer lambda1)^
     "): \\ "^(tex_writer lambda2)^"] \\ ("^(tex_writer lambda3)^")" 
  | Num (number,string,lambda1,lambda2) -> "["^(string_of_int number)^"("^
     (tex_writer string)^"): \\ "^(tex_writer lambda1)^"] \\ ("^(tex_writer lambda2)^")"
  | Conj (l,r)-> "("^(tex_writer l)^"  \\AND  "^(tex_writer r)^")"
  | Disj (l,r)-> "("^(tex_writer l)^"  \\OR  "^(tex_writer r)^")"
  | Part (l,r)-> (tex_writer l)^" \\ \\le \\ "^(tex_writer r)
  | Identity (l,r)-> "("^(tex_writer l)^" \\ = \\ "^(tex_writer r)^")"
  | NonIdentity (l,r)-> (tex_writer l)^" \\ \\ne \\ "^(tex_writer r)
  | PlurPart (l,r)-> (tex_writer l)^" \\ \\pp \\ "^(tex_writer r)
  | AtPlurPart (l,r)-> (tex_writer l)^" \\ \\app \\ "^(tex_writer r)
  | Impl (a,c)-> "("^(tex_writer a)^"  \\IMPLIES   "^(tex_writer c)^")"
  | Bicond (a,c)-> "("^(tex_writer a)^" \\ \\leftrightarrow \\  "^
    (tex_writer c)^")"
 (*For interpreter*)
  | Lambda (vl , expr) -> "[\\lambda of "^(typetotex vl)^"\\! to ??]"
  | SClose  expr -> "\\type{SCLOSE}["^(tex_writer expr)^"]"
  | EClose  expr -> "\\type{ECLOSE}["^(tex_writer expr)^"]"
  |_->raise Uninterpretable;;

let lfofstringfromgrammar = fun lambda  ->
print_string (readableLF (List.hd (lambda)));;

let lftotex = fun lambda filename ->
let oc = open_out filename in
begin
  output_string  oc (preamble^"$"^(tex_writer (List.hd lambda))^"$"^enddoc);  
  close_out oc 
end;;

(*******************************************************************************)
(*Make output from input strings************************************************)

(*Returns standard tree format for qtree*)
let mg_gen_st mylexicon = function  sent ->
List.map mgtreetostandardtree  (mggentree mylexicon sent);;

(*Returns standard tree format for dot*)
let dot_gen_st mylexicon = function  sent ->
List.map dottreetostandardtree  (mggentree mylexicon sent);;


(*Provides range of interpretations of input strings*)
let make_output = fun lxcn sentence folder superfolder filename ->
let mysyntree = mg_gen_st lxcn sentence in
let mydottree = dot_gen_st lxcn sentence in
let senlength = List.length (lex sentence) in
let ch = populate_chart lxcn (lex sentence) in
let mylogform = make_logical_form ch (0,senlength) in 
let mytypetree = make_lf_type ch (0,senlength) in
let mytypeqtree = make_lf_qtype ch (0,senlength) in
let mysyntypetree = make_lf_type_syn ch (0,senlength) in 
let mysyntypeqtree = make_lf_qtype_qsyn ch (0,senlength) in 
let foldernumber = string_of_int (folder-1) in
let dir=outputfilex^superfolder^"/"  in 
print_endline  "****************************************************************************";
print_endline ("("^foldernumber^")"); 
print_endline ("                `"^sentence^"'");
print_endline "----------------------------------------------------------------------------";
print_string "            LF: "; 
(try  (writetree (dir^"trees/"^foldernumber^"/"^filename^".dot") (List.hd(mydottree)));
(writelinguexbrac (dir^"bractrees/"^foldernumber^"/"^filename^".tex") (mysyntree));
(writeqtree (dir^"qtrees/"^foldernumber^"/"^filename^".tex") mysyntree); print_endline (il_of_tree mysyntree) 
with _-> print_endline ("No tree produced."));
print_endline "----------------------------------------------------------------------------";
print_string  "         TYPES: "; 
(try  
(writelinguexbrac (dir^"bractypetrees/"^foldernumber^"/"^filename^".tex") (mytypeqtree));
(writeqtree  (dir^"qtypetrees/"^foldernumber^"/"^filename^".tex") mytypeqtree ); 
(writetree (dir^"typetrees/"^foldernumber^"/"^filename^".dot") (List.hd mytypetree)); 
(writetree (dir^"syntypetrees/"^foldernumber^"/"^filename^".dot") (List.hd mysyntypetree));
(writesynqtree "syntype" (dir^"syntypeqtrees/"^foldernumber^"/"^filename^".tex") mysyntypeqtree); 
 print_endline (il_of_tree mytypetree) 
with _-> print_endline ("No typed bracketed tree produced."));
print_endline "----------------------------------------------------------------------------";
print_string "  LOGICAL FORM: ";
(try  (lftotex mylogform  (dir^"logical_forms/"^foldernumber^"/"^filename^".tex"));
(lfofstringfromgrammar mylogform) 
with _-> print_string "No formula derived.");
print_endline "";;

let testall = fun lxcn sentences superfolder-> 
print_endline "************************************************************************";
let nth= ref 0 in
List.iter  (function str -> nth := (!nth)+1;
make_output  lxcn str !nth superfolder (underscorejustletters str))  sentences;
print_endline "****************************************************************************";;

let diagnose = fun lxcn  sentence folder ->
let semchart = populate_chart lxcn (lex sentence) in
let senlength = List.length (lex sentence) in
let mysyntree = make_lf_type_syn semchart (0, senlength) in
let mylogform = make_logical_form   semchart (0,senlength) in
let foldernumber = string_of_int folder in
let dir=outputfilex^"scratch"^"/"  in 
let filename = (underscorejustletters sentence) in
print_string "            LF: "; 
try  (writetree (dir^"trees/"^foldernumber^"/"^filename^".dot") 
  (List.hd(mysyntree)));
  (writebractree (dir^"bractrees/"^foldernumber^"/"^filename^".tex") (mysyntree));
  (writeqtree (dir^"qtrees/"^foldernumber^"/"^filename^".tex") mysyntree); 
  print_endline (il_of_tree mysyntree) 
with _-> print_endline ("No tree produced.");
print_endline 
"----------------------------------------------------------------------------";
print_string "  LOGICAL FORM: ";
(try  (lftotex mylogform  (dir^"logical_forms/"^foldernumber^"/"^filename^".tex"));
(lfofstringfromgrammar mylogform) 
with _-> print_string "No formula derived.");
print_endline "";;

(*Raw logical form*)
let simp_logform = fun lxcn  sentence  ->
let semchart = populate_chart lxcn (lex sentence) in
let senlength = List.length (lex sentence) in
print_string "  LOGICAL FORM: ";
 make_logical_form   semchart (0,senlength);;

(*Raw lf*)
let simp_lf = fun lxcn  sentence  ->
print_string "  LF: ";
mg_gen_st lxcn sentence;;

(*Test the syntax in isolation with output in folder "scratch"*)
let diagsynt = fun lxcn  sentence folder ->
let mysyntree = mg_gen_st lxcn sentence in
let foldernumber = string_of_int folder in
let dir=outputfilex^"scratch"^"/"  in 
let filename = (underscorejustletters sentence) in
print_string "            LF: "; 
try  (writetree (dir^"trees/"^foldernumber^"/"^filename^".dot") 
  (List.hd(mysyntree)));
  (writebractree (dir^"bractrees/"^foldernumber^"/"^filename^".tex") (mysyntree));
  (writeqtree (dir^"qtrees/"^foldernumber^"/"^filename^".tex") mysyntree); 
  print_endline (il_of_tree mysyntree) 
with _-> print_endline ("No tree produced.");
print_endline 
"----------------------------------------------------------------------------";;

(******************************************************************************)
(*Test constraints on the language by testing lexicon**************************)
(*Note: better to test lexicon-deriving functions*)

(*Head-movement constraint*)
let hdmvmtcnstrnt = function (lang:Lxcn.t list) ->
  let ishdmove = function x -> match x with 
     (_,CRight) -> true 
    |  (_,CLeft) -> true 
    |_-> false in
  let  buriedhdmove = function ftrs -> match ftrs with
hd::tl -> List.exists ishdmove tl
    |[]-> false in
  List.filter (function x -> buriedhdmove (snd (x.Lxcn.syntactic_cat))) lang ;;

(*Spec-Head-Complement Order test: Returns list of phrases violating this constraint*)
let spchdcmplmntord = function (lang:Lxcn.t list) ->
 let ismergeorhdmove = function x -> match x with 
     (_,Right) -> true
   |(_,CRight) -> true 
   |  (_,CLeft) -> true 
   |_-> false in
  let  buriedmergeorhdmove = function ftrs -> match ftrs with
hd::tl -> List.exists ismergeorhdmove tl
    |[]-> false in
  List.filter (function x -> buriedmergeorhdmove (snd (x.Lxcn.syntactic_cat))) lang ;;

(*Head-complement order or complement-head order test: returns a pair of lexicon lists containinf any phrases with Left or Right initial features respectively (if any). Constraint is violated if both lists are nonempty. *)
let hdcmplmntordr = function (lang:Lxcn.t list) ->
 let islrmerge = function x -> match x with 
     (_,(_,Right)::_) -> ([],[x])
   | (_,(_,Left)::_)-> ([x],[])
   |_-> ([],[]) in
  match List.split (List.fold_left (fun prev cur -> (islrmerge (cur.Lxcn.syntactic_cat))::prev) [] lang) with
(l,r)->(List.flatten l,List.flatten r);;
