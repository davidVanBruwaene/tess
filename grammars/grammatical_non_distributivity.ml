open Tesslib.Utilities
open Tesslib.Tess


(******************************************************************************)
(*Load TESS********************************************************************)


(******************************************************************************)
(*                                                                            *)
(*                       SEMTOOL v.0.1 March, 2011                            *)
(*                        Powered by: TESS v.0.5                              *)
(*                                                                            *)
(*                David Van Bruwaene (dav33@cornell.edu)                      *)
(*                                                                            *)
(*        Copyright 2011 David Van Bruwaene. All rights reserved.             *)
(*              In development. Please do not distribute.                     *)
(*                                                                            *)
(******************************************************************************)

(*Minimalist Grammar***********************************************************)

(*Note: Each lexical item can have only one category feature and it must be at the end of the feature sequence/list*)
(*Note: I can rewrite all my current syntax rules by using merge Right and merge Left because I currently have a CFG*)

(******************************************************************************)
(*Invisible lexical objects****************************************************)
(******************************************************************************)

(*Existential closure**********************************************************)

let xclose = makelexcat 
[(VP,Right);(PhV,Cat);(ST,Cat)] 
(function z -> Vcs ())  
  [("\\emp","",["(x)";"x";"(eclosure)"])];;


(*Calls************************************************************************)

let davidsonian = List.flatten [xclose];;

(******************************************************************************)
(*DP/NP************************************************************************)
(******************************************************************************)

(*move to s level to check features of subject*) 
let voicedp = makelexcat 
[(VP,Right);(ST,Cat)] 
(function x -> Vcs ())  
[("","",["(ip)"])];;

(*Arguments***********************************)

let subj = makelexcat 
[(Det,Right);(DP,Cat);(Q,Minus);] 
(function x -> Vcs ())  
[("\\emp","",["(subj)";]);];;

let obj = makelexcat 
[(Det,Right);(DP,Cat);(Q,Minus)] 
(function x -> Vcs ())  
[("\\emp","",["(obj)";]);];;

let io = makelexcat 
[(Det,Right);(DP,Cat);(Q,Minus);] 
(function x -> Vcs ())  
[("\\emp","",["(io)";]);];;


(******************************************************************************)
(*Determiners******************************************************************)
(*Available GQs All | Some | The | Each | Most | With | RECIP*)

(*Articles*********************************************************************)

(*Definite*)
let the = makelexcat 
[(N,Right);(DP,Cat);(K,Minus);(Q,SMinus)] 
(function z -> Lambda ((CF (E,TF) , function p -> let x = (V (gensingular 1)) in (abstraction#add x); Lambda ((CF (E, TF) , function  q -> D (The, x, (apply p  x), (apply q x)))))))  
[("the" , "" , ["the";]);];;

(*
(*Plural Definite*)
let thepl = makelexcat 
[(N,Right);(DP,Cat);(K,Minus);(Q,Minus)] 
(function z -> let y = (LV (genabstracvar 1)) in let p = (LV (genabstracvar 1)) in let q = (LV (genabstracvar 1)) in  let x = gensingular 1 in 
  Lambda (E , y ,  Lambda (CF (E,TF) , p , Lambda (CF (E, CF (S, TF)),  q , (D (The, x,Un (y, Bicond ( AtPlurPart ((V y),(V  x)), (Apply (p, (V y))))),(Apply (q, (V x))) ))))))
  [("the^{pl}","",["the-pl";"the_pl";"the_{pl}";"the^{pl}"]);];;*)

(*Indefinite*)
let a = makelexcat 
[(N,Right);(DP,Cat);(K,Minus);(Q,SMinus)] 
(function z -> Lambda ((CF (E,TF) ,function p -> let x = (V (gensingular 1)) in (abstraction#add x); Lambda ((CF (E, TF) , function  q -> D (Some, x,apply p x, 
  apply q  x)))))) 
[("a","",["a";]);];;


(*Quantifiers******************************************************************)

(*Universal*)
let all = makelexcat 
[(N,Right);(DP,Cat);(K,Minus);(Q,SMinus)] 
(function z ->   (Lambda (CF (E,TF), function  p -> let x = (V (gensingular 1)) in (abstraction#add x); (Lambda (CF (E,TF) , function q -> D (All,x,apply p  x, 
  apply q x)))))) 
[("all","",["every";"all";]);("each","",["(each)";"each";])];;

(*Existential*)
let some = makelexcat 
[(N,Right);(DP,Cat);(K,Minus);(Q,SMinus)] 
(function z ->  (Lambda (CF (E,TF) , function p -> let x = (V (gensingular 1)) in (abstraction#add x); (Lambda (CF (E, TF) , function  q -> 
D (Some,x, apply p x, apply q x)))))) 
[("some","",["some";"(some)"]);];;

(*Numerals*********************************************************************)


(******************************************************************************)
(*Nouns************************************************************************)

let n = makelexcat 
[(N,Cat)] 
(function z -> (Lambda (E , function  x -> T (z,[x]))))  
[("cat","cat",["cat";"cats";"Cat"]);("column","column",["column";"columns";"Column"]);("pillar","pillar",["pillar";"pillars";"Pillars"]);("critic","critic",["critic";"critics";"Critic"]);("boy","boy",["boy";"boys";"Boy"]);("duck","duck",["duck";"ducks";"Duck"]);("editor","editor",["editor";"editors";"Editor"]);("stripe","stripe",["stripe";"stripes";"Stripe"]);("frog","frog",["frog";"frogs";"Frog"]);("lake","lake",["lake";"lakes";"Lake"]);("linguist","linguist",["linguist";"linguists";"Linguist"]);("maestro","maestro",["maestro";"maestros";"Maestro"]);("philosopher","philosopher",["philosopher";"philosophers";"Philosopher"]);("publisher","publisher",["publisher";"publishers";"Publisher"]);("girl","girl",["girl";"girls";"Girl"]);("tonne","tonne",["tonne";"ton";"Tonne";"Ton"]);("apple","apple",["apples"]);("basket","basket",["basket";"baskets";]);("solipsist","solipsist",["solipsist";"solipsists";]);("food","food",["food";])   ];;

(*Count nouns*)

(******************************************************************************)
(*Proper names*****************************************************************)

let pnmg = makelexcat 
[(DP,Cat);(K,Minus)] 
(function x -> Vcs ())  
[("Tom","",["tom"]);];;

let dpmg = makelexcat 
[(DP,Cat);(K,Minus);(Q,Minus)]  
(function x -> Vcs ())  
[("John","John",["john"]);("Daffy","Daffy",["Daffy";"daffy"]);
("Daisy","Daisy",["Daisy";"daisy"]);
("Guido","Guido",["Guido";"guido"]);
("Plankton","Plankton",["Plankton";"plankton"])];;

(******************************************************************************)
(*Expletives*******************************************************************)

let explmg = makelexcat 
[(EXPL,Cat);(K,Minus);] 
(function z -> Lambda (E, function x -> x))
[("it","",["it";]);];;
(*there in "there is"*)

(*Optional expletive selector for vP.*)
let expl_helper = makelexcat 
[(VP,CRight);(EXPL,Right);(VP,Cat);] 
(function x -> Vcs ())  
[("\\emp","",["(expl)";]);];;

(*Possessive adjectives********************************************************)

let dmg1 = makelexcat 
[(Det,Right);(DP,Cat);(K,Minus);(Q,Minus)] 
(function x -> Vcs ())  
[("\\emp","",["(dmg1)"]);];;

(******************************************************************************)
(*Adjectives*******************************************************************)

let adj =  makelexcat
[(N,Right);(NP,MinusJoin);(NP,Join);(N,Cat)] 
(function z ->   Lambda (E , function x -> T (z,[x])))  
[("grey","Grey",["grey";"gray"]);("busy","Busy",["busy"]);("friendly","Friendly",["friendly"]);];;

(*
(*Relative pronouns*)
let (wh: grammar) =  
[
("WH", ["which"], (Vcs ()
, Vcs ()));
("WH", ["who"], (Vcs ()
, Vcs ()))
];;

(*Complementizers*)
let (c: grammar) =  
[
("C", ["(that)"], (Vcs ()
, PA ()))
];;*)



(******************************************************************************)
(*Number***********************************************************************)

let singular = makelexcat 
[(N,CRight);(Nmbr,Cat);(Sg,Minus)] 
(function z -> (Vcs ()))  
[("\\emp","",["(sg)";"-sg"]);];;

let plural = makelexcat 
[(N,CRight);(Nmbr,Cat);(Pl,Minus)] 
(function z -> (Vcs ()))  
[("-s","",["(pl)";"-pl";"-s"]);];;


(*Calls************************************************************************)

let dp_np = List.flatten [subj;obj;io;voicedp;the;a;all;some;n;pnmg;dpmg;explmg;expl_helper;adj;dmg1;plural;singular];;

(******************************************************************************)
(*VP***************************************************************************)
(******************************************************************************)

(*External Arguments-little v**************************************************)

let vactive = makelexcat 
[(VB,Right);(VB,MinusJoin);(VB,Join);(DP,Right);(LvP,Cat)] 
(function z -> Lambda (E, function x -> Lambda (S, function s -> T (z,[s;x])))) 
[("\\emp","Agent",["(voice)";"(v-a)";"vactive";"(vactive)";"(v-active)";"v";"(v)"]);("\\emp","Experiencer",["(v-e)"]);("\\emp","Experiencer",["(v-p)"]);("\\emp","Experiencer",["(v-t)"])];;

(*GNV Grammatically Non-distributive verbs*************************************)

let gnv1 = makelexcat 
[(LApplP,Right);(VB,Cat)] 
(function z -> Lambda (S, function s -> (T (z,[s]))))
[("gather","Gather",["gather"]);("overlap","overlap",["overlap"])];;

let gnv2 = makelexcat 
[(CGRIO,Right);(VB,MinusJoin);(CGRO,Right);(VB,MinusJoin);(LApplP,Cat)] 
(function z ->  Lambda (S, (function r -> Lambda (S, (function s -> T ("Salient",[s;r]))))))
[("\\emp","",["(coll.)"])];;

(******************************************************************************)
(*Intransitive verbs---little v---Davidsonian*)

let iv1 = makelexcat 
[(VB,Cat)] 
(function z ->  Lambda (S, function s -> T (z,[s])))
[("run","run",["run";"ran"]);("relax","relax",["relax";"relaxed";"relaxes"]);("die","die",["die";]);("pretend","pretend",["pretend";"pretends";"pretended"]);("sleep","sleep",["sleep";"sleeps";"slept";]);("swim","swim",["swim";"swam";"swims"]);("rain","rain",["rain";]);];;

(******************************************************************************)
(*Transitive verbs---Big V*)

let cbvp = makelexcat 
[(C,Right);(K,Pos);(DP,Left);(VP,Cat)]  
(function z->  Lambda (E, function x -> Lambda (S,function s -> T (z,[s;x]))))
[("expect","expect",["expect"]);];;

let transvp = makelexcat 
[(DP,Right);(VP,Cat)] 
(function z ->  Lambda (E, function x -> Lambda (S , function  s -> T (z,[s;x]))))
[("kill","kill",["kill";]);("admire","admire",["admire";"admires";"admired"]);("catch","catch",["catch";"caught";"catches"]);("offend","offend",["offend";"offends";"offended"]);("loath","loath",["loath";"loaths";"loathed"]);("weigh","weigh",["weigh";"weighs";"weighed"]);];;

(*Obligatory passive verbs*)
let oblpass = makelexcat 
[(C,Right);(PASS,Cat);] 
(function x -> Vcs ())  
[("rumored","rumored",["rumored";"rumoured";]);];;

(******************************************************************************)
(*Auxilliary verbs*************************************************************)

(*Catenative*)
let ivc = makelexcat 
[(C,Right);(VB,Cat)] 
(function z -> Vcs ())  
[("seem","seem",["seem"]);];;

(*Future*)
let fut = makelexcat 
[(X,Right);(Q,SPos);(ST,Cat)] 
(function x -> Vcs ())  
[("will","",["will"]);];;

(*Past*)
let pas = makelexcat 
[(X,Right);(Q,SPos);(ST,Cat)] 
(function x -> Vcs ())  
[("was","",["was"]);];;

(*Perfective*)
let perf = makelexcat 
[(PERF,Right);(X,Cat)] 
(function x -> Vcs ())  
[("have","",["have";]);];;

(*Progressive*)
let prog = makelexcat 
[(PROG,Right);(Y,Cat);] 
(function x -> Vcs ())  
[("be","",["be";]);];;

(*Calls************************************************************************)

let verb_phrase = List.flatten [ vactive; iv1; ivc; cbvp; transvp; oblpass; fut; pas; prog; perf; gnv1;gnv2];;

(******************************************************************************)
(*Adpositions******************************************************************)

(*Prepositions*****************************************************************)

(*At vP level******************************************************************)

(*let pvp = makelexcat 
[] 
(function z -> Lambda (E,(function x -> Lambda (S,(function s -> T (z,[s;x])))))) 
[("With","With",["with";"With";]);("By","By",["by";"By";])];;*)

(*At NP level******************************************************************) 
(*sample- "the apple (pnp1) (pnp2) in every basket" *)

let pnp = makelexcat 
[(Det,Right);(K,Pos);(P,Cat)] 
(function z ->   Lambda (E, function x -> Lambda (E, function y -> T (z,[y;x])))) 
[("In","In",["in";])];;

(*helper1*)
let pnph1 = makelexcat 
[(P,CRight);(Lp,Cat)] 
(function z ->Vcs ()) 
[("\\emp","",["(pnph1)";])];;

(*helper2*)
let pnph2 = makelexcat 
[(P,CRight);(Q,SPos);(P,Cat)] 
(function z ->Vcs ()) 
[("\\emp","",["(pnph2)";])];;

(*At DP level******************************************************************)

(*Helper 1---combine PPs and DPs*)
let pdph1 = makelexcat 
[(N,CRight);(P,Right);(N,Cat)] 
(function z ->    Lambda (CF (E,TF), (function p -> Lambda (E, function x -> Lambda (CF (E,TF), function q  -> Lambda (E, function  y -> Conj (apply p  x , apply q y)))))))
[("\\emp","",["(pdph1)";])];;

(*Helper 2--- check minus q at the D-level to take scope over containing DP*)
let pdph2 = makelexcat 
[(Det,Right);(Q,SPos);(Det,Cat)] 
(function z -> Vcs ())
[("\\emp","",["(pdph2)";])];;

(******************************************************************************)
(*Adposition calls*************************************************************)

let adposition = List.flatten [ pnp; pnph1; pnph2; pdph1; pdph2; ];;

(******************************************************************************)
(*Complementizers**************************************************************)

(******************************************************************************)
(*Finite complements***********************************************************)

(*Sentential complements*)
let csent = makelexcat 
[(VP,Right);(C,Cat);] 
(function x -> Vcs ())  
[("that","",["that";]);];;

(*VP-internal complements*)
let cvp = makelexcat 
[(X,Right);(C,Cat);] 
(function x -> Vcs ())  
[("to","To",["to[c]";]);];;

(************EXTRAS************)
(*let makewh = makelexcat "C" (CF (CF (E,TF),CF (E,TF))) (function z -> Lambda (function p -> Lambda (function x -> (
apply p (x))))) (function y ->Vcs () )
;;

let wh = makewh [("",["(wh)";"who";"(w)";"wh";]);]
;;*)

(******************************************************************************)
(*Non-finite complements (for raising to object)*******************************)

let ic1 = makelexcat 
[(I,Right);(VP,Cat);] 
(function x -> Vcs ()) 
[("cause","Cause",["cause";]);];;

let ic2 = makelexcat 
[(X,Right);(I,Cat);] 
(function x -> Vcs ())  
[("to","To",["to[i]";]);];;

let ic3 = makelexcat 
[(I,CRight);(C,Cat);] 
(function x -> Vcs ())  
[("(/)","",["[isa]";"(isa)";]);];;

(******************************************************************************)
(*Complementizer calls*********************************************************)

let complement = List.flatten [csent; cvp; ic1; ic2; ic3; ];;

(******************************************************************************)
(*Affixes**********************************************************************)
(******************************************************************************)

(******************************************************************************)
(*Case*************************************************************************)

(*attract grammatical subject---AgrS*)
let agrs = makelexcat 
[(LvP,Right);(K,Pos);(VP,Cat)] 
(function x -> Vcs ())  
[("\\emp","",["(agrs)";]);];;

(*attract grammatical object---AgrO*)
let ago = makelexcat 
[(VB,CRight);(VP,Cat)] 
(function x -> Vcs ())  
[("\\emp","",["(agro)";]);];;

(*attract grammatical indirect object---AgrIO*)
let agio = makelexcat 
[(VB,CRight);(K,Pos);(AGRIO,Cat)] 
(function x -> Vcs ())  
[("\\emp","",["(agrio)";]);];;

(*(*attract low applicative object---AapO*)
let cgo = makelexcat 
[(SubVB,CRight);(Q,SPos);(LAppl,Cat)] 
(function x -> Vcs ())  
  [("\\emp","",["(lapplo)";]);];;*)

(*attract low applicative indirect object---AapIO*)
let cgio = makelexcat 
[(SubLv,Right);(K,Pos);(LApplP,Cat)] 
(function x -> Vcs ())  
[("\\emp","",["(lapplio)";]);];;


(******************************************************************************)
(*Voice************************************************************************)

(*Passive voice*)
let pass1 = makelexcat 
[(VP,CRight);(PASS,Cat)] 
(function x -> Vcs ())  
[("-en","",["(pass)";"-en[pass]";"[en-pass]";]);];;

let pass2 = makelexcat 
[(PASS,Right);(LvP,Cat);] 
(function x -> Vcs ())  
[("be","",["be";"[be-pass]";"be[pass]";"be[-pass]"]);];;

(******************************************************************************)
(*Tense************************************************************************)

(*present tense*)
let pres= makelexcat 
[(X,CRight);(K,Pos);(ST,Cat)] 
(function x -> Vcs ())  
[("-s","",["-s";"s";"(-s)";"-es";"es";"(-es)";"[pres]";"[-pres]";]);];;

(*Past tense*)
let past = makelexcat 
[(X,CRight);(K,Pos);(ST,Cat)] 
(function x -> Vcs ())  
[("-ed","",["-ed";"ed";"(-ed)";"(ed)";"[past]";"[-past]";]);];;

(*Past tense2*)
let past2 = makelexcat 
[(PERF,CRight);(K,Pos);(Q,SPos);(ST,Cat)] 
(function x -> Vcs ())  
[("-ed","",["eedd";]);];;

(******************************************************************************)
(*Aspect***********************************************************************)

(*Perfective*)
let suf_perf = makelexcat 
[(Y,CRight);(PERF,Cat)] 
(function x -> Vcs ())  
[("-ed","",["(perf)";])];;

(*Perfective2*)
let sperf2 = makelexcat 
[(PROG,CRight);(PERF,Cat)] 
(function x -> Vcs ())  
[("-en","",["(perfct)";])];;

(*Progressive*)
let suf_prog = makelexcat 
[(LvP,CRight);(PROG,Cat)] 
(function x -> Vcs ())  
[("-ing","",["-ing";"ing";"(prog)";"(-ing)";"(ing)"])];;

(*Suffix Helpers****************************************************************)
(*y isa x*)

let isa = makelexcat 
[(Y,CRight);(X,Cat);] 
(function x -> Vcs ())  
[("\\emp","",["(y->x)";]);];;

let suf_prog_hlp = makelexcat 
[(LvP,CRight);(Y,Cat);] 
(function x -> Vcs ())  
[("\\emp","",["(v->y)";]);];;

(******************************************************************************)
(*Affix calls******************************************************************)
let affix = List.flatten [agrs;ago; agio; cgio; pass1; pass2; pres; past; past2; suf_perf; sperf2; suf_prog; suf_prog_hlp; isa; ];;

(******************************************************************************)
(*Particles********************************************************************)
(*And*) (*Or*) (*If*) (*Then*) (*Not*) (*Infinitive to*)

(*Catenative*)
let infin = makelexcat 
[(X,Right);(C,Cat)] 
(function z -> Vcs ())  
[("to","to",["to"]);];;

(*Calls************************************************************************)

let particles = List.flatten [infin;];;

(******************************************************************************)
(*Lexicon calls****************************************************************)

let core_lexicon = List.flatten [davidsonian; dp_np; verb_phrase; adposition; complement; affix;particles; ];;

let appart = makelexcat 
[(Det,Cat)] 
(function z -> Lambda (E , function x -> Lambda (E , function xx -> (Ex (x, (AtPlurPart (x,xx))))))) 
[("(a<)","\\app",["(app)"])];;

let ndiv = makelexcat 
[(LApplP,Right);(VP,Join);(E2,Pos);(DP,CRight);(VP,Cat)] 
(function z ->   Lambda (CF (E,TF), (function p -> Lambda (E, function xx -> Lambda (S, function s -> Conj (T (z,[s]), apply p xx)) ))))
[("congregate","Congregate",["congregate"])];;

let lio = makelexcat 
[(DP,Right);(SubVB,Cat)] 
(function z ->  Lambda (E, function x -> Lambda (S, function s -> T (z,[s;x]))))
[("with","WITH",["(with)"]);("at","AT",["(at)"])];;

let subagrio = makelexcat 
[(SubVB,Right);(K,SPos);(Q,SPos);(SubVP,Cat)] 
(function z -> Vcs())
[("\\emp","",["(subagrio)"])];;

let ldo = makelexcat 
[(SubVP,Right);(VB,MinusJoin);(VB,Join);(DP,Right);(SubLv,Cat)] 
(function z ->  Lambda (E, function x -> Lambda (S, function s -> T (z,[s;x])))) 
[("\\emp","OF",["(SVoice)";"(SubVoice)"])];;

let lappli = makelexcat 
[(DP,CLeft);(Q,SPos);(DP,Right);(K,Pos);(Q,SPos);(LApplP,Cat)] 
(function z -> let xx = (PV (genplural 1)) in (abstraction#add xx);
Lambda (E, function x -> Lambda (E, function y -> Lambda (CF (E,CF (S,TF)), function f -> Lambda (S, function s -> (Conj (Conj (apply (apply f s) x, T (z,[s;x])), Identity ( xx,(Plus  (x,y) )))))))))
[("with","",["(lappli)";]);];;

let dh4 = makelexcat 
[(Det,Right);(DP,Cat);(K2,Minus);(Q2,Minus);] 
(function z ->Vcs ())  
[("(/)", "", ["(dh4)";]);];;

let original_lex = List.flatten [core_lexicon;dh4;ndiv;appart;lio;ldo;lappli;subagrio];;


let myvacuous = makelexcat 
[(DP,Cat)] 
(function z ->  T (z,[Vcs()])) 
[("eemp","",["(myvacuous)"])];;

let com = makelexcat 
[(Det,CLeft);(Q,Pos);(Det,CLeft);(LApplP,Cat)] 
(function z -> Lambda (E, function x -> Lambda (E, function  y -> Plus ( x,y)))) 
[("com","com",["com";]);];;

let meet = makelexcat 
[(LApplP,Right);(H,Cat);(VP,Cat)] 
(function z ->  Lambda (S , function ss -> Lambda (CF (S,TF), function f -> Lambda (S , function s -> (Conj (Conj (Conj (AtPlurPart (s,ss) ,(T (z,[s]))), apply f s ),T ("SEQUENCE",[ss]) ) ))))) 
[("meet","meet",["meet";]);];;

let sum = makelexcat 
[(N,Right);(Det,Cat);(K,Minus);(Q,Minus);(Det,Cat)] 
(function z ->  Lambda (E , function x ->  Lambda (CF (E,TF) , function p -> Lambda (CF (E,TF) ,function q -> (D (Some,x,apply p  x, apply q   x)))))) 
  [("(sum)","",["sum";"(sum)"]);];;

let applcom = makelexcat 
[(VP,CRight);(K,Pos);(Det,Right);(Q,SPos);(LvP,Cat)] 
(function z -> Lambda (E, function x -> Lambda (E, function y -> Plus ( x,y)))) 
[("//eemp","agents",["(appl)"])];;
 
let combleft = makelexcat 
[(Det,Right);(DP,Cat)] 
(function z ->  Lambda (E, function x -> T ("left",[x]))) 
[("//eemp","",["(combleft)"])];;

let combright = makelexcat 
[(Det,Cat)] 
(function z ->  (V "right")) 
[("//eemp","",["(combright)"])];;


let lexicon = List.flatten [original_lex;com;sum;applcom;meet;myvacuous;subj;combleft;combright];;
(************************************************************************************)
(************************************************************************************)
