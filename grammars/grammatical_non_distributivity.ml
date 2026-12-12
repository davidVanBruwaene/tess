open Tesslib.Utilities
open Tesslib.Tess

let xclose = makelexcat 
[(VP,Right);(PhV,Cat);(ST,Cat)] 
(function z -> Vcs ())  
  [("\\emp","",["(x)";"x";"(eclosure)"])];;

let davidsonian = List.flatten [xclose];;

(* Moves to S level to check the subject's features *)
let voicedp = makelexcat 
[(VP,Right);(ST,Cat)] 
(function x -> Vcs ())  
[("","",["(ip)"])];;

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

let the = makelexcat 
[(N,Right);(DP,Cat);(K,Minus);(Q,SMinus)] 
(function z -> Lambda ((CF (E,TF) , function p -> let x = (V (gensingular 1)) in (abstraction#add x); Lambda ((CF (E, TF) , function  q -> D (The, x, (apply p  x), (apply q x)))))))  
[("the" , "" , ["the";]);];;

(* Directly-referential definite plural; its restriction rides the abstraction store, which fails if the entry also carries a case feature *)
let theplural = makelexcat 
[(N,Right);(DP,Cat)] 
(function z -> Lambda (CF (E,TF), function p ->
   let xx = PV (genplural 1) in (abstraction#add xx); xx))
[("the^{pl}","",["the-pl";"the_pl";"thepl";"thepl."]);];;

(* Directly-referential singular definite: [[the N]] = Iota x. N(x); shares the key `the' with the quantificational entry, so both derivations are produced *)
let the_ref = makelexcat
(* (K,Minus) is required by the clause spine (agrs checks case); no (Q,SMinus), since a term must not enter quantifier storage *)
[(N,Right);(DP,Cat);(K,Minus)]
(function z -> Lambda (CF (E,TF), function p ->
   let x = gensingular 1 in Iota (x, apply p (V x))))
[("the","",["the";"the-sg";"thesg";"this";"that"]);];;

let a = makelexcat 
[(N,Right);(DP,Cat);(K,Minus);(Q,SMinus)] 
(function z -> Lambda ((CF (E,TF) ,function p -> let x = (V (gensingular 1)) in (abstraction#add x); Lambda ((CF (E, TF) , function  q -> D (Some, x,apply p x, 
  apply q  x)))))) 
[("a","",["a";"an";]);];;

let all = makelexcat 
[(N,Right);(DP,Cat);(K,Minus);(Q,SMinus)] 
(function z ->   (Lambda (CF (E,TF), function  p -> let x = (V (gensingular 1)) in (abstraction#add x); (Lambda (CF (E,TF) , function q -> D (All,x,apply p  x, 
  apply q x)))))) 
[("all","",["every";"all";]);("each","",["(each)";"each";])];;

let some = makelexcat 
[(N,Right);(DP,Cat);(K,Minus);(Q,SMinus)] 
(function z ->  (Lambda (CF (E,TF) , function p -> let x = (V (gensingular 1)) in (abstraction#add x); (Lambda (CF (E, TF) , function  q -> 
D (Some,x, apply p x, apply q x)))))) 
[("some","",["some";"(some)"]);];;

let n = makelexcat 
[(N,Cat)] 
(function z -> (Lambda (E , function  x -> T (z,[x]))))  
(* Not in english_lexicon: nouns added here are unreachable; add them to n_sg and n_pl *)
[("hallway","hallway",["hallway";"hallways"]);("book","book",["book";"books"]);("cat","cat",["cat";"cats";"Cat"]);("column","column",["column";"columns";"Column"]);("pillar","pillar",["pillar";"pillars";"Pillars"]);("critic","critic",["critic";"critics";"Critic"]);("boy","boy",["boy";"boys";"Boy"]);("duck","duck",["duck";"ducks";"Duck"]);("editor","editor",["editor";"editors";"Editor"]);("stripe","stripe",["stripe";"stripes";"Stripe"]);("frog","frog",["frog";"frogs";"Frog"]);("lake","lake",["lake";"lakes";"Lake"]);("linguist","linguist",["linguist";"linguists";"Linguist"]);("maestro","maestro",["maestro";"maestros";"Maestro"]);("philosopher","philosopher",["philosopher";"philosophers";"Philosopher"]);("publisher","publisher",["publisher";"publishers";"Publisher"]);("girl","girl",["girl";"girls";"Girl"]);("tonne","tonne",["tonne";"ton";"Tonne";"Ton"]);("apple","apple",["apple";"apples";"Apple"]);("basket","basket",["basket";"baskets";]);("solipsist","solipsist",["solipsist";"solipsists";]);("food","food",["food";]);
 (* Each word below serves a sentence from the literature (Krifka 1990, 1996; Elbourne 2005; Champollion 2009; Muskens) *)
 ("ship","ship",["ship";"ships";"Ship"]);("lock","lock",["lock";"locks";"Lock"]);
 ("year","year",["year";"years";"Year"]);("farmer","farmer",["farmer";"farmers";"Farmer"]);
 ("donkey","donkey",["donkey";"donkeys";"Donkey"]);("mistake","mistake",["mistake";"mistakes";"Mistake"]);
 ("manuscript","manuscript",["manuscript";"manuscripts";"Manuscript"]);
 ("student","student",["student";"students";"Student"]);("article","article",["article";"articles";"Article"]);
 ("woman","woman",["woman";"women";"Woman";"Women"]);("boat","boat",["boat";"boats";"Boat"]);
 (* `copy' approximates the noun-noun compound in `copy editors' (Champollion 2009); the grammar has no compounding *)
 ("copy","copy",["copy";"copies";"Copy"])   ];;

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

let explmg = makelexcat 
[(EXPL,Cat);(K,Minus);] 
(function z -> Lambda (E, function x -> x))
[("it","",["it";]);];;

(*Optional expletive selector for vP.*)
let expl_helper = makelexcat 
[(VP,CRight);(EXPL,Right);(VP,Cat);] 
(function x -> Vcs ())  
[("\\emp","",["(expl)";]);];;

(* Possessive adjectives *)

let dmg1 = makelexcat 
[(Det,Right);(DP,Cat);(K,Minus);(Q,Minus)] 
(function x -> Vcs ())  
[("\\emp","",["(dmg1)"]);];;

let adj =  makelexcat
[(N,Right);(NP,MinusJoin);(NP,Join);(N,Cat)] 
(function z ->   Lambda (E , function x -> T (z,[x])))  
([("Nuer","Nuer",["Nuer";"nuer"]);("grey","Grey",["grey";"gray"]);("busy","Busy",["busy"]);("friendly","Friendly",["friendly"]);
 (* `last' is an ordinary adjective here; its temporal semantics is not modelled *)
 ("last","Last",["last"]);
 (* Winter 2001 (13): old/new conflict, old/interesting do not *)
 ("old","Old",["old"]);("new","New",["new"]);("interesting","Interesting",["interesting"]);] @ Open_class.adjective_rows);;

let singular = makelexcat 
[(N,CRight);(Nmbr,Cat);(Sg,Minus)] 
(function z -> (Vcs ()))  
[("\\emp","",["(sg)";"-sg"]);];;

let plural = makelexcat 
[(N,CRight);(Nmbr,Cat);(Pl,Minus)] 
(function z -> (Vcs ()))  
[("-s","",["(pl)";"-pl";"-s"]);];;

let dp_np = List.flatten [subj;obj;io;voicedp;the;a;all;some;n;pnmg;dpmg;explmg;expl_helper;adj;dmg1;plural;singular];;

let vactive = makelexcat 
[(VB,Right);(VB,MinusJoin);(VB,Join);(DP,Right);(LvP,Cat)] 
(function z -> Lambda (E, function x -> Lambda (S, function s -> T (z,[s;x])))) 
[("\\emp","Agent",["(voice)";"(v-a)";"vactive";"(vactive)";"(v-active)";"v";"(v)"]);("\\emp","Experiencer",["(v-e)"]);("\\emp","Experiencer",["(v-p)"]);("\\emp","Experiencer",["(v-t)"])];;

(* Voice*: \xx \ee. Forall x (x <= xx <-> Exists e (e <= ee & Agent(e) = x)), type <E,<V,t>> *)
let vstar = makelexcat 
[(VB,Right);(VB,MinusJoin);(VB,Join);(DP,Right);(LvP,Cat)] 
(function z ->
  Lambda (PE, function xx ->
    Lambda (PS, function ee ->
      Un (V "x",
        Bicond (AtPlurPart (V "x", xx),
          Ex (V "se",
            Conj (AtPlurPart (V "se", ee), T (z, [V "se"; V "x"]))))))))
[("\\emp","Agent",["(voice*)";"(vstar)";"(v*)";"vstar"])];;

(* Voice*_w, the bare entry: only the left-to-right half of Voice*'s biconditional (Impl, not Bicond) *)
let vstar_w = makelexcat
[(VB,Right);(VB,MinusJoin);(VB,Join);(DP,Right);(LvP,Cat)]
(function z ->
  Lambda (PE, function xx ->
    Lambda (PS, function ee ->
      Un (V "x",
        Impl (AtPlurPart (V "x", xx),
          Ex (V "se",
            Conj (AtPlurPart (V "se", ee), T (z, [V "se"; V "x"]))))))))
[("\\emp","Agent",["(voice*w)";"(vstarw)";"(v*w)";"vstarw"])];;



(* GNV: grammatically non-distributive verbs *)

let gnv1 = makelexcat 
[(LApplP,Right);(VB,Cat)] 
(function z -> Lambda (S, function s -> (T (z,[s]))))
[("gather","Gather",["gather"]);("overlap","overlap",["overlap"])];;

let gnv2 = makelexcat 
[(CGRIO,Right);(VB,MinusJoin);(CGRO,Right);(VB,MinusJoin);(LApplP,Cat)] 
(function z ->  Lambda (S, (function r -> Lambda (S, (function s -> T ("Salient",[s;r]))))))
[("\\emp","",["(coll.)"])];;

let iv1 = makelexcat 
[(VB,Cat)] 
(function z ->  Lambda (S, function s -> T (z,[s])))
([("consent","consent",["consent";"consented";"consents";"consenting"]);
 ("contend","contend",["contend";"contended";"contends";"contending"]);
 ("run","run",["run";"ran";"runs";"running"]);
 (* Mass-compatible intransitives, so mass predication can be tested on an eventive predicate *)
 ("spill","spill",["spill";"spills";"spilled";"spilling"]);("freeze","freeze",["freeze";"freezes";"froze";"freezing"]);("relax","relax",["relax";"relaxed";"relaxes";"relaxing"]);("die","die",["die";"dying"]);("pretend","pretend",["pretend";"pretends";"pretended";"pretending"]);("sleep","sleep",["sleep";"sleeps";"slept";"sleeping"]);("swim","swim",["swim";"swam";"swims";"swimming"]);("rain","rain",["rain";"raining"]);
 (* jump: Brisson 2003 (5)/(6); fly, quack: Winter 2001 (12); stand: Winter 2001 (1)-(2); irregular forms must be listed, as inflection is the only route to a surface form *)
 ("jump","jump",["jump";"jumps";"jumped";"jumping"]);
("fly","fly",["fly";"flies";"flew";"flying"]);

 (* `pass' is also in transitive_words; both frames are needed (`passed through the lock', `pass the salt') *)
 ("pass","pass",["pass";"passes";"passed";"passing"]);
 ("stand","stand",["stand";"stands";"stood";"standing"]);("quack","quack",["quack";"quacks";"quacked";"quacking"]);] @ Open_class.intransitive_rows);;

let cbvp = makelexcat 
[(C,Right);(K,Pos);(DP,Left);(VP,Cat)]  
(function z->  Lambda (E, function x -> Lambda (S,function s -> T (z,[s;x]))))
[("expect","expect",["expect"]);];;

(* Shared by transvp and its plural-object twin; (KObj,Pos) must precede (VB,Cat) so the object checks case before the subject merges (SMC) *)
let transitive_words =
([("kill","kill",["kill";"kills";"killed";"killing"]);("admire","admire",["admire";"admires";"admired";"admiring"]);
 (* `introduce' tests the object-oriented reciprocal (`introduced the girls to each other'), which Voice* predicts unavailable *)
 ("introduce","introduce",["introduce";"introduces";"introduced";"introducing"]);
 ("give","give",["give";"gives";"gave";"giving"]);
 ("authorise","authorise",["authorise";"authorises";"authorised";"authorize";"authorized";"authorising";"authorizing"]);
 ("catch","catch",["catch";"caught";"catches";"catching"]);("offend","offend",["offend";"offends";"offended";"offending"]);("loath","loath",["loath";"loaths";"loathed";"loathing"]);("weigh","weigh",["weigh";"weighs";"weighed";"weighing"]);
 (* Sources: sink eg:boys-sank; own, beat Elbourne 2005; write Krifka 1996; adore, ignore Muskens; pass Krifka 1990 *)
 ("sink","sink",["sink";"sinks";"sank";"sunk";"sinking"]);("own","own",["own";"owns";"owned";"owning"]);
 ("beat","beat",["beat";"beats";"beaten";"beating"]);("write","write",["write";"writes";"wrote";"written";"writing"]);
 ("adore","adore",["adore";"adores";"adored";"adoring"]);("ignore","ignore",["ignore";"ignores";"ignored";"ignoring"]);
 ("pass","pass",["pass";"passes";"passed";"passing"]);] @ Open_class.transitive_rows);;

let transvp = makelexcat
[(DP,Right);(KObj,Pos);(VB,Cat)] 
(* Severed internal argument: [[sink]] = \y \e'. sinking(e') & patient(e', y), so a higher head can see the patient conjunct *)
(function z ->  Lambda (E, function x ->
   Lambda (S , function  s -> Conj (T (z,[s]), T ("patient",[s;x])))))
transitive_words;;

(* D262: the particle before the object (`took up his son'); the particle is a predicate of the event, as in part_adjoin *)
(* D509: `hard' is no particle before an object, or `ate hard bread' would describe the eating *)
let hard_prt prt = naiveapply prt (V "s_prt") = T ("hard", [V "s_prt"])
(* D509: nor the adverb of a verb that takes an adjective of its object, or of one with a clause, or `said he found it hard to relax' would have a hard finding or saying *)
let hard_misfit prt q = hard_prt prt
  && (let s = V "s_prt" in any_node (function T (("find" | "feel" | "make" | "think" | "see" | "keep" | "have" | "get"), [e]) | T (("Con" | "Dox"), [e; _]) -> e = s | _ -> false) (naiveapply q s))
let transvp_prt = makelexcat
[(PartP,Right);(DP,Right);(KObj,Pos);(VB,Cat)]
(function z -> Lambda (CF (S,TF), function prt -> if hard_prt prt then Uncomposed else Lambda (E, function x ->
   Lambda (S, function s -> Conj (Conj (T (z,[s]), T ("patient",[s;x])), naiveapply prt s)))))
transitive_words;;

(* D302: heavy-NP shift, the PP before the object (`bought in the market a goose and a swan'); lib/recognize.ml admits only an object of 3+ words *)
let transvp_hnps = makelexcat
[(PP,Right);(DP,Right);(KObj,Pos);(VB,Cat)]
(function z -> Lambda (CF (S,TF), function pp -> Lambda (E, function x ->
   Lambda (S, function s -> Conj (Conj (T (z,[s]), T ("patient",[s;x])), naiveapply pp s)))))
transitive_words;;

(* Transitive reciprocal: transvp selecting RDP, so only `each_other' reaches it; RECIP over the verb's relation (Winter) *)
let transvp_recip = makelexcat
[(RDP,Right);(KObj,Pos);(VB,Cat)]
(function z -> Lambda (PE, function y -> Lambda (S, function s -> RECIP (y, Name z))))
transitive_words;;

(* Plural-object entry (object typed PE, Schein); deliberately unwired: a TRN-free twin would let plural objects bypass vstar_recip_obj (see transvp_pl_trn) *)
let transvp_pl = makelexcat
[(DP,Right);(KObj,Pos);(VB,Cat)]
(* Severed patient, as in transvp *)
(function z -> Lambda (PE, function yy ->
   Lambda (S, function s -> Conj (T (z,[s]), T ("patient",[s; yy])))))
transitive_words;;

let oblpass = makelexcat 
[(C,Right);(PASS,Cat);] 
(function x -> Vcs ())  
[("rumored","rumored",["rumored";"rumoured";]);];;

(* Catenative *)
let ivc = makelexcat 
[(C,Right);(VB,Cat)] 
(function z -> Vcs ())  
[("seem","seem",["seem"]);];;

let fut = makelexcat 
[(X,Right);(Q,SPos);(ST,Cat)] 
(function x -> Vcs ())  
[("will","",["will"]);];;

let pas = makelexcat 
[(X,Right);(Q,SPos);(ST,Cat)] 
(function x -> Vcs ())  
[("was","",["was"]);];;

let perf = makelexcat 
[(PERF,Right);(X,Cat)] 
(function x -> Vcs ())  
[("have","",["have";]);];;

let prog = makelexcat 
[(PROG,Right);(Y,Cat);] 
(function x -> Vcs ())  
[("be","",["be";]);];;

let verb_phrase = List.flatten [ vactive; iv1; ivc; cbvp; transvp; transvp_prt; transvp_hnps; oblpass; fut; pas; prog; perf; gnv1;gnv2];;

(* NP-level PP; sample input: the apple (pnp1) (pnp2) in every basket *)

let pnp = makelexcat 
[(Det,Right);(K,Pos);(P,Cat)] 
(function z ->   Lambda (E, function x -> Lambda (E, function y -> T (z,[y;x])))) 
(* on: Winter 2001 (1); through: Krifka 1990 (1a); logforms are capitalised like `In' *)
[("In","In",["in";]);("On","On",["on";]);("Through","Through",["through";]);("To","To",["to";]);
 (* D246: `via', as `through' *)
 ("Via","Via",["via";])];;

let pnph1 = makelexcat 
[(P,CRight);(Lp,Cat)] 
(function z ->Vcs ()) 
[("\\emp","",["(pnph1)";])];;

let pnph2 = makelexcat 
[(P,CRight);(Q,SPos);(P,Cat)] 
(function z ->Vcs ()) 
[("\\emp","",["(pnph2)";])];;

(* Combines PPs and DPs *)
let pdph1 = makelexcat 
[(N,CRight);(P,Right);(N,Cat)] 
(function z ->    Lambda (CF (E,TF), (function p -> Lambda (E, function x -> Lambda (CF (E,TF), function q  -> Lambda (E, function  y -> Conj (apply p  x , apply q y)))))))
[("\\emp","",["(pdph1)";])];;

(* Checks minus Q at the D level so the PP takes scope over the containing DP *)
let pdph2 = makelexcat 
[(Det,Right);(Q,SPos);(Det,Cat)] 
(function z -> Vcs ())
[("\\emp","",["(pdph2)";])];;

let adposition = List.flatten [ pnp; pnph1; pnph2; pdph1; pdph2; ];;

let csent = makelexcat 
[(VP,Right);(C,Cat);] 
(function x -> Vcs ())  
[("that","",["that";]);];;

(* VP-internal complements *)
let cvp = makelexcat 
[(X,Right);(C,Cat);] 
(function x -> Vcs ())  
[("to","To",["to[c]";]);];;

(* Non-finite complements, for raising to object *)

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

let complement = List.flatten [csent; cvp; ic1; ic2; ic3; ];;

(* AgrS on the annotated path takes LvP and stays tenseless; the surface path uses agrs_t, which takes TP *)
let agrs = makelexcat 
[(LvP,Right);(K,Pos);(VP,Cat)] 
(function x -> Vcs ())  
[("\\emp","",["(agrs)";]);];;

(* AgrO: attracts the grammatical object *)
let ago = makelexcat 
[(VB,CRight);(VP,Cat)] 
(function x -> Vcs ())  
[("\\emp","",["(agro)";]);];;

(* AgrIO: attracts the grammatical indirect object *)
let agio = makelexcat 
[(VB,CRight);(K,Pos);(AGRIO,Cat)] 
(function x -> Vcs ())  
[("\\emp","",["(agrio)";]);];;

(* Attracts the low applicative indirect object *)
let cgio = makelexcat 
[(SubLv,Right);(K,Pos);(LApplP,Cat)] 
(function x -> Vcs ())  
[("\\emp","",["(lapplio)";]);];;

let pass1 = makelexcat 
[(VP,CRight);(PASS,Cat)] 
(function x -> Vcs ())  
[("-en","",["(pass)";"-en[pass]";"[en-pass]";]);];;

let pass2 = makelexcat 
[(PASS,Right);(LvP,Cat);] 
(function x -> Vcs ())  
[("be","",["be";"[be-pass]";"be[pass]";"be[-pass]"]);];;

let pres= makelexcat 
[(X,CRight);(K,Pos);(ST,Cat)] 
(function x -> Vcs ())  
[("-s","",["-s";"s";"(-s)";"-es";"es";"(-es)";"[pres]";"[-pres]";]);];;

let past = makelexcat 
[(X,CRight);(K,Pos);(ST,Cat)] 
(function x -> Vcs ())  
[("-ed","",["-ed";"ed";"(-ed)";"(ed)";"[past]";"[-past]";]);];;

let past2 = makelexcat 
[(PERF,CRight);(K,Pos);(Q,SPos);(ST,Cat)] 
(function x -> Vcs ())  
[("-ed","",["eedd";]);];;

let suf_perf = makelexcat 
[(Y,CRight);(PERF,Cat)] 
(function x -> Vcs ())  
[("-ed","",["(perf)";])];;

let sperf2 = makelexcat 
[(PROG,CRight);(PERF,Cat)] 
(function x -> Vcs ())  
[("-en","",["(perfct)";])];;

let suf_prog = makelexcat 
[(LvP,CRight);(PROG,Cat)] 
(function x -> Vcs ())  
[("-ing","",["-ing";"ing";"(prog)";"(-ing)";"(ing)"])];;

let isa = makelexcat 
[(Y,CRight);(X,Cat);] 
(function x -> Vcs ())  
[("\\emp","",["(y->x)";]);];;

let suf_prog_hlp = makelexcat 
[(LvP,CRight);(Y,Cat);] 
(function x -> Vcs ())  
[("\\emp","",["(v->y)";]);];;

let affix = List.flatten [agrs;ago; agio; cgio; pass1; pass2; pres; past; past2; suf_perf; sperf2; suf_prog; suf_prog_hlp; isa; ];;

let infin = makelexcat 
[(X,Right);(C,Cat)] 
(function z -> Vcs ())  
[("to","to",["to"]);];;

let particles = List.flatten [infin;];;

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

(* Reciprocal DP as the single token `each_other'; denotes a stored plural variable and imposes no reciprocity itself (RECIP applies to the predicate, Winter) *)
let each_other = makelexcat
[(RDP,Cat);(K,Minus);(KS,SMinus);(RCP,SMinus)]
(* Designated variable `recip', not minted: vstar_recip binds it by an identity conjunct, so one reciprocal per clause *)
(function z -> PV "recip")
[("each^{other}","",["each_other";"eachother"]);];;

let dh4 = makelexcat 
[(Det,Right);(DP,Cat);(K2,Minus);(Q2,Minus);] 
(function z ->Vcs ())  
[("(/)", "", ["(dh4)";]);];;

let original_lex = List.flatten [core_lexicon;dh4;ndiv;appart;lio;ldo;lappli;subagrio];;


(* Must be Vcs () so function_application's identity test lets composition through *)
let myvacuous = makelexcat 
[(DP,Cat)] 
(function _ ->  Vcs ()) 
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


(* Clause shapes an obligatory head can attach to; a closed t clause has no event variable left; <e,t> is the imperative root (D107) *)
let clause_shapes_headable =
  [ CF (PS, CF (S,TF));      (* plural subject, two events *)
    CF (S,  CF (S,TF));      (* singular subject, two events, including institutional clauses *)
    CF (PS, TF) ]            (* stative: one eventuality, no Caus *)

(* Number is read off the clause shape: a plural subject leaves PE or PS outermost, a singular one E or S *)
let shape_is_plural = function
  | CF (PE, _) | CF (PS, _) -> true
  | _ -> false

(* the agreeing subset of a mixed morphology list, chosen by the shape the entry is generated for *)
let agree t sg pl = if shape_is_plural t then pl else sg

let tns_shapes =
  clause_shapes_headable
  @ List.concat_map (fun t -> [CF (PE, t); CF (E, t)]) clause_shapes_headable

(* D113/D158: the world of evaluation, free at the root and read off the model; an embedding verb substitutes its own world for it *)
let world_actual = V "wactual"
let at_world p w = subst_var world_actual w p
(* D184: the opaque reading: Opq(r,w,p) is p as r's holder presents it in w, each name then denoting what the holder is acquainted with under it (Eval) *)
let acq_opaque r w p = T ("Opq", [r; w; p])
let in_world e = T ("Wld", [e; world_actual])

(* D500: `would' under an attitude, rewritten by the past tense above it; defined with D464's rewriters *)
let sot_would = ref (fun (e : expression) -> e)
(* past, or a perfect's runtime before its topic time; the future's Prec starts at Now *)
let sot_of deictic = if any_node (function T ("Prec", [i; _]) -> i <> Now | _ -> false) (deictic false (V "tt_chk") (V "s_chk"))
  then (fun p -> !sot_would p) else (fun p -> p)
let tns_entry ?(shapes = tns_shapes) ?(agr = fun _ -> []) ?(phon = "\\emp") ftrs morph deictic stative =
  let sot = sot_of deictic in
  List.concat_map (fun t ->
    (* locate the caused event, pushing under any leading individual abstraction *)
    let rec body ty p = match ty with
      | CF ((E | PE) as a, rest) -> Lambda (a, function x -> body rest (naiveapply p x))
      (* D418: a subject quantifier's slot left by the unselective GEN heads; a refused quantifier stays refused *)
      | CF (CF (CF (E, TF), TF) as a, rest) ->
          Lambda (a, function q -> match naiveapply p q with Uncomposed -> Uncomposed | p' -> body rest p')
      | CF (te, CF (S, TF)) ->           (* two eventualities: locate the caused one *)
          (* Minted outside the lambda: the body re-runs on every descent, and a gensym inside it would mint a fresh index each time *)
          let tt = V (geninterval 1) in
          Lambda (te, function ee -> Lambda (S, function e ->
            Conj (sot (naiveapply (naiveapply p ee) e), Conj (deictic stative tt e, in_world e))))
      | CF (te, TF) ->                   (* stative: one eventuality, no Caus *)
          let tt = V (geninterval 1) in
          Lambda (te, function ss ->
            Conj (sot (naiveapply p ss), Conj (deictic stative tt ss, in_world ss)))
      | _ -> Uncomposed in
    (* the agreement check goes before the Cat feature, as every SPos in this grammar does *)
    let ftrs = (match List.rev ftrs with
                | last :: rev_init -> List.rev rev_init @ agr t @ [last]
                | [] -> agr t) in
    makelexcat ftrs
      (function _ -> Lambda (t, function p -> body t p))
      [(phon,"",morph)])
    shapes

(* Tense relates the topic time tt to Now; aspect relates tt to the runtime tau(e) (Klein 1994, Kratzer 1998 sec. 7); T and Asp are fused in these entries *)

(* Simple tense: an eventive's runtime lies inside the topic time; a stative's runtime contains it. *)
let aspect_rel stative tt ev =
  let ts = V (geninterval 1) in
  if stative then Ex (ts, Conj (T ("Tau", [ev; ts]), T ("SubInt", [tt; ts])))
  else Ex (ts, Conj (T ("Tau", [ev; ts]), T ("Within", [ts; tt])))

(* Tense: the topic time against the utterance interval only *)
let pres_of tt body = Conj (body, T ("SubInt", [Now; tt]))   (* TU inside TT *)
let past_of tt body = Conj (body, T ("Prec", [tt; Now]))

let deictic_pres stative tt ev = pres_of tt (aspect_rel stative tt ev)
let deictic_past stative tt ev = past_of tt (aspect_rel stative tt ev)
(* Future: the mirror of the past, the topic time after the utterance *)
let fut_of tt body = Conj (body, T ("Prec", [Now; tt]))
let deictic_fut stative tt ev = fut_of tt (aspect_rel stative tt ev)

(* Progressive: tt properly inside the runtime; ProperlyInside needs witnesses in the model, so a sparse model gives false negatives; stative flag ignored *)
let prog_rel tt ev =
  let ts = V (geninterval 1) in
  Ex (ts, Conj (T ("Tau", [ev; ts]), T ("ProperlyInside", [tt; ts])))

let deictic_prog _stative tt ev = pres_of tt (prog_rel tt ev)
let deictic_past_prog _stative tt ev = past_of tt (prog_rel tt ev)

(* Perfect (Klein 1994): the runtime precedes the topic time; stative flag ignored *)
let perf_rel tt ev =
  let ts = V (geninterval 1) in
  Ex (ts, Conj (T ("Tau", [ev; ts]), T ("Prec", [ts; tt])))

let deictic_perf _stative tt ev = pres_of tt (perf_rel tt ev)
let deictic_past_perf _stative tt ev = past_of tt (perf_rel tt ev)

let agr_sg3 t = if shape_is_plural t then [] else [(SG3,SPos)]
let tns_pres = tns_entry ~agr:agr_sg3
                 [(LvP,Right);(TP,Cat)] ["(tns)"] deictic_pres false
(* D418: the stative tenses also take the unselective GEN heads' quantifier slot *)
let gq_slot_shapes = [CF (CF (CF (E,TF),TF), CF (PS,TF))]
let tns_pres_stat = tns_entry ~shapes:(tns_shapes @ gq_slot_shapes) [(SLvP,Right);(TP,Cat)] ["(tns-stat)"] deictic_pres true
(* a stative main verb's clause has the agentive spine's four shapes, so its tense heads are generated for those only *)
let statv_shapes = let b = [CF (S, CF (S,TF)); CF (PS, CF (S,TF))] in b @ [CF (E, List.nth b 0); CF (PE, List.nth b 1)]
let tns_pres_statv = tns_entry ~shapes:statv_shapes ~agr:agr_sg3 [(SLvPv,Right);(TP,Cat)] ["(tns-statv)"] deictic_pres true
(* D322: the singular present heads' twins checking rel_op_agr's SG3R, not SG3, so they do not wake every SG3 checker the D313 filter starves *)
let tns_pres_rel =
  let sg = List.filter (fun t -> not (shape_is_plural t)) in
  tns_entry ~shapes:(sg tns_shapes) ~agr:(fun _ -> [(SG3R,SPos)]) [(LvP,Right);(TP,Cat)] ["(tns-rel)"] deictic_pres false
  @ tns_entry ~shapes:(sg statv_shapes) ~agr:(fun _ -> [(SG3R,SPos)]) [(SLvPv,Right);(TP,Cat)] ["(tns-statv-rel)"] deictic_pres true

(* Past head: Prec(tt, Now); it checks (PST,SPos), so only a verb split_past has marked can merge with it, and tns_pres cannot *)
let tns_past =
  tns_entry [(LvP,Right);(PST,SPos);(TP,Cat)] ["(tns-past)"] deictic_past false
(* `will' is the overt future tense; tns_entry's default phon is null *)
let tns_fut =
  tns_entry ~phon:"will" [(LvP,Right);(INF,SPos);(TP,Cat)] ["will"] deictic_fut false
let tns_fut_stat =
  tns_entry ~shapes:(tns_shapes @ gq_slot_shapes) ~phon:"will" [(SLvP,Right);(INF,SPos);(TP,Cat)] ["will"] deictic_fut true
(* `shall' in its future sense only; the deontic `you shall not' is not modelled *)
let tns_shall =
  tns_entry ~phon:"shall" [(LvP,Right);(INF,SPos);(TP,Cat)] ["shall"] deictic_fut false
let tns_shall_stat =
  tns_entry ~shapes:(tns_shapes @ gq_slot_shapes) ~phon:"shall" [(SLvP,Right);(INF,SPos);(TP,Cat)] ["shall"] deictic_fut true
let tns_past_stat =
  tns_entry ~shapes:(tns_shapes @ gq_slot_shapes) [(SLvP,Right);(PST,SPos);(TP,Cat)] ["(tns-past-stat)"] deictic_past true
let tns_past_statv =
  tns_entry ~shapes:statv_shapes [(SLvPv,Right);(PST,SPos);(TP,Cat)] ["(tns-past-statv)"] deictic_past true
let tns_fut_statv =
  tns_entry ~shapes:statv_shapes ~phon:"will" [(SLvPv,Right);(INF,SPos);(TP,Cat)] ["will"] deictic_fut true
let tns_shall_statv =
  tns_entry ~shapes:statv_shapes ~phon:"shall" [(SLvPv,Right);(INF,SPos);(TP,Cat)] ["shall"] deictic_fut true

(* Marked-aspect twins select ProgP so the auxiliary sits below tense; ProgP erases the stative split, harmless only while deictic_prog ignores the stative flag *)
let tns_pres_prog = tns_entry [(ProgP,Right);(TP,Cat)] ["(tns-prog)"] deictic_prog false
let tns_past_prog =
  tns_entry [(ProgP,Right);(PST,SPos);(TP,Cat)] ["(tns-past-prog)"] deictic_past_prog false

let tns_pres_perf = tns_entry [(PerfP,Right);(TP,Cat)] ["(tns-perf)"] deictic_perf false
let tns_past_perf =
  tns_entry [(PerfP,Right);(PST,SPos);(TP,Cat)] ["(tns-past-perf)"] deictic_past_perf false

let tns_pres_mod = tns_entry [(ModP,Right);(TP,Cat)] ["(tns-mod)"] deictic_pres false
let tns_past_mod = tns_entry [(ModP,Right);(PST,SPos);(TP,Cat)] ["(tns-past-mod)"] deictic_past false
(* Perfective past modal head, the only licensor of PFV (see able_at) *)
let tns_past_mod_pfv =
  tns_entry [(ModP,Right);(PST,SPos);(PFV,SPos);(TP,Cat)] ["(tns-past-mod-pfv)"] deictic_past false

(* Present head for the PPI modals; no past, since must/should/ought/might carry no PST licensee *)
let tns_pres_modppi = tns_entry [(ModPPI,Right);(TP,Cat)] ["(tns-modppi)"] deictic_pres false

(* Auxiliary-raising twins for negation: (X,CRight) moves the auxiliary's head string into T (Stabler's =>X), and only neg_aux selects TAux *)
let tns_aux =
  tns_entry [(ModP,CRight);(TAux,Cat)] ["(tns-mod-aux)"] deictic_pres false
  @ tns_entry [(ModP,CRight);(PST,SPos);(TAux,Cat)] ["(tns-past-mod-aux)"] deictic_past false
  @ tns_entry [(ModP,CRight);(PST,SPos);(PFV,SPos);(TAux,Cat)] ["(tns-past-mod-pfv-aux)"] deictic_past false
  @ tns_entry [(ProgP,CRight);(TAux,Cat)] ["(tns-prog-aux)"] deictic_prog false
  @ tns_entry [(ProgP,CRight);(PST,SPos);(TAux,Cat)] ["(tns-past-prog-aux)"] deictic_past_prog false
  @ tns_entry [(PerfP,CRight);(TAux,Cat)] ["(tns-perf-aux)"] deictic_perf false
  @ tns_entry [(PerfP,CRight);(PST,SPos);(TAux,Cat)] ["(tns-past-perf-aux)"] deictic_past_perf false
  (* Copula twins, with the stative default; SLvP only: a main verb, SLvPv or LvP, raises past `not' only through D319's tns_auxv *)
  @ tns_entry [(SLvP,CRight);(TAux,Cat)] ["(tns-stat-aux)"] deictic_pres true
  @ tns_entry [(SLvP,CRight);(PST,SPos);(TAux,Cat)] ["(tns-past-stat-aux)"] deictic_past true
  (* D177: overt `will' in T projects TAux as well, so `neg_aux' raises it past `not': `will not relax' *)
  @ tns_entry ~phon:"will" [(LvP,Right);(INF,SPos);(TAux,Cat)] ["will"] deictic_fut false
  @ tns_entry ~phon:"will" [(SLvP,Right);(INF,SPos);(TAux,Cat)] ["will"] deictic_fut true
  (* D404: `shall' in T projects TAux as `will' does, so `shall not' and `shall I' reach neg_aux and agrs_q *)
  @ tns_entry ~phon:"shall" [(LvP,Right);(INF,SPos);(TAux,Cat)] ["shall"] deictic_fut false
  @ tns_entry ~phon:"shall" [(SLvP,Right);(INF,SPos);(TAux,Cat)] ["shall"] deictic_fut true

(* D188: counterfactual `would have', fake past (Iatridou 2000): a past perfect, as the antecedent's `had', owing CFM, which only the counterfactual `if' checks *)
let tns_cf_would = tns_entry ~phon:"would" [(PerfP,Right);(INF,SPos);(TP,Cat);(CFM,SMinus)] ["would"] deictic_past_perf false
  (* `would not have': `would' in T projects TAux too, so `neg_aux' raises it past `not', as D177's `will not' *)
  @ tns_entry ~phon:"would" [(PerfP,Right);(INF,SPos);(TAux,Cat);(CFM,SMinus)] ["would"] deictic_past_perf false

let tns = tns_pres @ tns_past @ tns_fut @ tns_fut_stat @ tns_shall @ tns_shall_stat @ tns_pres_prog @ tns_past_prog
            @ tns_pres_perf @ tns_past_perf @ tns_pres_mod @ tns_past_mod @ tns_past_mod_pfv @ tns_pres_modppi
            @ tns_pres_stat @ tns_past_stat @ tns_pres_statv @ tns_past_statv @ tns_fut_statv @ tns_shall_statv @ tns_cf_would @ tns_pres_rel



let lexicon = List.flatten [original_lex;com;sum;applcom;meet;myvacuous;subj;combleft;combright;vstar;vstar_w;theplural;the_ref];;

(* English surface-order lexicon (Stabler 2001 G1): voice_hm selects VB by head movement (CRight); the null G0 voice heads are left out, or SOV would parse too *)
let voice_hm = makelexcat
[(CausP,CRight);(VB,MinusJoin);(VB,Join);(DP,Right);(LvP,Cat)]
(function z -> Lambda (E, function x -> Lambda (S, function s -> T (z,[s;x]))))
[("\\emp","Agent",["(voice-hm)";"(v-hm)"])];;

(* Singular-spine TRN checker: voice_hm plus (TRN,SPos); it discharges TRN without binding, and being E-typed cannot apply to a plural subject *)
let voice_hm_trn = makelexcat
[(CausP,CRight);(VB,MinusJoin);(VB,Join);(DP,Right);(TRN,SPos);(LvP,Cat)]
(function z -> Lambda (E, function x -> Lambda (S, function s -> T (z,[s;x]))))
[("\\emp","Agent",["(voice-hm)";"(v-hm)"])];;

(* D274 (Martin 2018's Cause): an event subject v is a further cause of the clause's causing event, so no agent is introduced and a frame dates that event, not v *)
let voice_cause_at feats = makelexcat feats
  (* it takes CausP by function application, since compose's event identification is typed for an individual subject *)
  (function _ -> Lambda (CF (PS, CF (S,TF)), function causp -> Lambda (S, function v -> Lambda (S, function s -> Lambda (S, function e ->
     Conj (T ("cause", [v; s]), naiveapply (naiveapply causp (Sing s)) e))))))
  [("\\emp","Cause",["(voice-cause)"])]
let voice_cause = voice_cause_at [(CausP,CRight);(VB,MinusJoin);(VB,Join);(DPev,Right);(LvP,Cat)]
  @ voice_cause_at [(CausP,CRight);(VB,MinusJoin);(VB,Join);(DPev,Right);(TRN,SPos);(LvP,Cat)]

(* D201: the constitutive Voice (I-12): the causing events ss are basic, and the group-atom subject is the Agent of the institutional event they jointly constitute *)
let voice_const_at feats = makelexcat feats
  (function _ -> Lambda (E, function x -> Lambda (PS, function ss ->
     let si = V "s_inst" in Ex (si, Conj (T ("Agent", [si; x]), T ("Constitutes", [ss; si]))))))
  [("\\emp","Agent",["(voice-const)"])]
let voice_const = voice_const_at [(CausPg,CRight);(VBg,MinusJoin);(VBg,Join);(DPg,Right);(LvP,Cat)]
                  @ voice_const_at [(CausPg,CRight);(VBg,MinusJoin);(VBg,Join);(DPg,Right);(TRN,SPos);(LvP,Cat)]
  (* D247: the clause's PS shape reads as plural to every agreeing head, so the singular group atom agrees here: it checks a 3sg verb's SG3 *)
  @ voice_const_at [(CausPg,CRight);(VBg,MinusJoin);(VBg,Join);(DPg,Right);(SG3,SPos);(LvP,Cat)]
  @ voice_const_at [(CausPg,CRight);(VBg,MinusJoin);(VBg,Join);(DPg,Right);(TRN,SPos);(SG3,SPos);(LvP,Cat)]
  (* D247: or owes SG3 to an auxiliary above, as pro_sg_agr's `I' does to the present head *)
  @ voice_const_at [(CausPg,CRight);(VBg,MinusJoin);(VBg,Join);(DPg,Right);(LvP,Cat);(SG3,SMinus)]
  @ voice_const_at [(CausPg,CRight);(VBg,MinusJoin);(VBg,Join);(DPg,Right);(TRN,SPos);(LvP,Cat);(SG3,SMinus)];;

(* D255: a holding entry has a conforming world and ranges over a domain of at least two cases; each conforming world holds an instance in every case *)
let holding_entry sg = let c1 = V "c_dom1" and c2 = V "c_dom2" in
  Conj (Ex (V "w_imp", T ("Ful", [sg; V "w_imp"])),
        Ex (c1, Ex (c2, Conj (NonIdentity (c1, c2), Conj (T ("Case", [sg; c1]), T ("Case", [sg; c2]))))))
let in_every_case sg w body = let c = V "c_case" and e = V "s_rule" in
  Un (w, Impl (T ("Ful", [sg; w]), Run (c, T ("Case", [sg; c]), body c e)))

(* D250: the rule reading is a settled entry in the subject's book that names it holder; its conforming (Ful) worlds hold the subject's act, own or constituted, and the stative tense locates the entry *)
let voice_std_at feats =
  let ss = PV "ss_rule" and w = V "w_rule" and si = V "s_inst" in
  makelexcat feats
  (function _ -> Lambda (CF (PS, CF (S,TF)), function p -> Lambda (E, function x -> Lambda (PS, function sg ->
     let act = Disj (Ex (si, Conj (T ("Agent", [si; x]), T ("Constitutes", [ss; si]))), T ("Agent", [ss; x])) in
     Conj (Conj (Conj (T ("Entry", [sg; x]), T ("Holder", [sg; x])), holding_entry sg),
           in_every_case sg w (fun c e ->
             Ex (ss, Ex (e, Conj (naiveapply (naiveapply p ss) e, Conj (T ("Wld", [e; w]), Conj (act, T ("InCase", [e; c]))))))))))))
  [("\\emp","Holder",["(voice-std)"])]
let voice_std = voice_std_at [(CausPg,CRight);(DPg,Right);(SLvP,Cat)]
  @ voice_std_at [(CausPg,CRight);(DPg,Right);(TRN,SPos);(SLvP,Cat)]
  @ voice_std_at [(CausPg,CRight);(DPg,Right);(SG3,SPos);(SLvP,Cat)]
  @ voice_std_at [(CausPg,CRight);(DPg,Right);(TRN,SPos);(SG3,SPos);(SLvP,Cat)];;

(* D251: the role-holder's rule reading (Krifka et al.'s John): the entry stands in some book, named y, and names the individual subject holder; its conforming worlds hold the subject's own act *)
let voice_std_dp_at feats =
  let ss = PV "ss_rule" and w = V "w_rule" in
  makelexcat feats
  (function _ -> Lambda (CF (PS, CF (S,TF)), function p -> Lambda (E, function x -> Lambda (PS, function sg ->
     Conj (Conj (Conj (Ex (V "y_book", T ("Entry", [sg; V "y_book"])), T ("Holder", [sg; x])), holding_entry sg),
           in_every_case sg w (fun c e ->
             Ex (ss, Ex (e, Conj (naiveapply (naiveapply p ss) e, Conj (T ("Wld", [e; w]), Conj (T ("Agent", [ss; x]), T ("InCase", [e; c]))))))))))))
  [("\\emp","Holder",["(voice-std-dp)"])]
(* D251: restricted to proper names (DPn) and the 3sg present (SG3 checked here): on every singular DP, or on names in every tense, it changed the readings of other sentences *)
let voice_std_dp = voice_std_dp_at [(CausP,CRight);(DPn,Right);(SG3,SPos);(SLvP,Cat)]
  @ voice_std_dp_at [(CausP,CRight);(DPn,Right);(TRN,SPos);(SG3,SPos);(SLvP,Cat)];;

(* D258: the decision entry (Copley's futurate): one planned act whose runtime follows now, in the present simple only (SG3 on the Voice) *)
let voice_dec_at feats =
  let ss = PV "ss_dec" and w = V "w_dec" and si = V "s_inst" and e = V "s_dec" and i = V "i_dec" in
  makelexcat feats
  (function _ -> Lambda (CF (PS, CF (S,TF)), function p -> Lambda (E, function x -> Lambda (PS, function sg ->
     let act = Disj (Ex (si, Conj (T ("Agent", [si; x]), T ("Constitutes", [ss; si]))), T ("Agent", [ss; x])) in
     let later = Ex (i, Conj (T ("Tau", [e; i]), T ("Prec", [Now; i]))) in
     Conj (Conj (Conj (T ("Entry", [sg; x]), T ("Holder", [sg; x])), Ex (V "w_imp", T ("Ful", [sg; V "w_imp"]))),
           Un (w, Impl (T ("Ful", [sg; w]),
             Ex (ss, Ex (e, Conj (naiveapply (naiveapply p ss) e, Conj (T ("Wld", [e; w]), Conj (act, later))))))))))))
  [("\\emp","Holder",["(voice-dec)"])]
let voice_dec = voice_dec_at [(CausPg,CRight);(DPg,Right);(SG3,SPos);(SLvP,Cat)]
  @ voice_dec_at [(CausPg,CRight);(DPg,Right);(TRN,SPos);(SG3,SPos);(SLvP,Cat)];;

(* D251: an instance on occasion s: the clause's event, in the actual world, its runtime inside s's *)
let hab_inst ?act p s =
  let ss = PV "ss_hab" and e = V "s_hab" and i = V "i_hab" and j = V "i_hocc" in
  let body = Conj (naiveapply (naiveapply p ss) e, Conj (T ("Wld", [e; world_actual]),
    Ex (i, Ex (j, Conj (T ("Tau", [e; i]), Conj (T ("Tau", [s; j]), T ("Within", [i; j]))))))) in
  Ex (ss, Ex (e, match act with Some a -> Conj (body, a ss) | None -> body))
(* D251: Krifka et al. 1995 (86)'s GEN over occasions, the modal base realistic and the ordering source the model's normal occasions Occ(h,s), with existential import *)
let gen_occ h inst = let s = V "s_occ" in
  Conj (Un (s, Impl (T ("Occ", [h; s]), inst s)), Ex (s, T ("Occ", [h; s])))
let usually_occ h inst = let s = V "s_occ" in
  Conj (D (Most, s, T ("Occ", [h; s]), inst s), Ex (s, T ("Occ", [h; s])))
let ftt_occ h inst = let s = V "s_occ" and s' = V "s_occ2" in
  Ex (s, Ex (s', Conj (NonIdentity (s, s'), Conj (Conj (T ("Occ", [h; s]), T ("Occ", [h; s'])), Conj (inst s, inst s')))))
(* D418: GEN binding an indefinite subject with the occasion: each case an occasion with a member of the restrictor in it, InOcc(x,s) *)
let in_occ q s = naiveapply q (Lambda (E, function x -> T ("InOcc", [x; s])))
let case_scope q inst s = naiveapply q (Lambda (E, function x -> Conj (T ("InOcc", [x; s]), inst x s)))
let gen_occ_u h q inst = let s = V "s_occ" in
  let rs = Conj (T ("Occ", [h; s]), in_occ q s) in
  Conj (Un (s, Impl (rs, case_scope q inst s)), Ex (s, rs))
let usually_occ_u h q inst = let s = V "s_occ" in
  let rs = Conj (T ("Occ", [h; s]), in_occ q s) in
  Conj (D (Most, s, rs, case_scope q inst s), Ex (s, rs))
let ftt_occ_u h q inst = let s = V "s_occ" and s' = V "s_occ2" in
  Ex (s, Ex (s', Conj (NonIdentity (s, s'), Conj (Conj (T ("Occ", [h; s]), T ("Occ", [h; s'])),
    Conj (case_scope q inst s, case_scope q inst s')))))
(* only an existential [Some] subject is bound with the occasion; read_type's dummy quantifier yields Vcs and passes *)
let indef_gq q = match naiveapply q (Lambda (E, function _ -> Top)) with D (Some, _, _, _) | Vcs () -> true | _ -> false
let gq_e = CF (CF (E,TF),TF)
(* D418: the GEN heads' twins over a singular subject's open slot: lam x, its quantifier over the habit, or lam Q, bound with the occasion; no PE twin, which scoped a bare plural over the habit *)
let gen_open_twins quant quant_u t mk =
  mk (CF (E, t)) (function p -> Lambda (E, function x -> Lambda (PS, function h -> quant h (hab_inst (naiveapply p x)))))
  @ mk (CF (E, t)) (function p -> Lambda (gq_e, function q -> if not (indef_gq q) then Uncomposed else
      Lambda (PS, function h -> quant_u h q (fun x s -> hab_inst (naiveapply p x) s))))
(* D251: the bare habitual on the group-atom path only, as D250's standing Voice is; its instance is the subject's act, own or constituted *)
let voice_hab_at feats =
  makelexcat feats
  (function _ -> Lambda (CF (PS, CF (S,TF)), function p -> Lambda (E, function x -> Lambda (PS, function h ->
     let act ss = Disj (Ex (V "s_inst", Conj (T ("Agent", [V "s_inst"; x]), T ("Constitutes", [ss; V "s_inst"]))), T ("Agent", [ss; x])) in
     gen_occ h (hab_inst ~act p)))))
  [("\\emp","Holder",["(voice-hab)"])]
let voice_hab = voice_hab_at [(CausPg,CRight);(DPg,Right);(SLvP,Cat)]
  @ voice_hab_at [(CausPg,CRight);(DPg,Right);(TRN,SPos);(SLvP,Cat)]
  @ voice_hab_at [(CausPg,CRight);(DPg,Right);(SG3,SPos);(SLvP,Cat)]
  @ voice_hab_at [(CausPg,CRight);(DPg,Right);(TRN,SPos);(SG3,SPos);(SLvP,Cat)];;
(* D251: `usually' and `from time to time' over the whole Voice phrase, any subject; the singular clause checks its verb's SG3 here, as the stative tense does not *)
let freq_heads ?quant_u quant pre phon morph =
  List.concat_map (fun (t, agr) ->
    let mk ty sem = makelexcat (pre @ [(LvP,Right)] @ agr @ [(SLvP,Cat)])
      (function _ -> Lambda (ty, sem)) [(phon,"",morph)] in
    mk t (function p -> Lambda (PS, function h -> quant h (hab_inst p)))
    @ (match quant_u with Stdlib.Option.Some qu -> gen_open_twins quant qu t mk | Stdlib.Option.None -> []))
    [ (CF (PS, CF (S,TF)), []); (CF (S, CF (S,TF)), []); (CF (S, CF (S,TF)), [(SG3,SPos)]) ]
let usually = freq_heads ~quant_u:usually_occ_u usually_occ [] "usually" ["usually"]
let from_time_to_time = freq_heads ~quant_u:ftt_occ_u ftt_occ [(FrqP,Right)] "\\emp" ["(ftt)"]
  @ makelexcat [(FtT3,Cat)] (function _ -> Vcs ()) [("time","",["time"])]
  @ makelexcat [(FtT3,Right);(FtT2,Cat)] (function _ -> Vcs ()) [("to","",["to"])]
  @ makelexcat [(FtT2,Right);(FtT1,Cat)] (function _ -> Vcs ()) [("time","",["time"])]
  @ makelexcat [(FtT1,Right);(FrqP,Cat)] (function _ -> Vcs ()) [("from","",["from"])]
(* D251: `until 2019', `from january' on the runtime of the entry or the habit: until, the runtime meets the named interval; from, it is the runtime's first part *)
let tmp_names = makelexcat [(TmN,Cat)] (function z -> Name z) [("2019","2019",["2019"]);("2020","2020",["2020"]);("January","january",["january"])]
let tmp_stative =
  makelexcat [(TmN,Right);(TmpS,Cat)] (function _ -> Lambda (E, function j -> Lambda (PS, function sg ->
    let i = V "i_until" in Ex (i, Conj (T ("Tau", [sg; i]), T ("Meets", [i; j])))))) [("until","",["until"])]
  @ makelexcat [(TmN,Right);(TmpS,Cat)] (function _ -> Lambda (E, function j -> Lambda (PS, function sg ->
    let i = V "i_from" and k = V "i_fromk" in
    Ex (i, Conj (T ("Tau", [sg; i]), Conj (T ("SubInt", [j; i]), Un (k, Impl (T ("SubInt", [k; i]), Neg (T ("Prec", [k; j]))))))))))
    [("from","",["from"])]
  @ makelexcat [(TmpS,Right);(SLvP,Right);(SLvP,Cat)] (function _ -> Lambda (CF (PS,TF), function a -> Lambda (CF (PS,TF), function q ->
    Lambda (PS, function sg -> Conj (naiveapply q sg, naiveapply a sg))))) [("\\emp","",["(tmp-stat)"])];;

(* Numeral determiner: [[three]] = lam P lam Q. Num(3, xx, Forall x (x <= xx -> P(x)), Q(xx)); quantificational, so outside the directly referential fragment *)
let numeral = makelexcat
(* Numerals above one take a plural noun *)
[(Npl,Right);(DP,Cat);(K,Minus)]
(function z -> Lambda (CF (E,TF), function p ->
   let xx = genplural 1 in
   Lambda (CF (PE,TF), function q ->
     Num ((try int_of_string z with _ -> 0), PV xx,
          Un (V "x", Impl (AtPlurPart (V "x", PV xx), apply p (V "x"))),
          apply q (PV xx)))))
(* The key is the number and the inflections are the spellings; numerals are overt, so one cannot perturb a sentence that lacks it *)
[("two","2",["two";"2"]);("three","3",["three";"3"]);("four","4",["four";"4"]);
 ("five","5",["five";"5"]);("six","6",["six";"6"]);
 ("seven","7",["seven";"7"]);("eight","8",["eight";"8"]);("nine","9",["nine";"9"]);
 ("ten","10",["ten";"10"]);("twelve","12",["twelve";"12"]);("twenty","20",["twenty";"20"]);
 ("thirty","30",["thirty";"30"]);("forty","40",["forty";"40"]);("fifty","50",["fifty";"50"]);
 ("hundred","100",["hundred";"100"])];;

(* Existential bare plural, TESS's position outside the directly referential fragment; projects DPsl as it is stage-level only (Diesing 1992 (14)); bare_pl_gen keeps DP for the generic *)
let bare_pl = makelexcat
[(Npl,Right);(DPsl,Cat);(K,Minus)]
(function _ -> Lambda (CF (E,TF), function p ->
   let xx = genplural 1 in
   Lambda (CF (PE,TF), function q ->
     Ex (PV xx, Conj (Un (V "x", Impl (AtPlurPart (V "x", PV xx), apply p (V "x"))),
                      apply q (PV xx))))))
[("\\emp","",["(bare-pl)"])];;

(* Adnominal numeral for `the four officers': semantically transparent, so the count does not reach the logical form *)
let numeral_adn = makelexcat
(* Yields NplNum, not Npl, so the null bare-plural determiner cannot take it and `three boys relaxed' gets no count-losing parse *)
[(Npl,Right);(NplNum,Cat)]
(function _ -> Lambda (CF (E,TF), function p -> p))
(* Same cardinal list as numeral: the key is the number, the inflections are the spellings *)
[("two","2",["two";"2"]);("three","3",["three";"3"]);("four","4",["four";"4"]);
 ("five","5",["five";"5"]);("six","6",["six";"6"]);
 ("seven","7",["seven";"7"]);("eight","8",["eight";"8"]);("nine","9",["nine";"9"]);
 ("ten","10",["ten";"10"]);("twelve","12",["twelve";"12"]);("twenty","20",["twenty";"20"]);
 ("thirty","30",["thirty";"30"]);("forty","40",["forty";"40"]);("fifty","50",["fifty";"50"]);
 ("hundred","100",["hundred";"100"])];;

(* Definite over a numeral-modified noun: the_ref_pl's semantics selecting NplNum, so only the definite reaches the numeral phrase *)
let the_ref_pl_num = makelexcat
[(NplNum,Right);(DP,Cat);(K,Minus)]
(function z -> Lambda (CF (E,TF), function p ->
   let xx = genplural 1 in
   PIota (xx, Un (V "x", Bicond (AtPlurPart (V "x", PV xx), apply p (V "x"))))))
[("the","",["the";"the-pl";"thepl";"these";"those"]);];;

(* D305: a listed adjective as a plural human noun, `the evil-disposed': the people who are A, selected only by the_adj *)
let adj_human = makelexcat [(NplAdj,Cat)]
  (function z -> Lambda (E, function x -> Conj (T ("person", [x]), T (z, [x]))))
  (List.map (fun a -> (a, String.capitalize_ascii a, [a]))
     ["evil-disposed"; "wicked"; "weak"; "strong"; "ungrateful"; "dead"; "brave"; "rich"; "great"; "poor"; "covetous"])
let the_adj = makelexcat
[(NplAdj,Right);(DP,Cat);(K,Minus)]
(function _ -> Lambda (CF (E,TF), function p ->
   let xx = genplural 1 in
   PIota (xx, Un (V "x", Bicond (AtPlurPart (V "x", PV xx), apply p (V "x"))))))
[("the","",["the"]);];;

(* Proper names, type e; at-issue value only, the group-atom presupposition lives in group_atom_name *)
let proper_name = makelexcat
[(DP,Cat);(K,Minus)]
(function z -> Name z)
([("Mary","Mary",["mary"]);("Sue","Sue",["sue"]);("Jane","Jane",["jane"]);] @ Open_class.name_rows);;
(* D251: the same names projecting DPn, for the role-holder's standing Voice only *)
let proper_name_rh = makelexcat
[(DPn,Cat);(K,Minus)]
(function z -> Name z)
([("Mary","Mary",["mary"]);("Sue","Sue",["sue"]);("Jane","Jane",["jane"]);] @ Open_class.name_rows);;

(* Group-atom name as a pair: Acme* with the presupposition E!x (CorpKind(x) & Named(x, Acme Corp)), flagged no-accommodation *)
let group_atom_name = makelexcat
  ~presup:(function z ->
    let named v = Conj (T ("CorpKind", [v]), T ("Named", [v; Name (z ^ " Corp")])) in
    Ex (V "x", Conj (named (V "x"),
      Un (V "y", Impl (named (V "y"), Identity (V "y", V "x"))))))
  ~no_accom:true
[(DP,Cat);(K,Minus)]
(function z -> Name (z ^ "*"))
[("Acme","Acme",["acme"]);
 (* D246: the firms of UETA's comments *)
 ("Bookseller","Bookseller",["bookseller"]);("Automaker","Automaker",["automaker"]);];;
(* D201: the same entry projecting DPg, so only a group-atom subject reaches the constitutive Voice *)
let group_atom_name_g = makelexcat
  ~presup:(function z ->
    let named v = Conj (T ("CorpKind", [v]), T ("Named", [v; Name (z ^ " Corp")])) in
    Ex (V "x", Conj (named (V "x"), Un (V "y", Impl (named (V "y"), Identity (V "y", V "x"))))))
  ~no_accom:true
[(DPg,Cat);(K,Minus)]
(function z -> Name (z ^ "*"))
[("Acme","Acme",["acme"]);
 (* D246: the firms of UETA's comments *)
 ("Bookseller","Bookseller",["bookseller"]);("Automaker","Automaker",["automaker"]);];;

(* Type <<e,t>,E> diverges from the type E of [[the boys]] because the surface grammar needs a determiner-shaped entry *)
let the_ref_pl = makelexcat
(* (Npl,Right): the definite plural selects a plural noun, keeping the Voice* readings off `the girl' *)
[(Npl,Right);(DP,Cat);(K,Minus)]
(function z -> Lambda (CF (E,TF), function p ->
   let xx = genplural 1 in
   PIota (xx, Un (V "x", Bicond (AtPlurPart (V "x", PV xx), apply p (V "x"))))))
[("the","",["the";"the-pl";"thepl";"these";"those"]);];;

(* Reciprocal Voice*: adds the identity recip = xx; (RCP,SPos) keeps it off clauses without a reciprocal; built on vstar_hm; predicts subject orientation *)
let vstar_recip = makelexcat
[(CausP,CRight);(VB,MinusJoin);(VB,Join);(DP,Right);(KS,SPos);(RCP,SPos);(LvP,Cat)]
(function z ->
  Lambda (PE, function xx ->
    Lambda (PS, function ee ->
      Conj (
        Identity (PV "recip", xx),
        Un (V "x",
          Bicond (AtPlurPart (V "x", xx),
            Ex (V "se", Conj (AtPlurPart (V "se", ee), T (z, [V "se"; V "x"])))))))))
[("\\emp","Agent",["(voice*-hm)";"(vstar-hm)"])];;

(* Stative spine (Winter 2001 (13a)), a TESS commitment outside F: APred -> be -> StatP -> Holder*, parallel to VB -> Caus -> CausP -> Voice* *)

(* Predicative adjective: a predicate of states, unlike the attributive adj/adj_pl over individuals *)
let adj_pred = makelexcat
[(APred,Cat)]
(function z -> Lambda (S, function s -> T (z,[s])))
([("grey","Grey",["grey";"gray"]);("busy","Busy",["busy"]);("friendly","Friendly",["friendly"]);
 ("old","Old",["old"]);("new","New",["new"]);("interesting","Interesting",["interesting"]);
] @ Open_class.adjective_rows @ Open_class.predicative_only_rows);;

(* Winter's atom predicates (be numerous): typed over the plurality itself; `all the girls are numerous' (Winter (1b)) is wrongly accepted *)
let adj_atom = makelexcat
[(APredAtom,Cat);(KS,SMinus)]
(function z -> Lambda (PE, function xx -> T (z,[xx])))
[("numerous","Numerous",["numerous"]);];;

(* (K,Pos) is required: the than-DP carries (K,Minus), and the clause's other case licenser is the subject's (cf. prep_v_pl) *)
let than_p_at ty = makelexcat
[(DP,Right);(K,Pos);(ThanX,Cat)]
(function _ -> Lambda (ty, function y -> y))
[("than","",["than"]);];;
let than_p = than_p_at PE @ than_p_at E;;

(* The raise is required, as for pp_raise: the object moves to check case and lands left of `than' *)
let than_raise = makelexcat
[(ThanX,CRight);(ThanP,Cat)]
(function _ -> Vcs ())
[("\\emp","",["(than-raise)"]);];;

(* D143, Heim's maximum: every atom of the standard has a measured held state, and every such degree is below n1 *)
let comp_std_e ?(less = false) sc y n1 =
  let y' = V (gensingular 1) and s' = V (genevent 1) and n2 = V (gendegree 1) in
  let held = Conj (T ("Holder", [s'; y']), T ("Meas", [sc; s'; n2])) in
  let order = if less then T ("DLess", [n1; n2]) else T ("DLess", [n2; n1]) in
  Conj (Un (y', Impl (AtPlurPart (y', y), Ex (s', Ex (n2, held)))),
        Un (y', Un (s', Un (n2, Impl (Conj (AtPlurPart (y', y), held), order)))))
let comp_std z y n1 = comp_std_e (Name z) y n1
(* the standard with its ordering supplied: cmp n2 n1 holds of each standard degree n2 *)
let comp_std_rel sc y n1 cmp =
  let y' = V (gensingular 1) and s' = V (genevent 1) and n2 = V (gendegree 1) in
  let held = Conj (T ("Holder", [s'; y']), T ("Meas", [sc; s'; n2])) in
  Conj (Un (y', Impl (AtPlurPart (y', y), Ex (s', Ex (n2, held)))),
        Un (y', Un (s', Un (n2, Impl (Conj (AtPlurPart (y', y), held), naiveapply (naiveapply cmp n2) n1)))))

(* D145: Aesop's attested comparatives, each named by its positive's scale; better, worse and elder are suppletive *)
let comparative_rows =
  List.map (fun (form, scale) -> (form, scale, [form]))
    [ ("older","Old"); ("newer","New"); ("elder","Old"); ("better","Good"); ("worse","Bad");
      ("greater","Great"); ("larger","Large"); ("heavier","Heavy"); ("stronger","Strong"); ("younger","Young");
      ("poorer","Poor"); ("louder","Loud"); ("faster","Fast"); ("swifter","Swift"); ("lighter","Light");
      ("smaller","Small"); ("fiercer","Fierce"); ("nearer","Near"); ("harder","Hard"); ("slower","Slow");
      ("lower","Low"); ("finer","Fine"); ("closer","Close"); ("keener","Keen"); ("nobler","Noble") ]

(* D143, Wellwood: the comparative measures the held state, so be_pred and Holder* compose it as they compose `old' *)
let comp_adj_at ty = makelexcat
[(ThanP,Right);(APred,Cat)]
(function z -> Lambda (ty, function y -> Lambda (S, function s ->
   let n1 = V (gendegree 1) in
   Ex (n1, Conj (T ("Meas", [Name z; s; n1]), comp_std z y n1)))))
comparative_rows;;
let comp_adj = comp_adj_at PE @ comp_adj_at E;;

(* D146: with no than-phrase the standard is the contextual degree nctx, free, which the evaluator assigns as it assigns a topic time *)
let n_ctx = V "nctx"
let comp_bare = makelexcat
[(APred,Cat)]
(function z -> Lambda (S, function s ->
   let n1 = V (gendegree 1) in Ex (n1, Conj (T ("Meas", [Name z; s; n1]), T ("DLess", [n_ctx; n1])))))
comparative_rows;;

(* D146: the attributive comparative measures a state the individual holds, as the predicative one measures the held state *)
let comp_attr_at cat = makelexcat
[(cat,Right);(NP,MinusJoin);(NP,Join);(cat,Cat)]
(function z -> Lambda (E, function x ->
   let s = V (genevent 1) and n1 = V (gendegree 1) in
   Ex (s, Ex (n1, Conj (T ("Holder", [s; x]), Conj (T ("Meas", [Name z; s; n1]), T ("DLess", [n_ctx; n1])))))))
comparative_rows;;
let comp_attr = comp_attr_at N @ comp_attr_at Npl @ comp_attr_at Nmass;;

(* D148: an adverbial comparative measures the event against the contextual degree, as D51's manner adverbs predicate of it *)
let adv_comp = makelexcat
[(AdvP,Cat)]
(function z -> Lambda (S, function e ->
   let n1 = V (gendegree 1) in Ex (n1, Conj (T ("Meas", [Name z; e; n1]), T ("DLess", [n_ctx; n1])))))
(List.map (fun (form, scale) -> (form, scale, [form]))
  [ ("faster","Fast"); ("slower","Slow"); ("louder","Loud"); ("lower","Low"); ("nearer","Near");
    ("closer","Close"); ("harder","Hard"); ("better","Well") ]);;

(* D147: every gradable adjective also names its scale, for a degree head to select *)
let adj_deg = makelexcat [(AdjDeg,Cat)] (function z -> Name z)
  ([("grey","Grey",["grey";"gray"]);("busy","Busy",["busy"]);("friendly","Friendly",["friendly"]);
    ("old","Old",["old"]);("new","New",["new"]);("interesting","Interesting",["interesting"])]
   @ Open_class.adjective_rows @ Open_class.predicative_only_rows);;

(* D147: [more [powerful than the cat]]: the adjective takes the than-phrase, and more or less supplies the direction *)
let deg_rel = CF (Deg, CF (Deg, TF))
let adj_deg_than_at ty = makelexcat
[(ThanP,Right);(AdjDegP,Cat)]
(function z -> Lambda (ty, function y -> Lambda (deg_rel, function cmp -> Lambda (S, function s ->
   let n1 = V (gendegree 1) in
   Ex (n1, Conj (T ("Meas", [Name z; s; n1]), comp_std_rel (Name z) y n1 cmp))))))
  ([("grey","Grey",["grey";"gray"]);("busy","Busy",["busy"]);("friendly","Friendly",["friendly"]);
    ("old","Old",["old"]);("new","New",["new"]);("interesting","Interesting",["interesting"])]
   @ Open_class.adjective_rows @ Open_class.predicative_only_rows);;
let adj_deg_than = adj_deg_than_at PE @ adj_deg_than_at E;;
(* `more' passes <, standard below subject; `less' the converse *)
let more_less_than less = makelexcat
[(AdjDegP,Right);(APred,Cat)]
(function _ -> Lambda (CF (deg_rel, CF (S,TF)), function p ->
   naiveapply p (Lambda (Deg, function a -> Lambda (Deg, function b ->
     if less then T ("DLess", [b; a]) else T ("DLess", [a; b]))))))
[((if less then "less" else "more"),"",[(if less then "less" else "more")])];;
(* with no than-phrase the standard is D146's contextual degree *)
let more_less_bare less = makelexcat
[(AdjDeg,Right);(APred,Cat)]
(function _ -> Lambda (E, function sc -> Lambda (S, function s ->
   let n1 = V (gendegree 1) in
   Ex (n1, Conj (T ("Meas", [sc; s; n1]), if less then T ("DLess", [n1; n_ctx]) else T ("DLess", [n_ctx; n1]))))))
[((if less then "less" else "more"),"",[(if less then "less" else "more")])];;
let more_less = List.concat_map (fun l -> more_less_than l @ more_less_bare l) [false; true];;

(* D317: the phrasal equative [as [strong [as the bull]]], D147's [more [powerful than the cat]] with DLeq for DLess *)
let as_std_at ty = makelexcat
[(DP,Right);(K,Pos);(AsX,Cat)]
(function _ -> Lambda (ty, function y -> y))
[("as","",["as"]);];;
let as_std = as_std_at PE @ as_std_at E;;
(* the raise is required, as for than_raise *)
let as_raise = makelexcat
[(AsX,CRight);(AsP,Cat)]
(function _ -> Vcs ())
[("\\emp","",["(as-raise)"]);];;
let adj_deg_as_at ty = makelexcat
[(AsP,Right);(AdjEqP,Cat)]
(function z -> Lambda (ty, function y -> Lambda (deg_rel, function cmp -> Lambda (S, function s ->
   let n1 = V (gendegree 1) in
   Ex (n1, Conj (T ("Meas", [Name z; s; n1]), comp_std_rel (Name z) y n1 cmp))))))
  ([("grey","Grey",["grey";"gray"]);("busy","Busy",["busy"]);("friendly","Friendly",["friendly"]);
    ("old","Old",["old"]);("new","New",["new"]);("interesting","Interesting",["interesting"])]
   @ Open_class.adjective_rows @ Open_class.predicative_only_rows);;
let adj_deg_as = adj_deg_as_at PE @ adj_deg_as_at E;;
(* the first `as' passes <=: every standard degree is at or below the subject's *)
let as_eq = makelexcat
[(AdjEqP,Right);(APred,Cat)]
(function _ -> Lambda (CF (deg_rel, CF (S,TF)), function p ->
   naiveapply p (Lambda (Deg, function a -> Lambda (Deg, function b -> T ("DLeq", [a; b]))))))
[("as","",["as"])];;
let equative = as_std @ as_raise @ adj_deg_as @ as_eq;;

(* D149, Kennedy & McNally: very raises the standard, to a contextual degree nvery that itself meets the positive's *)
let n_very = V "nvery"
let very_rel sc x =
  let n1 = V (gendegree 1) in
  Conj (Ex (n1, Conj (T ("Meas", [sc; x; n1]), T ("DLess", [n_very; n1]))), T ("DStnd", [sc; n_very]))
let very_adj = makelexcat [(AdjDeg,Right);(APred,Cat)]
  (function _ -> Lambda (E, function sc -> Lambda (S, function s -> very_rel sc s))) [("very","",["very"])];;
(* a manner adverb names its scale, which very measures on the event *)
let adv_deg = makelexcat [(AdvDeg,Cat)] (function z -> Name z)
  ([("quickly","quick",["quickly"]);("slowly","slow",["slowly"]);("suddenly","sudden",["suddenly"]);
    ("angrily","angry",["angrily"]);("happily","happy",["happily"]);("easily","easy",["easily"]);
    ("earnestly","earnest",["earnestly"]);("piteously","piteous",["piteously"]);
    (* D490: the positive of adv_comp's `harder' *)
    ("hard","Hard",["hard"])] @ Open_class.manner_rows);;
(* D151: a degree word over an adjective or a manner adverb, given its relation to the scale *)
let deg_word word rel =
  makelexcat [(AdjDeg,Right);(APred,Cat)]
    (function _ -> Lambda (E, function sc -> Lambda (S, function s -> rel sc s))) [(word,"",[word])]
  @ makelexcat [(AdvDeg,Right);(AdvP,Cat)]
    (function _ -> Lambda (E, function sc -> Lambda (S, function e -> rel sc e))) [(word,"",[word])]
(* D151, after Meier: so is an equative against a contextual degree nso, so it is non-strict where very is strict *)
let n_so = V "nso"
let so_rel sc x = let n1 = V (gendegree 1) in Ex (n1, Conj (T ("Meas", [sc; x; n1]), T ("DLeq", [n_so; n1])))
(* D151: quite meets the positive's standard; on a maximum-standard adjective that standard is the maximum *)
let quite_rel sc x = let n1 = V (gendegree 1) in Ex (n1, Conj (T ("Meas", [sc; x; n1]), T ("DStnd", [sc; n1])))
let so_quite = deg_word "so" so_rel @ deg_word "quite" quite_rel;;
(* D290: degree too, past a contextual maximum ntoo *)
let n_too = V "ntoo"
let too_rel sc x = let n1 = V (gendegree 1) in Ex (n1, Conj (T ("Meas", [sc; x; n1]), T ("DLess", [n_too; n1])))
let too_deg = deg_word "too" too_rel;;

(* D152, Kennedy & McNally: much is very's counterpart on a deverbal adjective, with its own contextual degree nmuch *)
let n_much = V "nmuch"
let much_rel sc x =
  let n1 = V (gendegree 1) in
  Conj (Ex (n1, Conj (T ("Meas", [sc; x; n1]), T ("DLess", [n_much; n1]))), T ("DStnd", [sc; n_much]))
(* very much: very raises much's degree *)
let very_much_rel sc x =
  let n1 = V (gendegree 1) in
  Conj (Ex (n1, Conj (T ("Meas", [sc; x; n1]), T ("DLess", [n_very; n1]))),
        Conj (T ("DLess", [n_much; n_very]), T ("DStnd", [sc; n_much])))
let part_deg = makelexcat [(PartDeg,Cat)] (function z -> Name z) Open_class.participial_rows;;
let much_part =
  makelexcat [(PartDeg,Right);(APred,Cat)]
    (function _ -> Lambda (E, function sc -> Lambda (S, function s -> much_rel sc s))) [("much","",["much"])]
  @ makelexcat [(PartDeg,Right);(MuchP,Cat)] (function _ -> Lambda (E, function sc -> sc)) [("much","",["much"])]
  @ makelexcat [(MuchP,Right);(APred,Cat)]
      (function _ -> Lambda (E, function sc -> Lambda (S, function s -> very_much_rel sc s))) [("very","",["very"])];;
(* D379: verbal much, D152's relations measured on the event, on an amount scale Much since an adverb does not see its verb *)
let much_v =
  makelexcat [(AdvP,Cat)] (function _ -> Lambda (S, function e -> much_rel (Name "Much") e)) [("much","",["much"])]
  @ makelexcat [(MuchV,Cat)] (function _ -> Name "Much") [("much","",["much"])]
  @ makelexcat [(MuchV,Right);(AdvP,Cat)]
      (function _ -> Lambda (E, function sc -> Lambda (S, function e -> very_much_rel sc e))) [("very","",["very"])];;

(* D150: [very [great fear]]: an attributive adjective takes its noun as complement and a degree word as specifier *)
let deg_rel_t = CF (E, CF (S, TF))
let deg_attr_at cat = makelexcat
[(cat,Right);(DegW,Right);(cat,Cat)]
(function z -> Lambda (CF (E,TF), function p -> Lambda (deg_rel_t, function d -> Lambda (E, function x ->
   let s = V (genevent 1) in
   Conj (naiveapply p x, Ex (s, Conj (T ("Holder", [s; x]), naiveapply (naiveapply d (Name z)) s)))))))
  ([("grey","Grey",["grey";"gray"]);("busy","Busy",["busy"]);("friendly","Friendly",["friendly"]);
    ("old","Old",["old"]);("new","New",["new"]);("interesting","Interesting",["interesting"])]
   @ Open_class.adjective_rows);;
let deg_attr = deg_attr_at N @ deg_attr_at Npl @ deg_attr_at Nmass;;
let very_w = makelexcat [(DegW,Cat)]
  (function _ -> Lambda (E, function sc -> Lambda (S, function s -> very_rel sc s))) [("very","",["very"])];;
let very_adv = makelexcat [(AdvDeg,Right);(AdvP,Cat)]
  (function _ -> Lambda (E, function sc -> Lambda (S, function e -> very_rel sc e))) [("very","",["very"])];;

(* Collective copula and holder in one head: takes the atom predicate and the subject plurality directly *)
let be_atom = makelexcat
(* Plain selection, not CRight: `numerous' is overt, and head movement would concatenate its string onto the copula's *)
[(APredAtom,Right);(DP,Right);(KS,SPos);(SLvP,Cat)]
(function _ -> Lambda (CF (PE,TF), function pr ->
   Lambda (PE, function xx -> Lambda (PS, function ss ->
     Conj (T ("Holder", [ss; xx]), naiveapply pr xx)))))
[("be","",["am";"are";"is";"were";"was";"been"]);];;

(* [[be]] = lam P lam ss lam s. forall se (se <= ss -> P(se)); held_anchor makes the tense-located eventuality one of the held states *)
let held_anchor ss s body = Conj (AtPlurPart (s, ss), body)

let be_pred = makelexcat
[(APred,Right);(StatP,Cat)]
(function _ -> Lambda (CF (S,TF), function p ->
   Lambda (PS, function ss -> Lambda (S, function s -> held_anchor ss s @@
     Un (V "se", Impl (AtPlurPart (V "se", ss), naiveapply p (V "se")))))))
[("be","",["am";"are";"is";"were";"was";"been"]);];;

(* Copula over a stage-level predicate: be_pred's denotation, differing only in the categories it takes and builds *)
let be_pred_sl = makelexcat
[(APredSL,Right);(StatPsl,Cat)]
(function _ -> Lambda (CF (S,TF), function p ->
   Lambda (PS, function ss -> Lambda (S, function s -> held_anchor ss s @@
     Un (V "se", Impl (AtPlurPart (V "se", ss), naiveapply p (V "se")))))))
[("be","",["am";"are";"is";"were";"was";"been"]);];;

(* D277: `become AP', be_pred's held states with Inch(s), the tense-located state's onset, uninterpreted; the tense stays stative *)
let become_pred = List.concat_map (fun (a, c) -> makelexcat
  [(a,Right);(c,Cat)]
  (function _ -> Lambda (CF (S,TF), function p ->
     Lambda (PS, function ss -> Lambda (S, function s -> held_anchor ss s @@
       Conj (T ("Inch", [s]), Un (V "se", Impl (AtPlurPart (V "se", ss), naiveapply p (V "se"))))))))
  [("become","",["become";"becomes";"became"])]) [(APred, StatP); (APredSL, StatPsl)]

(* Holder* and its participation twin: Voice* with Agent replaced by Holder *)
let holder_star = makelexcat
[(StatP,CRight);(DP,Right);(SLvP,Cat)]
(function z ->
  Lambda (PE, function xx ->
    Lambda (PS, function ee ->
      Un (V "x",
        Bicond (AtPlurPart (V "x", xx),
          Ex (V "se", Conj (AtPlurPart (V "se", ee), T (z, [V "se"; V "x"]))))))))
[("\\emp","Holder",["(holder*-hm)"])];;

let holder_star_w = makelexcat
[(StatP,CRight);(DP,Right);(SLvP,Cat)]
(function z ->
  Lambda (PE, function xx ->
    Lambda (PS, function ee ->
      Un (V "x",
        Impl (AtPlurPart (V "x", xx),
          Ex (V "se", Conj (AtPlurPart (V "se", ee), T (z, [V "se"; V "x"]))))))))
[("\\emp","Holder",["(holder*w-hm)"])];;

(* Coordinators: strong (one state, both predicates) and weak (the state plurality splits) readings are both generated and the model decides (Winter 2001 (13)); `but' is `and' *)
let and_apred = makelexcat
[(APred,Right);(APred,Right);(APred,Cat)]
(function _ -> Lambda (CF (S,TF), function q ->
   Lambda (CF (S,TF), function p ->
     Lambda (S, function s -> Conj (naiveapply p s, naiveapply q s)))))
[("and","",["and";"but"]);];;

(* D307: each conjunct closes its own event, linked by CoLoc to the clause event e that the heads above address; Tess.distribute_coloc moves e's conditions onto it *)
let co_close p ee e = let v = V (genevent 1) in Ex (v, Conj (naiveapply (naiveapply p ee) v, T (coloc, [v; e])))
(* Yields StatPco, not StatP: holder_star selects by head movement (CRight), which cannot apply to a phrase headed by `and'; one Holder plurality, each conjunct its own state in it *)
let and_statp_cum = makelexcat
[(APred,Right);(StatP,Right);(StatPco,Cat)]
(function _ -> Lambda (CF (S,TF), function q ->
   Lambda (CF (PS, CF (S,TF)), function p ->
     Lambda (PS, function ss -> Lambda (S, function s ->
       Conj (co_close p ss s,
             Ex (V "s2", Conj (Conj (AtPlurPart (V "s2", ss), naiveapply q (V "s2")), T (coloc, [V "s2"; s])))))))))
[("and","",["and";"but"]);];;

(* Singular Holder: voice_hm with Holder for Agent *)
let holder_sg = makelexcat
[(StatP,CRight);(DP,Right);(SLvP,Cat)]
(function z -> Lambda (E, function x -> Lambda (S, function s -> T (z,[s;x]))))
[("\\emp","Holder",["(holder-hm)"])];;

(* Holder* over a coordinated stative, by plain selection; the stative counterpart of vstar_co/vstar_w_co *)
let holder_star_co = makelexcat
[(StatPco,Right);(DP,Right);(SLvP,Cat)]
(function z ->
  Lambda (PE, function xx ->
    Lambda (PS, function ee ->
      Un (V "x",
        Bicond (AtPlurPart (V "x", xx),
          Ex (V "se", Conj (AtPlurPart (V "se", ee), T (z, [V "se"; V "x"]))))))))
[("\\emp","Holder",["(holder*co-hm)"])];;

let holder_star_w_co = makelexcat
[(StatPco,Right);(DP,Right);(SLvP,Cat)]
(function z ->
  Lambda (PE, function xx ->
    Lambda (PS, function ee ->
      Un (V "x",
        Impl (AtPlurPart (V "x", xx),
          Ex (V "se", Conj (AtPlurPart (V "se", ee), T (z, [V "se"; V "x"]))))))))
[("\\emp","Holder",["(holder*wco-hm)"])];;

(* Marked transitive: transvp_pl plus the covert marker (TRN,SMinus), which only vstar_recip_obj checks; elsewhere complete discards the item *)
let transvp_pl_trn = makelexcat
(* Feature order is selectors, Cat, then licensees; (TRN,SMinus) before (VB,Cat) makes the entry inert *)
[(DP,Right);(KObj,Pos);(VB,Cat);(TRN,SMinus)]
(function z -> Lambda (PE, function yy ->
   Lambda (S, function s -> Conj (T (z,[s]), T ("patient",[s; yy])))))
transitive_words;;

(* D302: transvp_hnps's plural-object twin, marked as transvp_pl_trn is *)
let transvp_hnps_pl_trn = makelexcat
[(PP,Right);(DP,Right);(KObj,Pos);(VB,Cat);(TRN,SMinus)]
(function z -> Lambda (CF (S,TF), function pp -> Lambda (PE, function yy ->
   Lambda (S, function s -> Conj (Conj (T (z,[s]), T ("patient",[s; yy])), naiveapply pp s)))))
transitive_words;;

(* D380: `demand of DP DP', transvp_hnps with an of-phrase only demand selects; Of is an uninterpreted placeholder *)
let demand_of = List.concat_map (fun ty ->
  makelexcat [(DP,Right);(K,Pos);(OfDem,Cat)] (function _ -> Lambda (ty, function y -> y)) [("of","",["of"])]
  @ makelexcat [(OfDemR,Right);(DP,Right);(KObj,Pos);(VB,Cat)]
      (function z -> Lambda (ty, function y -> Lambda (E, function x ->
         Lambda (S, function s -> Conj (Conj (T (z,[s]), T ("patient",[s;x])), T ("Of",[s;y]))))))
      [("demand","demand",List.assoc "demand" Open_class.transitives)]) [E; PE]
  (* as pp_raise: `of' rises back over its case-shifted object *)
  @ makelexcat [(OfDem,CRight);(OfDemR,Cat)] (function _ -> Vcs ()) [("\\emp","",["(ofdem-raise)"])];;

(* D389: `deprive x of y', inform_root's shape with an of-phrase only deprive selects; Of is D380's placeholder *)
let deprive_of =
  List.concat_map (fun ty -> makelexcat [(DP,Right);(KObj,Pos);(OfDep,Cat);(OCT,Minus)]
    (function _ -> Lambda (ty, function y -> y)) [("of","",["of"])]) [E; PE]
  @ List.concat_map (fun (tx, ty) -> makelexcat [(DP,Right);(KObj,Pos);(OfDep,Right);(OCT,Pos);(VB,Cat)]
    (function z -> Lambda (tx, function x -> Lambda (ty, function y ->
       Lambda (S, function s -> Conj (Conj (T (z,[s]), T ("patient",[s;x])), T ("Of",[s;y]))))))
    [("deprive","deprive",List.assoc "deprive" Open_class.transitives)]) [(E,E); (E,PE); (PE,E); (PE,PE)]

(* D452: `deprive himself of y', deprive_of with transvp_refl's object, bound by the finite Voice *)
let deprive_refl = List.concat_map (fun (tx, ty) -> makelexcat [(RFL,Right);(KObj,Pos);(OfDep,Right);(OCT,Pos);(VB,Cat)]
  (function z -> Lambda (tx, function x -> Lambda (ty, function y ->
     Lambda (S, function s -> Conj (Conj (T (z,[s]), T ("patient",[s;x])), T ("Of",[s;y]))))))
  [("deprive","deprive",List.assoc "deprive" Open_class.transitives)]) [(E,E); (E,PE); (PE,E); (PE,PE)]

(* D330: transvp_prt's plural-object twin, marked as transvp_hnps_pl_trn is *)
let transvp_prt_pl_trn = makelexcat
[(PartP,Right);(DP,Right);(KObj,Pos);(VB,Cat);(TRN,SMinus)]
(function z -> Lambda (CF (S,TF), function prt -> if hard_prt prt then Uncomposed else Lambda (PE, function yy ->
   Lambda (S, function s -> Conj (Conj (T (z,[s]), T ("patient",[s; yy])), naiveapply prt s)))))
transitive_words;;

(* Object-oriented reciprocal: recip = the patient of ee, recoverable because the patient is severed; (TRN,SPos) restricts it to transitive objects *)
let vstar_recip_obj = makelexcat
[(CausP,CRight);(VB,MinusJoin);(VB,Join);(DP,Right);(KS,SPos);(RCP,SPos);(TRN,SPos);(LvP,Cat)]
(function z ->
  Lambda (PE, function xx ->
    Lambda (PS, function ee ->
      Conj (
        Identity (PV "recip",
          PIota ("yy", Ex (V "se", Conj (AtPlurPart (V "se", ee),
                                         T ("patient", [V "se"; PV "yy"]))))),
        Un (V "x",
          Bicond (AtPlurPart (V "x", xx),
            Ex (V "se", Conj (AtPlurPart (V "se", ee), T (z, [V "se"; V "x"])))))))))
[("\\emp","Agent",["(voice*-hm)";"(vstar-hm)"])];;

(* Participation counterpart, so a reciprocal clause keeps both Voice* readings *)
let vstar_w_recip = makelexcat
[(CausP,CRight);(VB,MinusJoin);(VB,Join);(DP,Right);(KS,SPos);(RCP,SPos);(LvP,Cat)]
(function z ->
  Lambda (PE, function xx ->
    Lambda (PS, function ee ->
      Conj (
        Identity (PV "recip", xx),
        Un (V "x",
          Impl (AtPlurPart (V "x", xx),
            Ex (V "se", Conj (AtPlurPart (V "se", ee), T (z, [V "se"; V "x"])))))))))
[("\\emp","Agent",["(voice*w-hm)";"(vstarw-hm)"])];;

let vstar_hm = makelexcat
[(CausP,CRight);(VB,MinusJoin);(VB,Join);(DP,Right);(LvP,Cat)]
(function z ->
  Lambda (PE, function xx ->
    Lambda (PS, function ee ->
      Un (V "x",
        Bicond (AtPlurPart (V "x", xx),
          Ex (V "se", Conj (AtPlurPart (V "se", ee), T (z, [V "se"; V "x"]))))))))
[("\\emp","Agent",["(voice*-hm)";"(vstar-hm)"])];;

let vstar_w_hm = makelexcat
[(CausP,CRight);(VB,MinusJoin);(VB,Join);(DP,Right);(LvP,Cat)]
(function z ->
  Lambda (PE, function xx ->
    Lambda (PS, function ee ->
      Un (V "x",
        Impl (AtPlurPart (V "x", xx),
          Ex (V "se", Conj (AtPlurPart (V "se", ee), T (z, [V "se"; V "x"]))))))))
[("\\emp","Agent",["(voice*w-hm)";"(vstarw-hm)"])];;

(* Clause-top quantifier-discharge head: an optional QT licensor projecting ST so it cannot reapply; vacuous, as move applies the owed quantifier meaning here *)
let q_top = makelexcat
[(VP,Right);(QT,SPos);(ST,Cat)]
(function _ -> Vcs ())
[("\\emp","",["(qtop)"])];;

(* Twin of every_nostore as a QT-mover scoping at the clause top; same semantics, so any reading difference comes from the landing site *)
let every_qtop = makelexcat
[(N,Right);(DP,Cat);(K,Minus);(QT,SMinus)]
(function z -> Lambda (CF (E,TF), function p ->
   let x = V (gensingular 1) in
   Lambda (CF (E,TF), function q -> D (All, x, apply p x, apply q x))))
[("all","",["every";"all";]);("each","",["(each)";"each";])];;

(* D400: `all birds', every_nostore's and every_qtop's universal over a plural noun's atoms *)
let all_npl = List.concat_map (fun qt -> makelexcat ([(Npl,Right);(DP,Cat);(K,Minus)] @ qt)
  (function _ -> Lambda (CF (E,TF), function p ->
     let x = V (gensingular 1) in
     Lambda (CF (E,TF), function q -> D (All, x, apply p x, apply q x))))
  [("all","",["all"])]) [[]; [(QT,SMinus)]]
(* D400: pronoun `each', every atom of a plurality the context supplies, left free as D286 leaves xother *)
let each_pro = makelexcat [(DP,Cat);(K,Minus)]
  (function _ -> Lambda (CF (E,TF), function q ->
     let x = V (gensingular 1) in D (All, x, AtPlurPart (x, PV "xxeach"), apply q x)))
  [("each","",["each"])]

(* Diesing 1992 (14) outer subject position: bare_pl with Gen for E and a (QT,SMinus) licensee; Gen does not evaluate, and no stage/individual split is drawn *)
let bare_pl_gen = makelexcat
[(Npl,Right);(DP,Cat);(K,Minus);(QT,SMinus)]
(function _ -> Lambda (CF (E,TF), function p ->
   let xx = genplural 1 in
   Lambda (CF (PE,TF), function q ->
     D (Gen, PV xx, Un (V "x", Impl (AtPlurPart (V "x", PV xx), apply p (V "x"))),
        apply q (PV xx)))))
[("\\emp","",["(bare-pl-gen)"])];;

(* Overt maximalisers: all and alone project DPmax, which only the resolved Voice* selects; lacking (K,Minus), they strand after the subject *)
let max_all = makelexcat
[(DP,Right);(DPmax,Cat)]
(function z -> Vcs ())
[("all","",["all"]);];;

(* Unfloated `all the students' (Winter (1a)): a caseless plural definite only max_all_unfloated selects, since a DP with (K,Minus) always moves and strands `all' *)
let the_ref_pl_bare = makelexcat
[(Npl,Right);(DPbare,Cat)]
(function z -> Lambda (CF (E,TF), function p ->
   let xx = genplural 1 in
   PIota (xx, Un (V "x", Bicond (AtPlurPart (V "x", PV xx), apply p (V "x"))))))
[("the","",["the";"the-pl";"thepl";"these";"those"]);];;

let max_all_unfloated = makelexcat
[(DPbare,Right);(DPmax,Cat);(K,Minus)]
(function z -> Vcs ())
[("all","",["all"]);];;

let max_alone = makelexcat
[(DP,Right);(DPmax,Cat)]
(function z -> Vcs ())
[("alone","",["alone"]);];;

(* The resolved Voice* selecting DPmax is derived for every verb class by resolved_twins *)

(* D8's controller at plural type: the agents of the events that jointly cause s, by description *)
let agents_of_pl s = let xx = genplural 1 in
  PIota (xx, Ex (PV "ss_ctl", Conj (T ("cause", [PV "ss_ctl"; s]),
    Un (V "x", Bicond (AtPlurPart (V "x", PV xx),
      Ex (V "se", Conj (AtPlurPart (V "se", PV "ss_ctl"), T ("Agent", [V "se"; V "x"]))))))))

(* Voice*'s clause: xx are the agents of the parts of ss *)
let star_agents ss xx = Un (V "x", Bicond (AtPlurPart (V "x", xx), Ex (V "se", Conj (AtPlurPart (V "se", ss), T ("Agent", [V "se"; V "x"])))))
let is_agent_of s e = match e with
  | Iota (x, Ex (V "s_ctl", Conj (T ("cause", [Sing (V "s_ctl"); s']), T ("Agent", [V "s_ctl"; V x'])))) -> s' = s && x' = x
  | _ -> false
(* D493: lf with its controller, the terms is_c finds, read as the plurality xx (): Voice*'s clause on an event it is the Agent of, each of them the Holder of a state *)
let rec spread is_c xx lf =
  if not (any_node is_c lf) then lf else
  let set x = map_bottom_up (fun e -> if is_c e then x else e) in
  let role r u = function T (r', [u'; c]) -> r' = r && u' = u && is_c c | _ -> false in
  let here e = match e with
    | Ex ((V n as u), b) when any_node (role "Agent" u) b ->
        let uu = PV (if String.contains n '{' then genplurevent 1 else "s" ^ n) and xx = xx () in
        if any_node (fun l -> l = Sing u) b then
          (* an infinitive's own Voice event, which causes its verb's *)
          let b = set xx (map_bottom_up (fun l -> if role "Agent" u l then star_agents uu xx else if l = Sing u then uu else l) b) in
          Ex (uu, plural_caused uu b)
        else
          let strip = map_bottom_up (function Conj (a, b) when role "Agent" u b -> a | Conj (a, b) when role "Agent" u a -> b | l -> l) in
          Ex (uu, Ex (u, Conj (Conj (star_agents uu xx, set xx (strip b)), T ("cause", [uu; u]))))
    | _ -> e in
  (* first, so that whatever each holder's state says of its holder is said of that one *)
  let holder e = match e with
    | Ex ((V _ as u), b) when any_node (role "Holder" u) b ->
        let x = V (gensingular 1) in Un (x, Impl (AtPlurPart (x, xx ()), Ex (u, set x b)))
    | _ -> e in
  let lf = map_bottom_up here (map_bottom_up holder lf) in
  if any_node is_c lf then set (xx ()) lf else lf
(* an adjunct of s, which a sum causes: its controller is agents_of_pl s *)
and plural_ctl s lf = spread (is_agent_of s) (fun () -> agents_of_pl s) lf
(* the same for every event the sum ss causes in lf *)
and plural_caused ss lf =
  let vs = ref [] in
  ignore (map_bottom_up (function T ("cause", [c; v]) as l when c = ss -> (if not (List.mem v !vs) then vs := v :: !vs); l | l -> l) lf);
  List.fold_left (fun lf v -> plural_ctl v lf) lf !vs
(* a plural Voice's event: a coordinator's placeholder is not yet filled, and voice_std_dp's rule sum has a singular agent *)
let is_sum = function PV n -> not (List.mem n ["ssco"; "ss_rule"]) | _ -> false

(* D493: above a plural Voice, surface_subject's agent_of is resolved as Caus resolves an adjunct's inside the VP *)
let front_ctl ee s body adj =
  let star = function
    | Un (_, (Bicond (AtPlurPart _, Ex (_, Conj (AtPlurPart (_, ee'), T ("Agent", _)))) | Impl (AtPlurPart _, Ex (_, Conj (AtPlurPart (_, ee'), T ("Agent", _)))))) -> ee' = ee
    | _ -> false in
  if is_sum ee && any_node star body then plural_ctl s adj else adj

(* Caus: lam P lam ee lam e'. P(e') & cause(ee, e'); a separate CausP is a non-English setting (Pylkkanen) that the semantics requires *)
let caus = makelexcat
(* (VB,CRight): V raises to Caus, then Caus+V to Voice; with plain selection the null Caus leaves the verb right of its object *)
[(VB,CRight);(CausP,Cat)]
(function z -> Lambda (CF (S,TF), function p ->
   Lambda (PS, function ee -> Lambda (S, function e' ->
     Conj ((if is_sum ee then plural_ctl e' (naiveapply p e') else naiveapply p e'), T ("cause", [ee; e']))))))
[("\\emp","cause",["(caus)";"(cause)"])];;

(* One preposition list for the verbal, predicative and adnominal entries, so they cannot drift *)
let prep_rows =
(* Prepositions past the first five are placeholders: locatives are interpreted, the others (as, for) compose uninterpreted *)
[("In","In",["in";]);("On","On",["on";]);("Through","Through",["through";]);("To","To",["to";"unto"]);
 ("With","With",["with";]);
 ("As","As",["as";]);("For","For",["for";]);("By","By",["by";]);("At","At",["at";]);
 ("From","From",["from";]);
 (* D246: `via', on `through's placeholder *)
 ("Via","Via",["via";]);
  (* Same placeholder treatment (D54): locatives fit, the rest compose uninterpreted *)
  ("Into","Into",["into";]);("Upon","Upon",["upon";]);("Over","Over",["over";]);("Under","Under",["under";]);
  ("Among","Among",["among";]);("After","After",["after";]);("Before","Before",["before";]);
  ("About","About",["about";]);("Without","Without",["without";]);
  (* `like' is comparative, not locative: it composes on the placeholder and is not interpreted *)
  ("Against","Against",["against";]);("Like","Like",["like";]);("Near","Near",["near";]);("Along","Along",["along";]);
  ("Towards","Towards",["towards";"toward"]);("Beside","Beside",["beside";]);("Behind","Behind",["behind";]);
  ("Across","Across",["across";]);("Beyond","Beyond",["beyond";]);("Within","Within",["within";]);
  ("Beneath","Beneath",["beneath";]);("Around","Around",["around";]);("Onto","Onto",["onto";]);
  ("Between","Between",["between";])];;

(* A preposition is an event predicate, lam y lam e. P(e, y), attached by predicate modification; cat is P for verbal and PA for predicative use *)
let prep_at_cat cat ty = makelexcat
[(DP,Right);(K,Pos);(cat,Cat)]
(function z -> Lambda (ty, function y -> Lambda (S, function e -> T (z,[e;y]))))
prep_rows;;

let prep_at ty = prep_at_cat P ty;;
let prep_v    = prep_at E;;
let prep_v_pl = prep_at PE;;

(* Predicative preposition: same words and denotation, projecting PA, which apred_raise lifts to APred for the copula *)
let prep_pred    = prep_at_cat PA E;;
let prep_pred_pl = prep_at_cat PA PE;;

(* Raises the preposition over its case-shifted object and projects APred, parallel to pp_raise; without it no item completes *)
let apred_raise = makelexcat
[(PA,CRight);(APred,Cat)]
(function z -> Vcs ())
[("\\emp","",["(apred-raise)"])];;

(* Stage-level twin of apred_raise, projecting APredSL, which carries Diesing (14)'s inner position onto the stative spine (see APredSL in lib/tess.ml) *)
let apred_raise_sl = makelexcat
[(PA,CRight);(APredSL,Cat)]
(function z -> Vcs ())
[("\\emp","",["(apred-raise-sl)"])];;

let prep_v_recip = makelexcat
[(RDP,Right);(K,Pos);(P,Cat)]
(function z -> Lambda (PE, function y -> Lambda (S, function e -> RECIP (y, Name z))))
[("In","In",["in";]);("On","On",["on";]);("Through","Through",["through";]);("To","To",["to";]);
 ("With","With",["with";])];;

(* a reflexive PP object, `said to himself': prep_at with RFL for DP; Voice binds it as it binds a reflexive direct object *)
let prep_v_refl = makelexcat [(RFL,Right);(K,Pos);(P,Cat)]
  (function z -> Lambda (E, function y -> Lambda (S, function e -> T (z,[e;y])))) prep_rows
(* D241: `by itself', sole agency over the event's causes: every agent of every cause of e is the reflexive's antecedent (Schaefer's `without outside force', no other agent) *)
let by_self = makelexcat [(RFL,Right);(K,Pos);(P,Cat)]
  (function _ -> Lambda (E, function y -> Lambda (S, function e ->
     let ss = PV "ss_by" and ag = V "s_by" and z = V "x_by" in
     Un (ss, Un (ag, Un (z, Impl (Conj (T ("cause", [ss; e]), Conj (AtPlurPart (ag, ss), T ("Agent", [ag; z]))), Identity (z, y))))))))
  [("by","",["by"])]
let prep_v_refl_pl = makelexcat [(RFL,Right);(K,Pos);(P,Cat)]
  (function z -> Lambda (PE, function y -> Lambda (S, function e -> T (z,[e;y])))) prep_rows

(* Raises the preposition over its case-shifted object and projects PP, parallel to the adnominal [(P,CRight);(Lp,Cat)] *)
let pp_raise = makelexcat
[(P,CRight);(PP,Cat)]
(function z -> Vcs ())
[("\\emp","",["(pp-raise)"])];;

(* Manner adverbs: predicates of the event *)
let adv_manner = makelexcat
[(AdvP,Cat)]
(function z -> Lambda (S, function e -> T (z,[e])))
([("quickly","quick",["quickly"]);("slowly","slow",["slowly"]);("suddenly","sudden",["suddenly"]);
 ("angrily","angry",["angrily"]);("happily","happy",["happily"]);("easily","easy",["easily"]);
 ("earnestly","earnest",["earnestly"]);("piteously","piteous",["piteously"]);
 (* `thus' is the anaphoric manner adverb, "in this way"; what it points back to is not modelled *)
 ("thus","thus",["thus"]);("together","together",["together"]);
 (* D277: uninterpreted event predicates: again's repetition presupposition, far's distance and aloft's height are not modelled *)
 ("again","Again",["again"]);("far","Far",["far"]);("aloft","Aloft",["aloft"]);
 (* D396: early and late as event predicates, at the manner adverbs' sites, where a following PP still attaches to the verb *)
 ("early","Early",["early"]);("late","Late",["late"])] @ Open_class.manner_rows);;

(* D379: `full well', `first', `first of all' as uninterpreted event predicates; first's earliness is not modelled *)
let adv_listed =
  makelexcat [(WellF,Cat)] (function z -> Name z) [("well","well",["well"])]
  @ makelexcat [(WellF,Right);(AdvP,Cat)] (function _ -> Lambda (E, function _ -> Lambda (S, function e -> T ("FullWell", [e]))))
      [("full","",["full"])]
  @ makelexcat [(AdvP,Cat)] (function _ -> Lambda (S, function e -> T ("First", [e]))) [("first","",["first"])]
  @ makelexcat [(FoaAll,Cat)] (function z -> Name z) [("all","all",["all"])]
  @ makelexcat [(FoaAll,Right);(FoaOf,Cat)] (function _ -> Lambda (E, function x -> x)) [("of","",["of"])]
  @ makelexcat [(FoaOf,Right);(AdvP,Cat)] (function _ -> Lambda (E, function _ -> Lambda (S, function e -> T ("First", [e]))))
      [("first","",["first"])];;

(* temporal adverbs, one list for both sites: the event's runtime placed against `ithen', a contextual time, or the utterance *)
let temporal_adverbs =
  [ ("then", (fun i -> T ("SubInt", [i; V "ithen"])));
    ("now", (fun i -> T ("SubInt", [i; Now])));
    (* anchored to `ithen', not `now': with a past tense Prec(now,i) contradicts Prec(i,now) *)
    ("presently", (fun i -> T ("Prec", [V "ithen"; i])));
    ("soon", (fun i -> T ("Prec", [V "ithen"; i])));
    ("afterwards", (fun i -> T ("Prec", [V "ithen"; i])));
    (* D136: `once', at some past time; the numeral's `once' (one time) is not modelled *)
    ("once", (fun i -> T ("Prec", [i; Now])));
    (* D140: after the contextual time, as `soon'; the shortness of the wait is not modelled *)
    ("immediately", (fun i -> T ("Prec", [V "ithen"; i])));
    ("shortly", (fun i -> T ("Prec", [V "ithen"; i])));
    (* D177: within the day after the utterance's; the model fixes which intervals those are *)
    ("tomorrow", (fun i -> T ("Tomorrow", [i]))) ]

(* D271: frame adverbials are conditions on a runtime; frame_adjoin applies them to the agent's event *)
let adv_temporal =
  List.concat_map (fun (word, rel) ->
    makelexcat [(AdvF,Cat)] (function _ -> Lambda (I, function i -> rel i)) [(word, "", [word])])
    temporal_adverbs

(* a fixed bound name, not a gensym: identical meanings then merge in the chart *)
let locate_runtime adv ev = let i = V "i_adv" in Ex (i, Conj (T ("Tau", [ev; i]), naiveapply adv i))

(* D271 (Martin 2018): the frame dates the clause's first eventuality, the one its subject is agent of, not the result *)
let rec frame_at t adv q = match t with
  | CF ((E | PE) as a, rest) -> Lambda (a, function x -> frame_at rest adv (naiveapply q x))
  | CF (te, CF (S, TF)) ->
      Lambda (te, function ee -> Lambda (S, function s -> Conj (naiveapply (naiveapply q ee) s, locate_runtime adv ee)))
  | CF (te, TF) -> Lambda (te, function ss -> Conj (naiveapply q ss, locate_runtime adv ss))
  | _ -> Uncomposed

(* D271: one adjoiner per clause shape, since merge composes only on an exact type; after Voice and below tense, so an infinitive keeps its own site; at CausPg, under D201's and D250's heads, so an entry's frame dates the act it holds, not the entry; SLvP has no site, so existentials keep D177's *)
let frame_adjoin =
  List.concat_map (fun c -> List.concat_map (fun t ->
    makelexcat [(AdvF,Right);(c,Right);(c,Cat)]
      (function _ -> Lambda (CF (I,TF), function adv -> Lambda (t, function q -> frame_at t adv q)))
      [("\\emp","",["(frame-adjoin)"])]
    @ makelexcat [(c,Right);(AdvF,Right);(c,Cat)]
      (function _ -> Lambda (t, function q -> Lambda (CF (I,TF), function adv -> frame_at t adv q)))
      [("\\emp","",["(frame-adjoin-pre)"])]) tns_shapes)
    [LvP; SLvPv; CausPg]

(* D275: true if the formula states a patient of event s outside any lambda; the transitive verbs' severed internal argument *)
let rec has_patient s f = match f with
  | T ("patient", s' :: _) -> s' = s
  | Conj (a, b) | Disj (a, b) | Impl (a, b) | Bicond (a, b) -> has_patient s a || has_patient s b
  | Ex (_, b) | Un (_, b) | R (_, b) | Neg b | SClose b | EClose b -> has_patient s b
  | RestrEx (_, a, b) | Rex (_, a, b) | Run (_, a, b) -> has_patient s a || has_patient s b
  | D (_, _, a, b) | Com (_, _, a, b) | Num (_, _, a, b) -> has_patient s a || has_patient s b
  | _ -> false

(* D275: a manner adverb at Voice predicates the agent's act, for a clause whose result has a patient only, since on an intransitive it adds a reading no model separates *)
let rec manner_at t adv q = match t with
  | CF ((E | PE) as a, rest) -> Lambda (a, function x -> manner_at rest adv (naiveapply q x))
  | CF (te, CF (S, TF)) ->
      Lambda (te, function ee -> Lambda (S, function s -> let body = naiveapply (naiveapply q ee) s in
        if has_patient s body then Conj (body, naiveapply adv ee) else Uncomposed))
  | _ -> Uncomposed

let manner_voice =
  List.concat_map (fun t ->
    makelexcat [(AdvP,Right);(LvP,Right);(LvP,Cat)]
      (function _ -> Lambda (CF (S,TF), function adv -> Lambda (t, function q -> manner_at t adv q)))
      [("\\emp","",["(manner-voice)"])]
    @ makelexcat [(LvP,Right);(AdvP,Right);(LvP,Cat)]
      (function _ -> Lambda (t, function q -> Lambda (CF (S,TF), function adv -> manner_at t adv q)))
      [("\\emp","",["(manner-voice-pre)"])]) tns_shapes

(* Directional particles as event predicates, post-verbal only; an idiom (`gave up') gets the literal reading *)
let adv_particle = makelexcat
[(PartP,Cat)]
(function z -> Lambda (S, function e -> T (z,[e])))
[("away","away",["away"]);("down","down",["down"]);("up","up",["up"]);("out","out",["out"]);
 ("off","off",["off"]);("back","back",["back"]);("forward","forward",["forward"]);("aside","aside",["aside"]);
 ("home","home",["home"]);("along","along",["along"]);
 ("about","about",["about"]);("round","round",["round"]);("around","around",["around"]);
 ("within","within",["within"]); ("forth","forth",["forth"]);
 (* D509: `bit me hard', after the verb only, with the predicate `hard pressed' has *)
 ("hard","hard",["hard"])];;

(* VB only, not PP: a PP also adjoins to nouns, so adverbs as PPs would build `the boys quickly' *)
let adv_adjoin = makelexcat
[(AdvP,Right);(VB,Right);(VB,Cat)]
(function z -> Lambda (CF (S,TF), function adv ->
   Lambda (CF (S,TF), function q ->
     Lambda (S, function e -> Conj (naiveapply q e, naiveapply adv e)))))
[("\\emp","",["(adv-adjoin)"])];;

(* D279: a post-adjectival site for AdvSt only, a predicate of each held state: `angry again', `why were your feet slow' *)
let adv_state = makelexcat [(AdvSt,Cat)] (function z -> Lambda (S, function e -> T (z,[e]))) [("again","Again",["again"])]
(* D281: degree adverbs a state takes, with the manner entries' predicate names *)
@ makelexcat [(AdvSt,Cat)] (function z -> Lambda (S, function e -> T (z,[e])))
  [("greatly","great",["greatly"]); ("truly","true",["truly"]); ("entirely","entire",["entirely"]);
   ("slightly","slight",["slightly"]); ("sorely","sore",["sorely"]); ("terribly","terrible",["terribly"]);
   (* D391: on an adjectival passive, `suddenly alarmed' *)
   ("suddenly","sudden",["suddenly"])]
(* D391: `all of a sudden', the same state predicate over four words *)
@ makelexcat [(SudW,Cat)] (function z -> Name z) [("sudden","sudden",["sudden"])]
@ makelexcat [(SudW,Right);(SudA,Cat)] (function _ -> Lambda (E, function x -> x)) [("a","",["a"])]
@ makelexcat [(SudA,Right);(SudOf,Cat)] (function _ -> Lambda (E, function x -> x)) [("of","",["of"])]
@ makelexcat [(SudOf,Right);(AdvSt,Cat)] (function _ -> Lambda (E, function _ -> Lambda (S, function e -> T ("sudden",[e])))) [("all","",["all"])];;
let adv_adjoin_ap = List.concat_map (fun c -> makelexcat
[(AdvSt,Right);(c,Right);(c,Cat)]
(function z -> Lambda (CF (S,TF), function adv ->
   Lambda (CF (S,TF), function q ->
     Lambda (S, function e -> Conj (naiveapply q e, naiveapply adv e)))))
[("\\emp","",["(adv-adjoin-ap)"])]) [APred; APredSL];;

(* D281: the pre-adjectival twin, as adv_adjoin_pre is of adv_adjoin, also AdvSt only: `greatly agitated' *)
let adv_adjoin_ap_pre = List.concat_map (fun c -> makelexcat
[(c,Right);(AdvSt,Right);(c,Cat)]
(function z -> Lambda (CF (S,TF), function q ->
   Lambda (CF (S,TF), function adv ->
     Lambda (S, function e -> Conj (naiveapply q e, naiveapply adv e)))))
[("\\emp","",["(adv-adjoin-ap-pre)"])]) [APred; APredSL];;

(* D391: `by nature' between the copula and its complement: the null head takes StatP by head movement, so the copula rises past the PP *)
let cop_pp =
  makelexcat [(ByCop,Cat)] (function z -> Lambda (E, function x -> T (z,[x]))) [("nature","nature",["nature"]); ("turns","turns",["turns"])]
  @ makelexcat [(ByCop,Right);(CopAdv,Cat)]
      (function z -> Lambda (CF (E,TF), function n -> Lambda (S, function e ->
         let y = gensingular 1 in Ex (V y, Conj (naiveapply n (V y), T (z,[e; V y])))))) [("by","By",["by"])]
  @ makelexcat [(StatP,CRight);(CopAdv,Right);(StatP,Cat)]
      (function _ -> Lambda (CF (PS, CF (S,TF)), function q -> Lambda (CF (S,TF), function a ->
         Lambda (PS, function ss -> Lambda (S, function s -> Conj (naiveapply (naiveapply q ss) s, naiveapply a s))))))
      [("\\emp","",["(cop-pp)"])]

(* Particles attach after the verb only; sharing AdvP would let `*the boys away ran' through the pre-verbal site *)
let part_adjoin = makelexcat
[(PartP,Right);(VB,Right);(VB,Cat)]
(function z -> Lambda (CF (S,TF), function adv ->
   Lambda (CF (S,TF), function q -> if hard_misfit adv q then Uncomposed else
     Lambda (S, function e -> Conj (naiveapply q e, naiveapply adv e)))))
[("\\emp","",["(part-adjoin)"])];;

(* Pre-verbal site: VB is selected first, so the adverb is the specifier and linearises before it *)
let adv_adjoin_pre = makelexcat
[(VB,Right);(AdvP,Right);(VB,Cat)]
(function z -> Lambda (CF (S,TF), function q ->
   Lambda (CF (S,TF), function adv ->
     Lambda (S, function e -> Conj (naiveapply q e, naiveapply adv e)))))
[("\\emp","",["(adv-adjoin-pre)"])];;

let pp_adjoin = makelexcat
(* Null adjunction head, lam Q lam P lam e. Q(e) & P(e); the PP is selected first because a derived head's next argument is a specifier, linearised left *)
[(PP,Right);(VB,Right);(VB,Cat)]
(function z -> Lambda (CF (S,TF), function pp ->
   Lambda (CF (S,TF), function q ->
     Lambda (S, function e -> Conj (naiveapply q e, naiveapply pp e)))))
[("\\emp","",["(adjoin)";"(pp)"])];;

(* `every' without (Q,SMinus): the store does not fire on a determiner with case, so this scopes by the recognizer's mover mechanism; the storing entry stays for the annotated path *)
let every_nostore = makelexcat
[(N,Right);(DP,Cat);(K,Minus)]
(function z -> Lambda (CF (E,TF), function p ->
   let x = V (gensingular 1) in
   Lambda (CF (E,TF), function q -> D (All, x, apply p x, apply q x))))
(* Both word lists of the storing `all' entry, so `each' composes too *)
[("all","",["every";"all";]);("each","",["(each)";"each";])];;


(* `a' without (Q,SMinus), as every_nostore; `one' as a determiner is the at-least-one indefinite (`one of' is one_part, `one day' is D127) *)
let a_nostore = makelexcat
[(N,Right);(DP,Cat);(K,Minus)]
(function z -> Lambda (CF (E,TF), function p ->
   let x = V (gensingular 1) in
   Lambda (CF (E,TF), function q -> D (Some, x, apply p x, apply q x))))
[("a","",["a";"an";"one"]);];;

(* Partitive: `of' takes a plural definite and yields its atoms; `one' quantifies over them as `a' does *)
let of_part = makelexcat
[(DP,Right);(KObj,Pos);(OfPart,Cat)]
(function _ -> Lambda (PE, function yy -> Lambda (E, function x -> AtPlurPart (x, yy))))
[("of","",["of"])];;

let one_part = makelexcat
[(OfPart,Right);(DP,Cat);(K,Minus)]
(function _ -> Lambda (CF (E,TF), function p ->
   let x = V (gensingular 1) in
   Lambda (CF (E,TF), function q -> D (Some, x, apply p x, apply q x))))
[("one","",["one"])];;

(* `some' without (Q,SMinus), as every_nostore: the store fires on no determiner here, since all carry case *)
let some_nostore = makelexcat
[(N,Right);(DP,Cat);(K,Minus)]
(function z -> Lambda (CF (E,TF), function p ->
   let x = V (gensingular 1) in
   Lambda (CF (E,TF), function q -> D (Some, x, apply p x, apply q x))))
[("some","",["some";"(some)"]);];;

(* Plural `some': bare_pl's existential over an overt word, projecting DP because `some' is not stage-level-only *)
let some_pl = makelexcat
[(Npl,Right);(DP,Cat);(K,Minus)]
(function _ -> Lambda (CF (E,TF), function p ->
   let xx = genplural 1 in
   Lambda (CF (PE,TF), function q ->
     Ex (PV xx, Conj (Un (V "x", Impl (AtPlurPart (V "x", PV xx), apply p (V "x"))),
                      apply q (PV xx))))))
[("some","",["some"])];;

(* Link's D on the definite: the plural clause holds of each atom of the-pl as a singleton; KS makes it subject-only and lets collective items refuse it *)
let the_dist = makelexcat
[(Npl,Right);(DP,Cat);(KS,Minus)]
(function _ -> Lambda (CF (E,TF), function p ->
   let xx = genplural 1 and x = V (gensingular 1) in
   let the_pl = PIota (xx, Un (V "x", Bicond (AtPlurPart (V "x", PV xx), apply p (V "x")))) in
   Lambda (CF (PE,TF), function q -> D (All, x, AtPlurPart (x, the_pl), apply q (Sing x)))))
[("the","",["the";"the-pl";"thepl";"these";"those"]);];;

(* `no' is subject-only via KS: an object's events are bound above it, which would put the Neg under them *)
let no_sg = makelexcat
[(N,Right);(DP,Cat);(KS,Minus)]
(function _ -> Lambda (CF (E,TF), function p ->
   let x = V (gensingular 1) in
   Lambda (CF (E,TF), function q ->
     Neg (D (Some, x, apply p x, existential_closure_top (apply q x))))))
[("no","",["no"])];;

let no_pl = makelexcat
[(Npl,Right);(DP,Cat);(KS,Minus)]
(function _ -> Lambda (CF (E,TF), function p ->
   let xx = genplural 1 in
   Lambda (CF (PE,TF), function q ->
     Neg (Ex (PV xx, Conj (Un (V "x", Impl (AtPlurPart (V "x", PV xx), apply p (V "x"))),
                           existential_closure_top (apply q (PV xx))))))))
[("no","",["no"])];;



(* D285: vague cardinals, an existential plural with a threshold predicate the model sets *)
let many_pl = makelexcat
[(Npl,Right);(DP,Cat);(K,Minus)]
(function z -> Lambda (CF (E,TF), function p ->
   let xx = genplural 1 in
   Lambda (CF (PE,TF), function q ->
     Ex (PV xx, Conj (Conj (Un (V "x", Impl (AtPlurPart (V "x", PV xx), apply p (V "x"))), T (z, [PV xx])),
                      apply q (PV xx))))))
[("many","Many",["many"]); ("several","Several",["several"])];;

(* D285: bare `few' bounds from above: no plurality of N that q holds of is more than few; subject-only via KS, as no_pl *)
let few_pl = makelexcat
[(Npl,Right);(DP,Cat);(KS,Minus)]
(function _ -> Lambda (CF (E,TF), function p ->
   let xx = genplural 1 in
   Lambda (CF (PE,TF), function q ->
     Neg (Ex (PV xx, Conj (Conj (Un (V "x", Impl (AtPlurPart (V "x", PV xx), apply p (V "x"))), Neg (T ("Few", [PV xx]))),
                           existential_closure_top (apply q (PV xx))))))))
[("few","",["few"])];;

(* D285: `a few' is existential; `few' marks the noun and `a' takes it *)
let few_adn = makelexcat
[(Npl,Right);(NplFew,Cat)]
(function _ -> Lambda (CF (E,TF), function p -> p))
[("few","",["few"])];;

let a_few = makelexcat
[(NplFew,Right);(DP,Cat);(K,Minus)]
(function _ -> Lambda (CF (E,TF), function p ->
   let xx = genplural 1 in
   Lambda (CF (PE,TF), function q ->
     Ex (PV xx, Conj (Conj (Un (V "x", Impl (AtPlurPart (V "x", PV xx), apply p (V "x"))), T ("Few", [PV xx])),
                      apply q (PV xx))))))
[("a","",["a"])];;

(* D285: `both N' is the_dist over the plurality of N, defined only if it has exactly two atoms *)
let both_dist = makelexcat
[(Npl,Right);(DP,Cat);(KS,Minus)]
(function _ -> Lambda (CF (E,TF), function p ->
   let xx = genplural 1 and yy = genplural 2 and x = V (gensingular 1) in
   let two = PIota (xx, Conj (Un (V "x", Bicond (AtPlurPart (V "x", PV xx), apply p (V "x"))),
                              Num (2, PV yy, Identity (PV yy, PV xx), Identity (PV yy, PV xx)))) in
   Lambda (CF (PE,TF), function q -> D (All, x, AtPlurPart (x, two), apply q (Sing x)))))
[("both","",["both"])];;

(* D286: `other' relates x to a free antecedent xother, Other(x, xother), the contextual alternative the model fixes *)
let other_body = function _ -> Lambda (E, function x -> T ("Other", [x; V "xother"]))
let other_adj = makelexcat [(N,Right);(NP,MinusJoin);(NP,Join);(N,Cat)] other_body [("other","",["other"])]
  @ makelexcat [(Npl,Right);(NP,MinusJoin);(NP,Join);(Npl,Cat)] other_body [("other","",["other"])]
  @ makelexcat [(Npl,Cat)] other_body [("others","",["others"])];;

(* D286: `another N' is `a' over `other N' in one word *)
let another_d = makelexcat
[(N,Right);(DP,Cat);(K,Minus)]
(function _ -> Lambda (CF (E,TF), function p ->
   let x = V (gensingular 1) in
   Lambda (CF (E,TF), function q -> D (Some, x, Conj (apply p x, T ("Other", [x; V "xother"])), apply q x))))
[("another","",["another"])];;

(* D286: the two-word reciprocals `each other' and `one another', each_other's meaning on the first word *)
let recip_two = makelexcat [(OtherR,Right);(RDP,Cat);(K,Minus);(KS,SMinus);(RCP,SMinus)]
  (function _ -> Lambda (E, function _ -> PV "recip")) [("each","",["each"])]
  @ makelexcat [(OtherR,Cat)] (function z -> Name z) [("other","other",["other"])]
  @ makelexcat [(AnotherR,Right);(RDP,Cat);(K,Minus);(KS,SMinus);(RCP,SMinus)]
  (function _ -> Lambda (E, function _ -> PV "recip")) [("one","",["one"])]
  @ makelexcat [(AnotherR,Cat)] (function z -> Name z) [("another","another",["another"])];;

(* D286: `the other' with no noun, the definite over Other, taking the reciprocal's `other' so `each' cannot quantify over it; D420: a member of the contextual pair xxtwo *)
let the_other = makelexcat [(OtherR,Right);(DP,Cat);(K,Minus)]
  (function _ -> Lambda (E, function _ -> let x = gensingular 1 in
     Iota (x, Conj (AtPlurPart (V x, PV "xxtwo"), T ("Other", [V x; V "xother"])))))
  [("the","",["the"])];;

(* D420: pronoun `one', some member of the contextual pair xxtwo, left free as D400 leaves xxeach; subject-only (KS), as an object it took `from one of his schoolfellows' apart *)
let one_pro = makelexcat [(DP,Cat);(KS,Minus)]
  (function _ -> Lambda (CF (E,TF), function q ->
     let x = V (gensingular 1) in D (Some, x, AtPlurPart (x, PV "xxtwo"), apply q x)))
  [("one","",["one"])]
(* D420: `the one', the member of the pair that `the other' is other than, xother; `the two', the pair itself, of exactly two atoms *)
let the_one_two = makelexcat [(OneT,Cat)] (function z -> Name z) [("one","one",["one"])]
  @ makelexcat [(OneT,Right);(DP,Cat);(K,Minus)]
  (function _ -> Lambda (E, function _ -> let x = gensingular 1 in
     Iota (x, Conj (AtPlurPart (V x, PV "xxtwo"), Identity (V x, V "xother")))))
  [("the","",["the"])]
  @ makelexcat [(TwoT,Cat)] (function z -> Name z) [("two","two",["two"])]
  @ makelexcat [(TwoT,Right);(DP,Cat);(K,Minus)]
  (function _ -> Lambda (E, function _ -> let xx = genplural 1 and yy = genplural 2 in
     PIota (xx, Conj (Identity (PV xx, PV "xxtwo"), Num (2, PV yy, Identity (PV yy, PV xx), Identity (PV yy, PV xx))))))
  [("the","",["the"])];;

(* D419: bare `man' and `mankind', the kind individual as a referential DP (Carlson's kind reading), only these two words *)
let man_kind = makelexcat [(DP,Cat);(K,Minus)] (function z -> Name z) [("mankind","mankind",["man";"mankind"])];;

(* D287: `same' identifies x with a free antecedent xsame; `the same N' is the definite over it *)
let same_adj = makelexcat [(N,Right);(NP,MinusJoin);(NP,Join);(N,Cat)]
  (function _ -> Lambda (E, function x -> Identity (x, V "xsame"))) [("same","",["same"])];;

(* D287: `such a N', `a N' of the contextually given sort, Such(x), which the model fixes *)
let such_a = makelexcat [(N,Right);(SuchN,Cat)] (function _ -> Lambda (CF (E,TF), function p -> p)) [("a","",["a";"an"])]
  @ makelexcat [(SuchN,Right);(DP,Cat);(K,Minus)]
  (function _ -> Lambda (CF (E,TF), function p ->
     let x = V (gensingular 1) in
     Lambda (CF (E,TF), function q -> D (Some, x, Conj (apply p x, T ("Such", [x])), apply q x))))
  [("such","",["such"])];;

(* object `no' takes the QT trace to the clause top, above the events; KObj as its case licensee keeps it off subjects *)
let no_obj = makelexcat
[(N,Right);(DP,Cat);(KObj,Minus);(QT,SMinus)]
(function _ -> Lambda (CF (E,TF), function p ->
   let x = V (gensingular 1) in
   Lambda (CF (E,TF), function q ->
     Neg (D (Some, x, apply p x, existential_closure_top (apply q x))))))
[("no","",["no"])];;

let no_obj_pl = makelexcat
[(Npl,Right);(DP,Cat);(KObj,Minus);(QT,SMinus)]
(function _ -> Lambda (CF (E,TF), function p ->
   let xx = genplural 1 in
   Lambda (CF (PE,TF), function q ->
     Neg (Ex (PV xx, Conj (Un (V "x", Impl (AtPlurPart (V "x", PV xx), apply p (V "x"))),
                           existential_closure_top (apply q (PV xx))))))))
[("no","",["no"])];;

(* D348: a twin of each entry whose KObj/KObj2 checks a subject or a re-projected DP, checking KNom instead and projecting KNom for K *)
let nom_twins (es : Lxcn.t list) = es @ List.map (fun (e : Lxcn.t) -> let (w, fs) = e.Lxcn.syntactic_cat in
  { e with Lxcn.syntactic_cat = (w, List.map (fun f -> match f with
      | (KObj,Pos) -> (KNom,Pos) | (KObj2,Pos) -> (KNom2,Pos) | (K,Minus) -> (KNom,Minus) | f -> f) fs) }) es

(* D226: Rooth's DP-adjoined `only': nothing else satisfies the scope, and the prejacent is presupposed; it checks its complement's case in place, as a preposition does *)
let only_dp = nom_twins (makelexcat
  ~presup:(function _ -> Lambda (E, function x -> Lambda (CF (E,TF), function p -> naiveapply p x)))
[(DP,Right);(KObj2,Pos);(DP,Cat);(K,Minus)]
(function _ -> Lambda (E, function x -> Lambda (CF (E,TF), function p ->
   let y = V (gensingular 1) in Un (y, Impl (naiveapply p y, Identity (y, x))))))
[("only","only",["only"])]);;

(* The twin that scopes at the clause top through a trace, as every_qtop does for `every' *)
let only_dp_qt = nom_twins (makelexcat
  ~presup:(function _ -> Lambda (E, function x -> Lambda (CF (E,TF), function p -> naiveapply p x)))
[(DP,Right);(KObj2,Pos);(DP,Cat);(K,Minus);(QT,SMinus)]
(function _ -> Lambda (E, function x -> Lambda (CF (E,TF), function p ->
   let y = V (gensingular 1) in Un (y, Impl (naiveapply p y, Identity (y, x))))))
[("only","only",["only"])]);;

(* The plural: every plurality satisfying the scope is part of the focused one *)
let only_dp_pl = nom_twins (makelexcat
  ~presup:(function _ -> Lambda (PE, function xx -> Lambda (CF (PE,TF), function p -> naiveapply p xx)))
[(DP,Right);(KObj2,Pos);(DP,Cat);(K,Minus)]
(function _ -> Lambda (PE, function xx -> Lambda (CF (PE,TF), function p ->
   let yy = PV (genplural 1) in Un (yy, Impl (naiveapply p yy, PlurPart (yy, xx))))))
[("only","only",["only"])]);;

(* D360: focus `alone'/`only' after a DP, only_dp's meaning; (K,Pos) lands only in the specifier, so the DP precedes the word *)
let post_focus word licensees = List.concat_map (fun (kc, qt) -> makelexcat
  ~presup:(function _ -> Lambda (E, function x -> Lambda (CF (E,TF), function p -> naiveapply p x)))
  ([(DP,Right);(K,Pos);(DP,Cat);(kc,Minus)] @ (if qt then [(QT,SMinus)] else []))
  (function _ -> Lambda (E, function x -> Lambda (CF (E,TF), function p ->
     let y = V (gensingular 1) in Un (y, Impl (naiveapply p y, Identity (y, x))))))
  [(word,"only",[word])]) (List.concat_map (fun kc -> [(kc, false); (kc, true)]) licensees)
(* singular only: a plural subject keeps max_alone's single analysis *)
let alone_foc = post_focus "alone" [K]
(* object case only, so a subject `I only V' gets no `only I' reading *)
let only_post = post_focus "only" [KObj; KObj2]

(* D290: every remaining abstraction closed existentially, with fixed names so identical pi's merge in the chart *)
let close_all_prt p =
  let rec go k e = let n = string_of_int k in match e with
    | Lambda (PS, f) -> let v = PV ("ss_prt" ^ n) in Ex (v, go (k+1) (f v))
    | Lambda (S, f) -> let v = V ("s_prt" ^ n) in Ex (v, go (k+1) (f v))
    | Lambda (PE, f) -> let v = PV ("xx_prt" ^ n) in Ex (v, go (k+1) (f v))
    | Lambda (E, f) -> let v = V ("x_prt" ^ n) in Ex (v, go (k+1) (f v))
    | e -> e in
  go 1 p

(* D290: pre-verbal also, still, even, yet: the identity on LvP, with an uninterpreted predicate of the closed LvP as pi *)
let prt_pre = List.concat_map (fun t -> makelexcat
  ~presup:(function z -> Lambda (t, function q -> T (z, [close_all_prt q])))
  [(LvP,Right);(LvP,Cat)]
  (function _ -> Lambda (t, function q -> q))
  [("also","Also",["also"]); ("still","Still",["still"]); ("even","Even",["even"]); ("yet","Yet",["yet"])]) tns_shapes

(* D290: post-verbal also and too: a predicate of propositions, which only the null head below takes *)
let prt_post_w = makelexcat [(PrtPost,Cat)] (function z -> Lambda (TF, function p -> T (z, [p])))
  [("also","Also",["also"]); ("too","Also",["too"])]
(* the at-issue coordinate discards the particle; the pi coordinate applies it to the closed LvP *)
let prt_post = List.concat_map (fun t -> makelexcat
  ~presup:(function _ -> Lambda (CF (TF,TF), function prt -> Lambda (t, function q -> naiveapply prt (close_all_prt q))))
  [(PrtPost,Right);(LvP,Right);(LvP,Cat)]
  (function _ -> Lambda (CF (TF,TF), function _ -> Lambda (t, function q -> q)))
  [("\\emp","",["(prt-post)"])]) tns_shapes

(* read_type probes with a scope whose body is Vcs (); Top there types the DP as a quantifier, as only_dp's body does *)
let scope_at p x = match naiveapply p x with Vcs () -> Top | b -> b
(* D290: `even DP' on only_dp's shape: the bare DP at issue; pi an alternative xeven, other than x, that satisfies the scope and ranks below x *)
let even_dp = nom_twins (makelexcat
  ~presup:(function z -> Lambda (E, function x -> Lambda (CF (E,TF), function p ->
     let y = V "xeven" in Conj (naiveapply p y, Conj (NonIdentity (y, x), T (z, [x; y]))))))
[(DP,Right);(KObj2,Pos);(DP,Cat);(K,Minus)]
(function _ -> Lambda (E, function x -> Lambda (CF (E,TF), function p -> scope_at p x)))
[("even","Even",["even"])]
@ makelexcat
  ~presup:(function z -> Lambda (PE, function xx -> Lambda (CF (PE,TF), function p ->
     let yy = PV "xxeven" in Conj (naiveapply p yy, Conj (NonIdentity (yy, xx), T (z, [xx; yy]))))))
[(DP,Right);(KObj2,Pos);(DP,Cat);(K,Minus)]
(function _ -> Lambda (PE, function xx -> Lambda (CF (PE,TF), function p -> scope_at p xx)))
[("even","Even",["even"])]);;

(* D352: emphatic `the lion himself' (Eckardt 2001): the identity at issue; pi an alternative xself, not x, in x's periphery; K lands the DP in the specifier, before the head *)
let emph_refl = makelexcat
  ~presup:(function _ -> Lambda (E, function x -> let y = V "xself" in Conj (NonIdentity (y, x), T ("Periph", [y; x]))))
[(DP,RightO);(K,Pos);(DP,Cat);(K,Minus)]
(function _ -> Lambda (E, function x -> x))
[("himself","",["himself"]);("herself","",["herself"]);("itself","",["itself"])]
@ makelexcat
  ~presup:(function _ -> Lambda (PE, function xx -> let yy = PV "xxself" in Conj (NonIdentity (yy, xx), T ("Periph", [yy; xx]))))
[(DP,RightO);(K,Pos);(DP,Cat);(K,Minus)]
(function _ -> Lambda (PE, function xx -> xx))
[("themselves","",["themselves"])];;

(* D132: `nothing', `someone', `everything' and the rest: the determiner's own entry with its noun supplied *)
let fuse_noun noun words entries =
  List.map (fun (e : Lxcn.t) ->
    { e with Lxcn.morphology = infl words;
             Lxcn.syntactic_cat = ([List.hd words], List.filter (fun f -> f <> (N,Right)) (snd e.Lxcn.syntactic_cat));
             Lxcn.expression = naiveapply e.Lxcn.expression (Lambda (E, function x -> T (noun, [x]))) })
    entries
let spelled w = List.filter (fun (e : Lxcn.t) -> Inflection.mem w e.Lxcn.morphology)
(* D293: `too much', some_nostore with a restrictor past the contextual maximum ntoo on the quantity scale *)
let much_q = makelexcat [(QtyW,Cat)] (function z -> Name z) [("much","quantity",["much"])]
let too_much =
  List.map (fun (e : Lxcn.t) ->
    { e with Lxcn.morphology = infl ["too"];
             Lxcn.syntactic_cat = (["too"], List.map (fun f -> if f = (N,Right) then (QtyW,Right) else f) (snd e.Lxcn.syntactic_cat));
             Lxcn.expression = Lambda (E, function sc -> naiveapply e.Lxcn.expression (Lambda (E, function x -> too_rel sc x))) })
    (spelled "some" some_nostore)
let quant_pronouns =
  List.concat_map (fun (noun, no_w, some_w, every_w) ->
    fuse_noun noun no_w (no_sg @ no_obj)
    @ fuse_noun noun some_w (spelled "some" some_nostore)
    @ fuse_noun noun every_w (spelled "every" (every_nostore @ every_qtop)))
  [ ("thing", ["nothing"], ["something"], ["everything"]);
    ("person", ["nobody"], ["someone"; "somebody"], ["everyone"; "everybody"]) ]

(* D438: `everyone he met', the fused universal with a relative on its noun, in place and as a QT mover *)
let every_pro_rel =
  List.concat_map (fun (noun, words) -> List.concat_map (fun qt ->
    makelexcat ([(RC,Right);(DP,Cat);(K,Minus)] @ qt)
      (function _ -> Lambda (CF (E,TF), function rc -> let x = V (gensingular 1) in
         Lambda (CF (E,TF), function q -> D (All, x, Conj (T (noun, [x]), naiveapply rc x), naiveapply q x))))
      [(List.hd words,"",words)]) [[]; [(QT,SMinus)]])
  (* D488: `all she had' is `everything she had' *)
  [("thing", ["everything"]); ("person", ["everyone"; "everybody"]); ("thing", ["all"])]

(* D289: NPI `any' is the identity on N with a covert NPI licensee, which composes in place and rides to a negation or question head *)
let any_npi = makelexcat [(N,Right);(Nany,Cat);(NPI,SMinus)] (function _ -> Lambda (CF (E,TF), function p -> p)) [("any","",["any"])]
  @ makelexcat [(Nmass,Right);(Nany,Cat);(NPI,SMinus)] (function _ -> Lambda (CF (E,TF), function p -> p)) [("any","",["any"])]
  @ makelexcat [(Npl,Right);(Nanypl,Cat);(NPI,SMinus)] (function _ -> Lambda (CF (E,TF), function p -> p)) [("any","",["any"])]
  @ makelexcat [(Nany,Cat);(NPI,SMinus)] (function _ -> Lambda (E, function x -> T ("thing", [x]))) [("thing","",["anything"])]
  @ makelexcat [(Nany,Cat);(NPI,SMinus)] (function _ -> Lambda (E, function x -> T ("person", [x]))) [("person","",["anyone";"anybody"])]
(* the existential over it, with a case only objects and prepositions check, so it lands below the licensing negation *)
let any_d = makelexcat [(Nany,Right);(DP,Cat);(KNpi,Minus)]
  (function _ -> Lambda (CF (E,TF), function p ->
     let x = V (gensingular 1) in
     Lambda (CF (E,TF), function q -> D (Some, x, apply p x, apply q x))))
  [("\\emp","",["(any-d)"])]
  (* the plural is some_pl's existential plural *)
  @ makelexcat [(Nanypl,Right);(DP,Cat);(KNpi,Minus)]
  (function _ -> Lambda (CF (E,TF), function p ->
     let xx = genplural 1 in
     Lambda (CF (PE,TF), function q ->
       Ex (PV xx, Conj (Un (V "x", Impl (AtPlurPart (V "x", PV xx), apply p (V "x"))), apply q (PV xx))))))
  [("\\emp","",["(any-d)"])]

(* D292: NPI ever, an LvP adjunct with any's licensee, conjoining a time that holds the event's runtime *)
let ever_rel e = let i = V "i_ever" and r = V "i_ever_rt" in
  Ex (i, Ex (r, Conj (T ("Tau", [e; r]), T ("Within", [r; i]))))
let rec ever_wrap ty q = match ty with
  | CF (a, TF) -> Lambda (a, function e -> Conj (naiveapply q e, ever_rel e))
  | CF (a, rest) -> Lambda (a, function x -> ever_wrap rest (naiveapply q x))
  | _ -> q
let ever_adv = List.concat_map (fun t -> makelexcat [(LvP,Right);(LvP,Cat);(NPI,SMinus)]
  (function _ -> Lambda (t, function q -> ever_wrap t q)) [("ever","",["ever"])]) tns_shapes
(* D390: `in the least', `by any means' with ever's licensee, the last word the head; the minimiser's emphasis is not modelled *)
let npi_min =
  makelexcat [(NpiThe,Cat)] (function z -> Name z) [("the","the",["the"])]
  @ makelexcat [(NpiThe,Right);(NpiIn,Cat)] (function _ -> Lambda (E, function x -> x)) [("in","",["in"])]
  @ makelexcat [(NpiAny,Cat)] (function z -> Name z) [("any","any",["any"])]
  @ makelexcat [(NpiAny,Right);(NpiBy,Cat)] (function _ -> Lambda (E, function x -> x)) [("by","",["by"])]
  @ List.concat_map (fun (spec, w) -> List.concat_map (fun t -> makelexcat [(LvP,Right);(spec,Right);(LvP,Cat);(NPI,SMinus)]
      (function _ -> Lambda (t, function q -> Lambda (E, function _ -> q))) [(w,"",[w])]) tns_shapes)
    [(NpiIn, "least"); (NpiBy, "means")]
(* D292: NPI-licensing without takes the DP's quantifier and negates it, so `without any N' is not-exists *)
let without_npi = List.concat_map (fun sort -> makelexcat [(DP,Right);(K,Pos);(NPI,SPos);(P,Cat)]
  (function _ -> Lambda (CF (CF (sort,TF),TF), function q -> Lambda (S, function e ->
     Neg (naiveapply q (Lambda (sort, function y -> T ("With", [e; y])))))))
  [("without","",["without"])]) [E; PE]

(* Predicate-nominal copula: lam p lam ss lam s. forall se (se <= ss -> forall x (Holder(se,x) -> p(x))) *)
let be_nominal_at bare = makelexcat
[(N,Right);(StatP,Cat)]
(* D510: bare `dear N' is a vocative, never a predicate *)
(function _ -> Lambda (CF (E,TF), function p -> if bare && any_node (fun l -> l = T ("Dear", [V "x_bn"])) (naiveapply p (V "x_bn")) then Uncomposed else
   Lambda (PS, function ss -> Lambda (S, function s -> held_anchor ss s @@
     Un (V "se", Impl (AtPlurPart (V "se", ss),
       Un (V "x", Impl (T ("Holder", [V "se"; V "x"]), naiveapply p (V "x")))))))))
[("be","",["am";"are";"is";"were";"was";"been"]);];;
let be_nominal = be_nominal_at true;;

(* the equative, `is the mother of invention': be_nominal's stative analysis with identity to a referential DP; the copula checks its case *)
let be_eq =
  List.concat_map (fun ty -> makelexcat [(DP,RightO);(KObj2,Pos);(StatP,Cat)]
    (function _ -> Lambda (ty, function y ->
       Lambda (PS, function ss -> Lambda (S, function s -> held_anchor ss s @@
         Un (V "se", Impl (AtPlurPart (V "se", ss),
           Un (V "x", Impl (T ("Holder", [V "se"; V "x"]), Identity (V "x", y)))))))))
    [("be","",["am";"are";"is";"were";"was";"been"])]) [E; PE]
  (* D348: `it was he', the nominative after the copula *)
  |> nom_twins;;

(* a predicate `a', vacuous: `is a neighbor' says the holder falls under the noun, as `is Nuer property' does *)
let pred_a = makelexcat [(N,Right);(NPred,Cat)] (function _ -> Lambda (CF (E,TF), function p -> p)) [("a","",["a";"an"])];;

(* D499: `my name is truth', be_eq's identity at the predicate nominal only, so a bare `truth' elsewhere gains no name reading *)
let name_pred = makelexcat [(NPred,Cat)] (function z -> Lambda (E, function x -> Identity (x, Name z))) [("truth","Truth",["truth"])]

(* D350: apposition `his son a youth': the anchor's term at issue, the noun predicated of it in pi; lib/recognize.ml refuses it as an object *)
let appos_a = makelexcat
  ~presup:(function _ -> Lambda (CF (E,TF), function n -> Lambda (E, function x -> naiveapply n x)))
[(N,Right);(DP,RightO);(K,Pos);(DP,Cat);(K,Minus)]
(function _ -> Lambda (CF (E,TF), function _ -> Lambda (E, function x -> x)))
[("a","",["a";"an"])];;

(* the same copula over `a' + N and over a plural noun, `were neighbors' *)
let be_nominal_a =
  List.map (fun (e : Lxcn.t) -> let (w, fs) = e.Lxcn.syntactic_cat in
    { e with Lxcn.syntactic_cat = (w, List.map (fun f -> if f = (N,Right) then (NPred,Right) else f) fs) }) (be_nominal_at false)
let be_nominal_pl =
  List.map (fun (e : Lxcn.t) -> let (w, fs) = e.Lxcn.syntactic_cat in
    { e with Lxcn.syntactic_cat = (w, List.map (fun f -> if f = (N,Right) then (Npl,Right) else f) fs) }) (be_nominal_at false)

(* Number-marked nouns for the surface path: singular forms project N, plural Npl; irregular plurals are listed, and `food' is mass *)
let n_sg = makelexcat
[(N,Cat)]
(function z -> (Lambda (E , function  x -> T (z,[x]))))
([("shepherd","shepherd",["shepherd"]);("lion","lion",["lion"]);("wolf","wolf",["wolf"]);
 ("fox","fox",["fox"]);("system","system",["system"]);("category","category",["category"]);("performer","performer",["performer"]);("prize","prize",["prize"]);("fridge","fridge",["fridge"]);
 ("DAO","DAO",["DAO";"dao"]);("transaction","transaction",["transaction"]);("parcel","parcel",["parcel"]);("property","property",["property"]);("hallway","hallway",["hallway"]);("book","book",["book"]);("cat","cat",["cat"]);
 ("column","column",["column"]);
 ("pillar","pillar",["pillar"]);
 ("critic","critic",["critic"]);
 ("boy","boy",["boy"]);
 ("duck","duck",["duck"]);
 ("editor","editor",["editor"]);
 ("stripe","stripe",["stripe"]);
 ("frog","frog",["frog"]);
 ("lake","lake",["lake"]);
 ("linguist","linguist",["linguist"]);
 ("maestro","maestro",["maestro"]);
 ("philosopher","philosopher",["philosopher"]);
 ("publisher","publisher",["publisher"]);
 ("girl","girl",["girl"]);
 ("tonne","tonne",["tonne";"ton"]);
 ("apple","apple",["apple"]);
 ("basket","basket",["basket"]);
 ("solipsist","solipsist",["solipsist"]);
 ("ship","ship",["ship"]);
 ("lock","lock",["lock"]);
 ("year","year",["year"]);
 ("farmer","farmer",["farmer"]);
 ("donkey","donkey",["donkey"]);
 ("mistake","mistake",["mistake"]);
 ("manuscript","manuscript",["manuscript"]);
 ("student","student",["student"]);
 ("article","article",["article"]);
 ("woman","woman",["woman"]);
 ("boat","boat",["boat"]);
 ("copy","copy",["copy"])] @ Open_class.n_sg_rows);;

let n_pl = makelexcat
[(Npl,Cat)]
(function z -> (Lambda (E , function  x -> T (z,[x]))))
([("shepherd","shepherd",["shepherds"]);("lion","lion",["lions"]);("wolf","wolf",["wolves"]);
 ("fox","fox",["foxes"]);("performer","performer",["performers"]);("prize","prize",["prizes"]);
 ("book","book",["books"]);("cat","cat",["cats"]);("officer","officer",["officers"]);
 ("column","column",["columns"]);
 ("pillar","pillar",["pillars"]);
 ("critic","critic",["critics"]);
 ("boy","boy",["boys"]);
 ("duck","duck",["ducks"]);
 ("editor","editor",["editors"]);
 ("stripe","stripe",["stripes"]);
 ("frog","frog",["frogs"]);
 ("lake","lake",["lakes"]);
 ("linguist","linguist",["linguists"]);
 ("maestro","maestro",["maestros"]);
 ("philosopher","philosopher",["philosophers"]);
 ("publisher","publisher",["publishers"]);
 ("girl","girl",["girls"]);
 ("tonne","tonne",["tonnes";"tons"]);
 ("apple","apple",["apples"]);
 ("basket","basket",["baskets"]);
 ("solipsist","solipsist",["solipsists"]);
 ("ship","ship",["ships"]);
 ("lock","lock",["locks"]);
 ("year","year",["years"]);
 ("farmer","farmer",["farmers"]);
 ("donkey","donkey",["donkeys"]);
 ("mistake","mistake",["mistakes"]);
 ("manuscript","manuscript",["manuscripts"]);
 ("student","student",["students"]);
 ("article","article",["articles"]);
 ("woman","woman",["women"]);
 ("boat","boat",["boats"]);
 ("copy","copy",["copies"]);
 (* D235: plural `systems', for AI Act Art. 26(11)'s plural-plural string *)
 ("system","system",["systems"])] @ Open_class.n_pl_rows);;

(* Adjective rule for plurals: it projects the category it selects, so it needs one instance per noun category *)
let adj_pl = makelexcat
[(Npl,Right);(NP,MinusJoin);(NP,Join);(Npl,Cat)]
(function z ->   Lambda (E , function x -> T (z,[x])))
([("grey","Grey",["grey";"gray"]);("busy","Busy",["busy"]);("friendly","Friendly",["friendly"]);
 ("last","Last",["last"]);
 (* Winter 2001 (13): old/new conflict, old/interesting do not *)
 ("old","Old",["old"]);("new","New",["new"]);("interesting","Interesting",["interesting"]);] @ Open_class.adjective_rows);;

(* the mass twin, `early life', `good advice': a mass noun is a predicate of quantities, so the adjective conjoins as for N *)
let adj_mass = makelexcat
[(Nmass,Right);(NP,MinusJoin);(NP,Join);(Nmass,Cat)]
(function z ->   Lambda (E , function x -> T (z,[x])))
([("grey","Grey",["grey";"gray"]);("busy","Busy",["busy"]);("friendly","Friendly",["friendly"]);
 ("last","Last",["last"]);("old","Old",["old"]);("new","New",["new"]);("interesting","Interesting",["interesting"]);]
 @ Open_class.adjective_rows);;

(* Adnominal PP: a predicate of individuals, lam y lam x. P(x,y), conjoining with the noun; types decide which adjunction head takes which PP *)
let prep_n_at ty = makelexcat
[(DP,Right);(K,Pos);(P,Cat)]
(function z -> Lambda (ty, function y -> Lambda (E, function x -> T (z,[x;y]))))
(prep_rows @ [
 (* Genitive `of': adnominal only, keyed `poss' so `the cats of the shepherd' and `his cats' share one uninterpreted relation *)
 ("Of","poss",["of";])]);;

let prep_n    = prep_n_at E;;
let prep_n_pl = prep_n_at PE;;

let pp_adjoin_n = makelexcat
[(PP,Right);(N,Right);(N,Cat)]
(function z -> Lambda (CF (E,TF), function pp ->
   Lambda (CF (E,TF), function n ->
     Lambda (E, function x -> Conj (naiveapply n x, naiveapply pp x)))))
[("\\emp","",["(adjoin-n)"])];;

let pp_adjoin_npl = makelexcat
[(PP,Right);(Npl,Right);(Npl,Cat)]
(function z -> Lambda (CF (E,TF), function pp ->
   Lambda (CF (E,TF), function n ->
     Lambda (E, function x -> Conj (naiveapply n x, naiveapply pp x)))))
[("\\emp","",["(adjoin-npl)"])];;

(* the mass twin, `counsel without help'; a mass noun is a predicate of quantities, so the PP conjoins as for N *)
let pp_adjoin_nmass = makelexcat
[(PP,Right);(Nmass,Right);(Nmass,Cat)]
(function z -> Lambda (CF (E,TF), function pp ->
   Lambda (CF (E,TF), function n ->
     Lambda (E, function x -> Conj (naiveapply n x, naiveapply pp x)))))
[("\\emp","",["(adjoin-nmass)"])];;

(* Institutional `sign', severed: the at-issue coordinate takes only y and pi^event is absent; the plain `sign' entry makes sentences ambiguous *)
let sign_inst = makelexcat
  (* pi: lam y lam x. Juridical-person(x) & Juridical-document(y); the two coordinates need not share an arity *)
  ~presup:(function _ -> Lambda (E, function y -> Lambda (E, function x ->
     Conj (T ("Juridical-person", [x]), T ("Juridical-document", [y])))))
  ~no_accom:true
(* Unsevered institutional verb (agent(e) = x): declares its own form licensees, as the splitters skip non-VB entries, and keeps a vacuous causing event *)
let sign_inst_base = makelexcat
  ~presup:(function _ -> Lambda (E, function y -> Lambda (E, function x ->
     Conj (T ("Juridical-person", [x]), T ("Juridical-document", [y])))))
  ~no_accom:true
[(DP,Right);(KObj,Pos);(DP,Right);(LvP,Cat)]
(* pi^event as an at-issue conjunct, in place of a RestrEx restriction *)
(function z -> Lambda (E, function y -> Lambda (E, function x ->
   Lambda (S, function _caus -> Lambda (S, function e ->
     let matrix =
       Conj (Conj (T ("signing", [e]), T ("patient", [e; y])), T ("Agent", [e; x])) in
     let pi_event =
       Conj (Ex (V "z", Conj (T ("Authorized-signer-for", [V "z"; x]),
                              T ("Performed-the-marking", [V "z"; e]))),
             T ("Counts-as-acceptance", [e; x; y])) in
     Conj (matrix, pi_event))))))
[("sign","sign",["sign";"signs";"signing"]);];;

(* Form twins the splitters skip: a bare form with (INF,SMinus) for didn't and the modals, a preterite with (PST,SMinus) for tns_past *)
let sign_inst =
  sign_inst_base
  @ List.map (fun (e : Lxcn.t) ->
      { e with Lxcn.morphology = Inflection.of_list ["sign"];
               Lxcn.syntactic_cat =
                 (fst e.Lxcn.syntactic_cat, snd e.Lxcn.syntactic_cat @ [(INF,SMinus)]) })
      sign_inst_base
  @ List.map (fun (e : Lxcn.t) ->
      { e with Lxcn.morphology = Inflection.of_list ["signed"];
               Lxcn.syntactic_cat =
                 (fst e.Lxcn.syntactic_cat, snd e.Lxcn.syntactic_cat @ [(PST,SMinus)]) })
      sign_inst_base;;

(* D217: the institutional `reject', on `sign_inst_base''s unsevered shape; one procedure P and class D per model, so Committed, Output and InD stand for Committed_{P,D}, Output_P and membership of D *)
let reject_inst_base = makelexcat
  ~presup:(function _ -> Lambda (E, function y -> Lambda (E, function x -> T ("Committed", [x]))))
  ~no_accom:true
[(DP,Right);(KObj,Pos);(DP,Right);(LvP,Cat)]
(function z -> Lambda (E, function y -> Lambda (E, function x ->
   Lambda (S, function _caus -> Lambda (S, function e ->
     let matrix = Conj (Conj (T ("rejecting", [e]), T ("patient", [e; y])), T ("Agent", [e; x])) in
     (* a basic output of P on y, y in D, counting as the decision *)
     let pi_event = Ex (V "s_out", Conj (Conj (T ("Output", [V "s_out"; y]), T ("InD", [y])),
                                         T ("Counts-as-decision", [V "s_out"; e; x]))) in
     Conj (matrix, pi_event))))))
[("reject","reject",["reject";"rejects";"rejecting"]);];;

let reject_inst =
  reject_inst_base
  @ List.map (fun (e : Lxcn.t) ->
      { e with Lxcn.morphology = Inflection.of_list ["reject"];
               Lxcn.syntactic_cat = (fst e.Lxcn.syntactic_cat, snd e.Lxcn.syntactic_cat @ [(INF,SMinus)]) })
      reject_inst_base
  @ List.map (fun (e : Lxcn.t) ->
      { e with Lxcn.morphology = Inflection.of_list ["rejected"];
               Lxcn.syntactic_cat = (fst e.Lxcn.syntactic_cat, snd e.Lxcn.syntactic_cat @ [(PST,SMinus)]) })
      reject_inst_base
  (* D237: the participle twin, so the perfect (`could have rejected') reaches the institutional entry *)
  @ List.map (fun (e : Lxcn.t) ->
      { e with Lxcn.morphology = Inflection.of_list ["rejected"];
               Lxcn.syntactic_cat = (fst e.Lxcn.syntactic_cat, snd e.Lxcn.syntactic_cat @ [(PRF,SMinus)]) })
      reject_inst_base;;

(* D236: institutional `deny', `reject_inst''s entry with its own event predicate: a committed party's denial of y, a basic output counting as it *)
let deny_inst_base = makelexcat
  ~presup:(function _ -> Lambda (E, function y -> Lambda (E, function x -> T ("Committed", [x]))))
  ~no_accom:true
[(DP,Right);(KObj,Pos);(DP,Right);(LvP,Cat)]
(function z -> Lambda (E, function y -> Lambda (E, function x ->
   Lambda (S, function _caus -> Lambda (S, function e ->
     let matrix = Conj (Conj (T ("denying", [e]), T ("patient", [e; y])), T ("Agent", [e; x])) in
     let pi_event = Ex (V "s_out", Conj (Conj (T ("Output", [V "s_out"; y]), T ("InD", [y])),
                                         T ("Counts-as-decision", [V "s_out"; e; x]))) in
     Conj (matrix, pi_event))))))
[("deny","deny",["deny";"denies";"denying"]);];;

let deny_inst =
  deny_inst_base
  @ List.map (fun (e : Lxcn.t) ->
      { e with Lxcn.morphology = Inflection.of_list ["deny"];
               Lxcn.syntactic_cat = (fst e.Lxcn.syntactic_cat, snd e.Lxcn.syntactic_cat @ [(INF,SMinus)]) })
      deny_inst_base
  @ List.map (fun (e : Lxcn.t) ->
      { e with Lxcn.morphology = Inflection.of_list ["denied"];
               Lxcn.syntactic_cat = (fst e.Lxcn.syntactic_cat, snd e.Lxcn.syntactic_cat @ [(PST,SMinus)]) })
      deny_inst_base
  (* D237: the participle twin, so the perfect (`could have denied') reaches the institutional entry *)
  @ List.map (fun (e : Lxcn.t) ->
      { e with Lxcn.morphology = Inflection.of_list ["denied"];
               Lxcn.syntactic_cat = (fst e.Lxcn.syntactic_cat, snd e.Lxcn.syntactic_cat @ [(PRF,SMinus)]) })
      deny_inst_base;;

(* D220: the settling `decide that S', the institutional `decide' on `reject_inst''s pattern: the subject is the agent of an institutional deciding whose content worlds verify the clause, a basic output of the committed procedure counting as it, and no belief *)
let decide_inst_base = makelexcat
  ~presup:(function _ -> Lambda (CF (W,TF), function _ -> Lambda (E, function x -> T ("Committed", [x]))))
  ~no_accom:true
[(ThatP,Right);(DP,Right);(LvP,Cat)]
(function z -> Lambda (CF (W,TF), function q -> Lambda (E, function x ->
   Lambda (S, function _caus -> Lambda (S, function e ->
     let w = V "w" in
     let matrix = Conj (Conj (T ("deciding", [e]), T ("Agent", [e; x])), Un (w, Impl (T ("Dcn", [e; w]), naiveapply q w))) in
     (* the case left implicit: a basic output of P on some case in D, counting as the decision *)
     let pi_event = Ex (V "s_out", Ex (V "y_case", Conj (Conj (T ("Output", [V "s_out"; V "y_case"]), T ("InD", [V "y_case"])),
                                                         T ("Counts-as-decision", [V "s_out"; e; x])))) in
     Conj (matrix, pi_event))))))
[("decide","decide",["decide";"decides";"deciding"]);];;

let decide_inst =
  decide_inst_base
  @ List.map (fun (e : Lxcn.t) ->
      { e with Lxcn.morphology = Inflection.of_list ["decide"];
               Lxcn.syntactic_cat = (fst e.Lxcn.syntactic_cat, snd e.Lxcn.syntactic_cat @ [(INF,SMinus)]) })
      decide_inst_base
  @ List.map (fun (e : Lxcn.t) ->
      { e with Lxcn.morphology = Inflection.of_list ["decided"];
               Lxcn.syntactic_cat = (fst e.Lxcn.syntactic_cat, snd e.Lxcn.syntactic_cat @ [(PST,SMinus)]) })
      decide_inst_base;;

(* D223: Landman's up, as the group-atom's licence: Uparrow(g, xx) where I constitutes, by a commitment, the group-atom g over xx *)
let uparrow xx = Iota ("g_up", T ("Uparrow", [V "g_up"; xx]))

(* D223: the settling `decide that S' with a plural subject: the group-atom of the plurality is the one committed and the agent *)
let decide_inst_pl_base = makelexcat
  ~presup:(function _ -> Lambda (CF (W,TF), function _ -> Lambda (PE, function xx -> T ("Committed", [uparrow xx]))))
  ~no_accom:true
[(ThatP,Right);(DP,Right);(LvP,Cat)]
(function z -> Lambda (CF (W,TF), function q -> Lambda (PE, function xx ->
   Lambda (S, function _caus -> Lambda (S, function e ->
     let w = V "w" and g = uparrow xx in
     let matrix = Conj (Conj (T ("deciding", [e]), T ("Agent", [e; g])), Un (w, Impl (T ("Dcn", [e; w]), naiveapply q w))) in
     let pi_event = Ex (V "s_out", Ex (V "y_case", Conj (Conj (T ("Output", [V "s_out"; V "y_case"]), T ("InD", [V "y_case"])),
                                                         T ("Counts-as-decision", [V "s_out"; e; g])))) in
     Conj (matrix, pi_event))))))
[("decide","decide",["decide";"decides";"deciding"]);];;

let decide_inst_pl =
  decide_inst_pl_base
  @ List.map (fun (e : Lxcn.t) ->
      { e with Lxcn.morphology = Inflection.of_list ["decide"];
               Lxcn.syntactic_cat = (fst e.Lxcn.syntactic_cat, snd e.Lxcn.syntactic_cat @ [(INF,SMinus)]) })
      decide_inst_pl_base
  @ List.map (fun (e : Lxcn.t) ->
      { e with Lxcn.morphology = Inflection.of_list ["decided"];
               Lxcn.syntactic_cat = (fst e.Lxcn.syntactic_cat, snd e.Lxcn.syntactic_cat @ [(PST,SMinus)]) })
      decide_inst_pl_base;;

(* Institutional definite description: at-issue the ordinary Iota with no group-atom, testing whether the sortal presupposition needs one *)
let n_inst = makelexcat
[(Ninst,Cat)]
(function z -> Lambda (E, function x -> T (z, [x])))
[("newspaper","newspaper",["newspaper"]);("bank","bank",["bank"]);
 ("committee","committee",["committee"]);("choir","choir",["choir"]);("board","board",["board"]);
 ("club","club",["club"])];;

(* only `n_inst' projects Ninst, so this `the' reaches no ordinary noun *)
let the_inst = makelexcat
  ~presup:(function _ -> Lambda (CF (E,TF), function p ->
     let x = gensingular 1 in
     Ex (V x, Conj (Conj (T ("InstKind", [V x]), apply p (V x)),
       Un (V "y", Impl (Conj (T ("InstKind", [V "y"]), apply p (V "y")),
                        Identity (V "y", V x)))))))
  ~no_accom:true
[(Ninst,Right);(DP,Cat);(K,Minus)]
(function _ -> Lambda (CF (E,TF), function p ->
   let x = gensingular 1 in Iota (x, apply p (V x))))
[("the","",["the";"this";"that"]);];;
(* D201: the institutional definite projecting DPg, for the constitutive Voice *)
let the_inst_g = makelexcat
  ~presup:(function _ -> Lambda (CF (E,TF), function p ->
     let x = gensingular 1 in
     Ex (V x, Conj (Conj (T ("InstKind", [V x]), apply p (V x)),
       Un (V "y", Impl (Conj (T ("InstKind", [V "y"]), apply p (V "y")), Identity (V "y", V x)))))))
  ~no_accom:true
[(Ninst,Right);(DPg,Cat);(K,Minus)]
(function _ -> Lambda (CF (E,TF), function p ->
   let x = gensingular 1 in Iota (x, apply p (V x))))
[("the","",["the";"this";"that"]);];;

(* D223: plural institutional nouns; only the two `the's below select them, so no ordinary plural reaches them *)
let n_inst_pl = makelexcat
[(Ninstpl,Cat)]
(function z -> Lambda (E, function x -> T (z, [x])))
[("newspaper","newspaper",["newspapers"]);("bank","bank",["banks"]);
 ("committee","committee",["committees"]);("choir","choir",["choirs"]);("board","board",["boards"]);
 ("club","club",["clubs"])];;

(* the plurality of the institutions, which the plural settling decide takes up by Uparrow *)
let the_inst_pl = makelexcat
[(Ninstpl,Right);(DP,Cat);(K,Minus)]
(function _ -> Lambda (CF (E,TF), function p ->
   let xx = genplural 1 in
   PIota (xx, Un (V "x", Bicond (AtPlurPart (V "x", PV xx), apply p (V "x"))))))
[("the","",["the";"these";"those"]);];;

(* each of the institutions, as an atom: every member the agent of its own institutional act *)
let the_inst_dist = makelexcat
[(Ninstpl,Right);(DP,Cat);(K,Minus)]
(function _ -> Lambda (CF (E,TF), function p ->
   let xx = genplural 1 and x = V (gensingular 1) in
   let the_pl = PIota (xx, Un (V "x", Bicond (AtPlurPart (V "x", PV xx), apply p (V "x")))) in
   Lambda (CF (E,TF), function q -> D (All, x, AtPlurPart (x, the_pl), apply q x))))
[("the","",["the";"these";"those"]);];;

(* Institutional `fire': pi^sortal is Juridical-person(x) & Officeholder(y), not a copy of sign's; pi^event absent, as for sign_inst *)
let fire_inst = makelexcat
  ~presup:(function _ -> Lambda (E, function y -> Lambda (E, function x ->
     Conj (Conj (T ("Juridical-person", [x]), T ("Officeholder", [y])),
           T ("Sense", [x; Name "inst"])))))
  ~no_accom:true
[(DP,Right);(KObj,Pos);(VB,Cat)]
(function z -> Lambda (E, function y -> Lambda (S, function e ->
   Conj (T ("dismissal", [e]), T ("patient", [e; y])))))
[("fire","fire",["fire";"fires";"fired";"firing"]);];;

(* Non-institutional `fire', both pi-components trivial, so a sentence with `fire' is ambiguous *)
let fire_basic = makelexcat
[(DP,Right);(KObj,Pos);(VB,Cat)]
(function z -> Lambda (E, function y -> Lambda (S, function e -> T (z,[e; y]))))
[("fire","fire",["fire";"fires";"fired";"firing"]);];;

(* the non-institutional reading: both pi-components trivial, by omission *)
let sign_basic = makelexcat
[(DP,Right);(KObj,Pos);(VB,Cat)]
(function z -> Lambda (E, function y -> Lambda (S, function e -> T (z,[e; y]))))
[("sign","sign",["sign";"signs";"signed";"signing"]);];;

let inst_nouns = makelexcat
[(N,Cat)]
(function z -> (Lambda (E , function  x -> T (z,[x]))))
[("contract","contract",["contract"]);("document","document",["document"]);
 ("editor","editor",["editor"]);("auditor","auditor",["auditor"]);];;

(* Negation: the presupposition projects because it sits on the other coordinate; Neg closes the events beneath it; one entry per event type, PS and S *)
let neg_head_at ev = makelexcat
(* TP, not LvP: tense sits below negation so the negated route is tensed too *)
[(TP,Right);(NegP,Cat)]
(function z -> Lambda (CF (ev, CF (S,TF)), function p -> Neg (existential_closure_top p)))
[("didn't","",["didn't";"did-not"]);];;

(* Unwired: selecting TP makes it inherit the tense it finds (`didn't relaxed'); do_support_at replaces it *)
let neg_head = neg_head_at PS;;
let neg_head_sg = neg_head_at S;;

(* D113: negation closes its events at a world, free `wactual' at the root, which an embedding verb binds *)
let close_in_world w q =
  let rec go e = match e with
    | Lambda (PS, f) -> let v = PV (genplurevent 1) in Ex (v, go (f v))
    | Lambda (S, f) -> let v = V (genevent 1) in
        (match f v with Lambda _ as inner -> Ex (v, go inner) | body -> Ex (v, Conj (body, T ("Wld", [v; w]))))
    | e -> e in
  go q

(* a moving indefinite or numeral subject leaves its slot abstracted above the events, so negation descends under it *)
let neg_shapes ev = let t = CF (ev, CF (S,TF)) in [t; CF ((if ev = PS then PE else E), t)]
let rec under_subject ty p f = match ty with
  | CF ((E | PE) as a, rest) -> Lambda (a, function x -> under_subject rest (naiveapply p x) f)
  | _ -> f p

let never_at ev = List.concat_map (fun t -> makelexcat
[(TP,Right);(NegP,Cat)]
(function z -> Lambda (t, function p -> under_subject t p (fun q -> Neg (close_in_world world_actual q))))
[("never","",["never"]);]) (neg_shapes ev);;
let never_pl = never_at PS;;
let never_sg = never_at S;;

(* Do-support: `didn't' bears the past itself, selects a bare form (INF,SPos), then closes and negates; one entry per event type, PS and S *)
let do_support_at ?(stative = false) ?(sel = LvP) ?(deictic = deictic_past) ?(forms = [("didn't","",["didn't";"did-not"])]) ev = List.concat_map (fun t -> makelexcat
[(sel,Right);(INF,SPos);(NegP,Cat)]
(function _ -> Lambda (t, function p -> under_subject t p (fun q ->
   let tt = V (geninterval 1) in
   let tensed = Lambda (ev, function ee -> Lambda (S, function e ->
       Conj (sot_of deictic (naiveapply (naiveapply q ee) e), deictic stative tt e))) in
   Neg (close_in_world world_actual tensed))))
forms) (neg_shapes ev);;

(* D177: `won't' is do-support's head with the future; over SLvP too, so `there won't be' and `won't be old' compose *)
let wont =
  let f = [("won't","",["won't"])] in
  do_support_at ~deictic:deictic_fut ~forms:f PS @ do_support_at ~deictic:deictic_fut ~forms:f S
  @ do_support_at ~stative:true ~sel:SLvP ~deictic:deictic_fut ~forms:f PS
  @ do_support_at ~stative:true ~sel:SLvP ~deictic:deictic_fut ~forms:f S;;

(* D482/D484: `which N' is the term "the N that is xwh", which the question head reads as the variable, conjoining N to each answer outside any negation *)
let wh_n p = let r = naiveapply p (V "x_wh") in
  (* `what folly' is the mass noun's, so the packaged count reading is refused *)
  if any_node (function T ("Portion", _) -> true | _ -> false) r then Uncomposed
  else Iota ("x_wh", Conj (Identity (V "x_wh", V "xwh"), r))
let wh_npl count p = let xx = PV "xx_wh" in
  let ns = Un (V "x", Impl (AtPlurPart (V "x", xx), naiveapply p (V "x"))) in
  PIota ("xx_wh", Conj (Identity (xx, PV "xxwh"), if count then Conj (ns, T ("Meas", [Name "quantity"; xx; V "n_wh"])) else ns))
let wh_cells prop w w' =
  let restr = ref Stdlib.Option.none in
  let body w = map_bottom_up (function
    | Iota ("x_wh", Conj (_, r)) -> restr := Stdlib.Option.some (subst_var (V "x_wh") (V "xwh") r); V "xwh"
    | PIota ("xx_wh", Conj (_, r)) -> restr := Stdlib.Option.some (subst_var (PV "xx_wh") (PV "xxwh") r); PV "xxwh"
    | x -> x) (prop w) in
  let a = body w and b = body w' in
  match !restr with
  | Stdlib.Option.None -> Un (V "xwh", Bicond (a, b))
  | Stdlib.Option.Some (Conj (_, T ("Meas", [_; PV "xxwh"; V "n_wh"])) as r) -> Un (V "n_wh", Bicond (Ex (PV "xxwh", Conj (r, a)), Ex (PV "xxwh", Conj (r, b))))
  | Stdlib.Option.Some r -> Un ((if any_node (fun x -> x = PV "xxwh") r then PV "xxwh" else V "xwh"), Bicond (Conj (r, a), Conj (r, b)))

(* Do-support question: agrs_bare places the subject over a tenseless clause and `did' takes that phrase as its complement, so no inversion rule is needed *)
let agrs_bare = makelexcat
[(LvP,Right);(INF,SPos);(K,Pos);(BareC,Cat)]
(function x -> Vcs ())
[("\\emp","",["(agrs-bare)";]);];;

let do_q_at ?(deictic = deictic_past) ?(forms = [("did","",["did"])]) ?(neg = false) ?(sel = if neg then BareCN else BareC) ev = makelexcat
[(sel,Right);(QC,Cat)]
(function _ -> Lambda (CF (ev, CF (S,TF)), function p ->
   let tt = V (geninterval 1) in
   let ee = (if ev = PS then PV (genevent 1) else V (genevent 1)) and e = V (genevent 1) in
   let core = Conj (sot_of deictic (naiveapply (naiveapply p ee) e), deictic false tt e) in
   let pos w = Ex (ee, Ex (e, Conj (core, T ("Wld", [e; w])))) in
   let prop w = if neg then Neg (pos w) else pos w in
   Lambda (W, function w -> Lambda (W, function w' -> Bicond (prop w, prop w')))))
forms;;

(* Object-question twin of `did': (WHQO,Pos) lands the fronted wh in its specifier, giving who ++ did ++ the lion admire *)
let do_q_wh_at ?(deictic = deictic_past) ?(forms = [("did","",["did"])]) ?(neg = false) ?(sel = if neg then BareCN else BareC) ev = makelexcat
[(sel,Right);(WHQO,Pos);(QC,Cat)]
(function _ -> Lambda (CF (ev, CF (S,TF)), function p ->
   let tt = V (geninterval 1) in
   let ee = (if ev = PS then PV (genevent 1) else V (genevent 1)) and e = V (genevent 1) in
   let core = Conj (sot_of deictic (naiveapply (naiveapply p ee) e), deictic false tt e) in
   let pos w = Ex (ee, Ex (e, Conj (core, T ("Wld", [e; w])))) in
   let prop w = if neg then Neg (pos w) else pos w in
   Lambda (W, function w -> Lambda (W, function w' ->
     wh_cells prop w w'))))
forms;;

let do_q = agrs_bare @ do_q_at PS @ do_q_at S @ do_q_wh_at PS @ do_q_wh_at S;;

(* present do-questions agree as `don't'/`doesn't' do: `does' at the singular event type, `do' at the plural *)
let do_q_pres =
  do_q_at ~deictic:deictic_pres ~forms:[("do","",["do"])] PS @ do_q_at ~deictic:deictic_pres ~forms:[("does","",["does"])] S
  @ do_q_wh_at ~deictic:deictic_pres ~forms:[("do","",["do"])] PS @ do_q_wh_at ~deictic:deictic_pres ~forms:[("does","",["does"])] S;;

(* D291: `did you not relax': agrs_bare over do-support's low `not', and question twins negating the clause they partition on *)
let agrs_bare_neg = makelexcat
[(NegD,Right);(INF,SPos);(K,Pos);(BareCN,Cat)]
(function x -> Vcs ())
[("\\emp","",["(agrs-bare-neg)";]);];;

let do_q_neg =
  let did = [("did","",["did"])] and dp = [("do","",["do"])] and ds = [("does","",["does"])] in
  agrs_bare_neg
  @ do_q_at ~neg:true ~forms:did PS @ do_q_at ~neg:true ~forms:did S
  @ do_q_wh_at ~neg:true ~forms:did PS @ do_q_wh_at ~neg:true ~forms:did S
  @ do_q_at ~neg:true ~deictic:deictic_pres ~forms:dp PS @ do_q_at ~neg:true ~deictic:deictic_pres ~forms:ds S
  @ do_q_wh_at ~neg:true ~deictic:deictic_pres ~forms:dp PS @ do_q_wh_at ~neg:true ~deictic:deictic_pres ~forms:ds S;;
(* D481: `do I run': the singular `do' over the agrs_bare twins checking the NSG3 only pro_nsg3's `I' owes, as do_support_pres_nsg3 *)
let do_q_nsg3 =
  let at neg sel low = let f = [("do","",["do"])] in
    makelexcat [(low,Right);(INF,SPos);(NSG3,SPos);(K,Pos);(sel,Cat)] (function _ -> Vcs ()) [("\\emp","",["(agrs-bare-i)"])]
    @ do_q_at ~neg ~sel ~deictic:deictic_pres ~forms:f S @ do_q_wh_at ~neg ~sel ~deictic:deictic_pres ~forms:f S in
  at false BareCI LvP @ at true BareCIN NegD

(* Present do-support agrees: the ev parameter splits `doesn't' (S) from `don't' (PS) *)
let do_support_pres_at ?(stative = false) ?(sel = LvP) ?(agr = []) ev lemma forms = List.concat_map (fun t -> makelexcat
([(sel,Right);(INF,SPos)] @ agr @ [(NegP,Cat)])
(function _ -> Lambda (t, function p -> under_subject t p (fun q ->
   let tt = V (geninterval 1) in
   let tensed = Lambda (ev, function ee -> Lambda (S, function e ->
       Conj (naiveapply (naiveapply q ee) e, deictic_pres stative tt e))) in
   Neg (close_in_world world_actual tensed))))
[(lemma,"",forms);]) (neg_shapes ev);;

let do_support_pres    = do_support_pres_at PS "don't"   ["don't";"do-not"];;
let do_support_pres_sg = do_support_pres_at S  "doesn't" ["doesn't";"does-not"]
  (* D247: singular `doesn't'/`does' at the constitutive clause's PS shape, checking the SG3 its Voice owes *)
  @ do_support_pres_at ~agr:[(SG3,SPos)] PS "doesn't" ["doesn't";"does-not"]
  @ do_support_pres_at ~sel:NegD ~agr:[(SG3,SPos)] PS "does" ["does"];;
(* D121: `I don't relax', `I do not relax': `don't'/`do' at the singular type, checking the covert NSG3 that only `pro_nsg3''s `I' carries *)
let do_support_pres_nsg3 =
  do_support_pres_at ~agr:[(NSG3,SPos)] S "don't" ["don't";"do-not"]
  @ do_support_pres_at ~sel:NegD ~agr:[(NSG3,SPos)] S "do" ["do"];;

let do_support = do_support_at PS;;
let do_support_sg = do_support_at S;;

(* the same heads spelled as two words, taking `not_do': `did not relax' is `didn't relax' *)
let do_support_2w =
  do_support_at ~sel:NegD ~forms:[("did","",["did"])] PS @ do_support_at ~sel:NegD ~forms:[("did","",["did"])] S
  @ do_support_pres_at ~sel:NegD PS "do" ["do"] @ do_support_pres_at ~sel:NegD S "does" ["does"];;

(* Do-support over a stative main verb (SLvPv), with the stative aspect; the copula projects SLvP, so `did not be old' has none *)
let not_do_v =
  List.concat_map (fun t ->
    makelexcat [(SLvPv,Right);(NegDv,Cat)] (function _ -> Lambda (t, function p -> p)) [("not","",["not"])])
    tns_shapes
let do_support_statv =
  let did = [("did","",["did"])] in
  do_support_at ~stative:true ~sel:SLvPv PS @ do_support_at ~stative:true ~sel:SLvPv S
  @ do_support_at ~stative:true ~sel:NegDv ~forms:did PS @ do_support_at ~stative:true ~sel:NegDv ~forms:did S
  @ do_support_pres_at ~stative:true ~sel:SLvPv PS "don't" ["don't";"do-not"]
  @ do_support_pres_at ~stative:true ~sel:SLvPv S "doesn't" ["doesn't";"does-not"]
  @ do_support_pres_at ~stative:true ~sel:NegDv PS "do" ["do"] @ do_support_pres_at ~stative:true ~sel:NegDv S "does" ["does"]
  @ do_support_pres_at ~stative:true ~sel:SLvPv ~agr:[(NSG3,SPos)] S "don't" ["don't";"do-not"]
  @ do_support_pres_at ~stative:true ~sel:NegDv ~agr:[(NSG3,SPos)] S "do" ["do"]

(* Negation after an auxiliary: it raises into T (tns_aux), then left of `not' by (TAux,CRight); TAux, not TP, so a null T cannot give `the lion not relaxed' *)
let neg_aux_at ev = List.concat_map (fun t -> makelexcat
[(TAux,CRight);(NegP,Cat)]
(function z -> Lambda (t, function p -> under_subject t p (fun q -> Neg (close_in_world world_actual q))))
[("not","",["not"]);]) (neg_shapes ev);;

let neg_aux = neg_aux_at PS @ neg_aux_at S;;
(* a plural passive patient's open slot over singular events, which neither neg_shapes covers: `the boys are not to be blamed' *)
let neg_aux_pe = makelexcat [(TAux,CRight);(NegP,Cat)]
  (function z -> let t = CF (PE, CF (S, CF (S,TF))) in Lambda (t, function p -> under_subject t p (fun q -> Neg (close_in_world world_actual q))))
  [("not","",["not"]);];;

(* D319: archaic main verb + `not': a null T raises the verb (CLeftO refuses a null-headed LvP) and tenses as do_support_at, so neg_auxv's LF is `did not' + V *)
let tns_auxv_at ~sel ~stative ~deictic ~agr ev = List.concat_map (fun t -> makelexcat
  ([(sel,CLeftO)] @ agr t @ [(TAuxV,Cat);(NTV,SMinus)])
  (function _ -> Lambda (t, function p -> under_subject t p (fun q ->
     let tt = V (geninterval 1) in
     Lambda (ev, function ee -> Lambda (S, function e -> Conj (naiveapply (naiveapply q ee) e, deictic stative tt e))))))
  [("\\emp","",["(tns-auxv)"])]) (neg_shapes ev)
let tns_auxv = List.concat_map (fun ev ->
    List.concat_map (fun (sel, stative) ->
      tns_auxv_at ~sel ~stative ~deictic:deictic_pres ~agr:agr_sg3 ev
      @ tns_auxv_at ~sel ~stative ~deictic:deictic_past ~agr:(fun _ -> [(PST,SPos)]) ev)
    [(LvP, false); (SLvPv, true)]) [PS; S]
(* only `not' checks NTV, so the null T above is starved in a sentence without it *)
let neg_auxv = List.concat_map (fun nt -> List.concat_map (fun ev -> List.concat_map (fun t -> makelexcat
  ([(TAuxV,CRight);(NTV,SPos)] @ nt @ [(NegP,Cat)])
  (function _ -> Lambda (t, function p -> under_subject t p (fun q -> Neg (close_in_world world_actual q))))
  [("not","",["not"])]) (neg_shapes ev)) [PS; S])
  (* D320: with the checks of one or two verb-raising adjunct twins *)
  [[]; [(NTA,SPos)]; [(NTA,SPos);(NTB,SPos)]];;

let agrs_neg = makelexcat
[(NegP,Right);(K,Pos);(VP,Cat)]
(function z -> Vcs ())
[("\\emp","",["(agrs-neg)"])];;
(* the negated clause's KS subject, so the distributive definite scopes over negation as it does over a positive clause *)
let agrs_neg_ks = makelexcat [(NegP,Right);(KS,Pos);(VP,Cat)] (function z -> Vcs ()) [("\\emp","",["(agrs-neg-ks)"])];;

(* Set predicates (Winter 1998): VBset, carried by caus_set to CausPset, which only plural Voice selects, so `every girl gathered' has no derivation (Brisson 2003 (9)) *)
let iv_set = makelexcat
[(VBset,Cat);(KS,SMinus)]
(function z -> Lambda (S, function s -> T (z,[s])))
[("gather","gather",["gather";"gathers";"gathered"]);
 ("meet","meet",["meet";"meets";"met"]);];;

(* A VBset must still take a PP: a new category has to be threaded through every rule the old one reached *)
let pp_adjoin_set = makelexcat
[(PP,Right);(VBset,Right);(VBset,Cat)]
(function z -> Lambda (CF (S,TF), function pp ->
   Lambda (CF (S,TF), function vb ->
     Lambda (S, function s -> Conj (naiveapply vb s, naiveapply pp s)))))
[("\\emp","",["(adjoin-set)"])];;

let caus_set = makelexcat
[(VBset,CRight);(CausPset,Cat)]
(function z -> Lambda (CF (S,TF), function p ->
   Lambda (PS, function ee -> Lambda (S, function e ->
     Conj (naiveapply p e, T ("cause", [ee; e]))))))
[("\\emp","cause",["(caus-set)"])];;

(* Plural Voice over a set predicate; there is deliberately no singular counterpart *)
let vstar_set = makelexcat
[(CausPset,CRight);(VB,MinusJoin);(VB,Join);(DP,Right);(KS,SPos);(LvP,Cat)]
(function z ->
  Lambda (PE, function xx ->
    Lambda (PS, function ee ->
      Un (V "x",
        Bicond (AtPlurPart (V "x", xx),
          Ex (V "se", Conj (AtPlurPart (V "se", ee), T (z, [V "se"; V "x"]))))))))
[("\\emp","Agent",["(voice*set)"])];;

let vstar_w_set = makelexcat
[(CausPset,CRight);(VB,MinusJoin);(VB,Join);(DP,Right);(KS,SPos);(LvP,Cat)]
(function z ->
  Lambda (PE, function xx ->
    Lambda (PS, function ee ->
      Un (V "x",
        Impl (AtPlurPart (V "x", xx),
          Ex (V "se", Conj (AtPlurPart (V "se", ee), T (z, [V "se"; V "x"]))))))))
[("\\emp","Agent",["(voice*wset)"])];;

(* Unused; the progressive is deictic_prog. Rewrites Tau(e, i) to E j (Tau(e, j) & SubInt(i, j)), minting j once per call *)
let imperfectivise p =
  let j = V (geninterval 1) in
  let rec go e = match e with
    | T ("Tau", [ev; i]) -> Ex (j, Conj (T ("Tau", [ev; j]), T ("SubInt", [i; j])))
    | Conj (a,b) -> Conj (go a, go b)
    | Disj (a,b) -> Disj (go a, go b)
    | Impl (a,b) -> Impl (go a, go b)
    | Bicond (a,b) -> Bicond (go a, go b)
    | Neg a -> Neg (go a)
    | Ex (v,a) -> Ex (v, go a)
    | Un (v,a) -> Un (v, go a)
    | Lambda (t, f) -> Lambda (t, function x -> go (f x))
    | x -> x in
  go p

(* Progressive `be': (PRG,SPos) restricts it to clauses with a participle; it projects ProgP below tense, so it carries the tense morphology *)
let prog_are =
  List.concat_map (fun t ->
    makelexcat
      [(LvP,Right);(PRG,SPos);(ProgP,Cat)]
      (* Semantically the identity; the meaning is on the tense twin's deictic_prog *)
      (function _ -> Lambda (t, function p -> p))
      [("are","", agree t ["is";"was"] ["are";"were"])])
    tns_shapes
  (* D247: singular `is'/`was' at the constitutive clause's PS shape, checking the SG3 its Voice owes *)
  @ makelexcat [(LvP,Right);(PRG,SPos);(SG3,SPos);(ProgP,Cat)] (function _ -> Lambda (CF (PS, CF (S,TF)), function p -> p)) [("are","",["is";"was"])]

(* Perfect `have', as prog_are: the identity, with the meaning on deictic_perf; `had' must be in irregular_pasts, since is_past_form skips 3-letter words *)
let perf_have =
  List.concat_map (fun t ->
    makelexcat
      [(LvP,Right);(PRF,SPos);(PerfP,Cat)]
      (function _ -> Lambda (t, function p -> p))
      [("have","", agree t ["has";"had"] ["have";"had"])])
    tns_shapes
  (* D247: singular `has' at the constitutive clause's PS shape, as prog_are's *)
  @ makelexcat [(LvP,Right);(PRF,SPos);(SG3,SPos);(PerfP,Cat)] (function _ -> Lambda (CF (PS, CF (S,TF)), function p -> p)) [("have","",["has"])]

(* D188: bare `have' for the perfect under counterfactual `would' *)
let perf_have_inf =
  List.concat_map (fun t ->
    makelexcat [(LvP,Right);(PRF,SPos);(PerfP,Cat);(INF,SMinus)] (function _ -> Lambda (t, function p -> p)) [("have","",["have"])])
    tns_shapes

(* `I have': the singular shapes' `have', checking the NSG3 only pro_nsg3's `I' owes, as do_support_pres_nsg3 *)
let perf_have_nsg3 =
  List.concat_map (fun t ->
    makelexcat [(LvP,Right);(PRF,SPos);(NSG3,SPos);(PerfP,Cat)] (function _ -> Lambda (t, function p -> p)) [("have","",["have"])])
    (List.filter (fun t -> not (shape_is_plural t)) tns_shapes)
(* D331: `I am' + V-ing, prog_are's `am' checking NSG3 as perf_have_nsg3's `have' does *)
let prog_am_nsg3 =
  List.concat_map (fun t ->
    makelexcat [(LvP,Right);(PRG,SPos);(NSG3,SPos);(ProgP,Cat)] (function _ -> Lambda (t, function p -> p)) [("are","",["am"])])
    (List.filter (fun t -> not (shape_is_plural t)) tns_shapes)

(* Root modals (Hacquard 2010): Q w (Acc(e,w), E e2 (p(e2) & Wld(e2,w))), one entry per tns_shapes shape; ~inf:false where the selected phrase already checked INF (D114b) *)
let modal_entry ?(inf=true) ?(bind=false) ?(wv="w") ?(shapes=tns_shapes) ~force ~neg ~sel ~cat forms =
  List.concat_map (fun t -> makelexcat
([(sel,Right)] @ (if inf then [(INF,SPos)] else []) @ [(cat,Cat)])
(function _ ->
  let rec body ty p = match ty with
    | CF ((E | PE) as a, rest) -> Lambda (a, function x -> body rest (naiveapply p x))
    | CF (te, CF (S, TF)) ->
        Lambda (te, function ee -> Lambda (S, function e ->
          let w = V wv and e2 = V (genevent 1) in
          (* D378: a negated modal closes the agent's event inside the world quantifier, or a non-agent verifies it *)
          let ea = if not neg then ee else if te = PS then PV (genplurevent 1) else V (genevent 1) in
          let inner = Ex (e2, Conj (naiveapply (naiveapply p ea) e2, T ("Wld", [e2; w]))) in
          let inner = if neg then Ex (ea, inner) else inner in
          let inner = if bind then at_world inner w else inner in
          let inner = if neg then Neg inner else inner in
          if force then Un (w, Impl (T ("Acc", [e; w]), inner))
          else Ex (w, Conj (T ("Acc", [e; w]), inner))))
    | CF (te, TF) ->
        Lambda (te, function ss ->
          let w = V wv and e2 = V (genevent 1) in
          let inner = Ex (e2, Conj (naiveapply p e2, T ("Wld", [e2; w]))) in
          let inner = if neg then Neg inner else inner in
          if force then Un (w, Impl (T ("Acc", [ss; w]), inner))
          else Ex (w, Conj (T ("Acc", [ss; w]), inner)))
    | _ -> Uncomposed in
  Lambda (t, function p -> body t p))
forms) shapes;;

(* D464: root `would' names its world variable, so `if' can tell it from must and should *)
let would_world = "w_would"
(* `would' joins the necessity root modal: D464 and D500 give its counterfactual and future-in-the-past uses *)
let modal_at force =
  if force then modal_entry ~force ~neg:false ~sel:LvP ~cat:ModPPI [("must","",["must";"should"])]
    @ modal_entry ~wv:would_world ~force ~neg:false ~sel:LvP ~cat:ModPPI [("must","",["would"])]
  else modal_entry ~force ~neg:false ~sel:LvP ~cat:ModP [("can","",["can";"could";"may"])];;

let modal_nec = modal_at true;;
let modal_poss = modal_at false;;
let modal_might = modal_entry ~force:false ~neg:false ~sel:LvP ~cat:ModPPI [("might","",["might"])];;

(* D237: `could/might have VPed', possibility over D188's bare perfect; the complement's history is the accessible world, so a stit inside it is evaluated there; the perfect's past shift is not modelled *)
let modal_poss_perf = modal_entry ~bind:true ~force:false ~neg:false ~sel:PerfP ~cat:ModP [("can","",["could"])]
                      @ modal_entry ~bind:true ~force:false ~neg:false ~sel:PerfP ~cat:ModPPI [("might","",["might"])];;

(* `cannot': not possibly is necessarily not, so the must-not body serves, over the plain LvP *)
let modal_cannot = modal_entry ~force:true ~neg:true ~sel:LvP ~cat:ModP [("can","",["cannot";"can't"])];;

(* `must not', necessarily not (Iatridou & Zeijlstra 2013): negation inside the modal; it selects the low `not', so the string is plain merge *)
let modal_nec_neg =
  modal_entry ~force:true ~neg:true ~sel:NegL ~cat:ModPPI [("must","",["must";"should";"ought"])]
  @ modal_entry ~wv:would_world ~force:true ~neg:true ~sel:NegL ~cat:ModPPI [("must","",["would"])];;

(* positive `ought' is `must''s necessity over a to-infinitive, through D22's vacuous `to'; `ought not' keeps the bare verb above *)
let modal_ought = modal_entry ~inf:false ~force:true ~neg:false ~sel:ToF ~cat:ModPPI [("must","",["ought"])];;

(* D356: the modal perfect over D188's bare perfect, the prejacent's event before the modal's; the base is fixed by the modal *)
let perf_base flavour e w = match flavour with
  | `Epistemic -> T ("Epi", [e; w])
  | `Best -> Conj (T ("Acc", [e; w]), NonIdentity (w, world_actual))
  (* the closest worlds where things went otherwise: D188's Closer with w \= wactual as the antecedent *)
  | `Closest -> let v = V "w_pf2" in
      Conj (NonIdentity (w, world_actual), Neg (Ex (v, Conj (NonIdentity (v, world_actual), T ("Closer", [world_actual; v; w])))))
let modal_perf_entry ~flavour ~neg ~sel forms =
  List.concat_map (fun t -> makelexcat [(sel,Right);(INF,SPos);(ModPPI,Cat)]
    (function _ ->
      let inner e2 anchor e body =
        let i = V (geninterval 1) and j = V (geninterval 1) and w = V "w_pf" in
        let past = Ex (i, Ex (j, Conj (T ("Tau", [e2; i]), Conj (T ("Tau", [anchor; j]), T ("Prec", [i; j]))))) in
        let b = at_world (Ex (e2, Conj (body, Conj (T ("Wld", [e2; w]), past)))) w in
        Un (w, Impl (perf_base flavour e w, if neg then Neg b else b)) in
      let rec body ty p = match ty with
        | CF ((E | PE) as a, rest) -> Lambda (a, function x -> body rest (naiveapply p x))
        (* the agent's event is closed inside the world quantifier, or a negated modal is verified by a non-agent; the outer one is vacuous *)
        | CF (te, CF (S, TF)) ->
            Lambda (te, function _ -> Lambda (S, function e ->
              let e2 = V (genevent 1) and ea = (if te = PS then PV (genplurevent 1) else V (genevent 1)) in
              inner e2 e e (Ex (ea, naiveapply (naiveapply p ea) e2))))
        | CF (te, TF) ->
            Lambda (te, function ss ->
              let e2 = V (genevent 1) in inner e2 ss ss (naiveapply p e2))
        | _ -> Uncomposed in
      Lambda (t, function p -> body t p))
    forms) tns_shapes
let modal_perf_rows = [(`Epistemic, "must"); (`Best, "should"); (`Closest, "would")]
let modal_perf =
  List.concat_map (fun (fl, wd) ->
    modal_perf_entry ~flavour:fl ~neg:false ~sel:PerfP [(wd,"",[wd])]
    @ modal_perf_entry ~flavour:fl ~neg:true ~sel:NegPf [(wd,"",[wd])]) modal_perf_rows
(* the low `not' over the bare perfect, the identity, as not_low over LvP *)
let not_perf =
  List.concat_map (fun t ->
    makelexcat [(PerfP,Right);(NegPf,Cat)] (function _ -> Lambda (t, function p -> p)) [("not","",["not"])])
    tns_shapes

(* The low `not': the identity, projecting NegL for modal_nec_neg; a marker only, so it cannot double-negate *)
let not_low =
  List.concat_map (fun t ->
    makelexcat
      [(LvP,Right);(NegL,Cat)]
      (function _ -> Lambda (t, function p -> p))
      [("not","",["not"])])
    tns_shapes

(* do-support's low `not', eventive only: `not_low''s stative twin also projects NegL, which would derive `did not be old' *)
let not_do =
  List.concat_map (fun t ->
    makelexcat
      [(LvP,Right);(NegD,Cat)]
      (function _ -> Lambda (t, function p -> p))
      [("not","",["not"])])
    tns_shapes

(* Subject control (D8): PRO denotes the reserved `xpro'; to_ctrl abstracts it and `want' (von Fintel 1999) applies the property to its holder; singular only, via (ATT,SMinus) *)
let pro_ctrl = makelexcat
[(DP,Cat);(PRO,SMinus)]
(function _ -> V "xpro")
[("\\emp","",["(pro)"])];;

(* Substitutes under an expression's own abstractions: subst_var has no Lambda case, and its catch-all destroys what it does not list *)
let rec under_lambdas f e = match e with
  | Lambda (t, g) -> Lambda (t, fun v -> under_lambdas f (g v))
  | e -> f e

(* a controller of one number rejects a complement holding the other number's PRO, which a passive's singular events cannot exclude by type *)
let pro_mentions v e = let found = ref false in ignore (map_bottom_up (fun x -> (if x = v then found := true); x) e); !found
let ctrl_subst pro other x p = under_lambdas (fun b -> if pro_mentions other b then Uncomposed else subst_var pro x b) p

(* D232: the complement's presupposition abstracts PRO as the at-issue does, so whoever saturates the controller saturates both *)
let pro_presup pro sort = Filter (fun _ api ->
  let rec mentions e = match e with
    | V _ | PV _ -> e = pro
    | _ -> let found = ref false in ignore (map_bottom_up (fun x -> (if x = pro then found := true); x) e); !found in
  match api with
  | Lambda _ | Top | Uncomposed | NoSemantics -> api
  | _ when mentions api -> Lambda (sort, function x -> subst_var pro x api)
  | _ -> api)

(* D232: an object-control root saturates its complement's abstracted PRO with its object; any other object (a quantifier owed elsewhere) keeps PRO, as before *)
let oc_controller_presup pl = Stage (fun y -> Filter (fun _ api -> match api with
  | Lambda (t, _) when (try read_type y = t with _ -> false) -> naiveapply api y
  | Lambda _ -> naiveapply api (if pl then PV "xxpro" else V "xpro")
  | _ -> api))

let to_ctrl =
  List.concat_map (fun t ->
    makelexcat ~herit:(pro_presup (V "xpro") E)
      [(LvP,Right);(INF,SPos);(PRO,SPos);(ToC,Cat)]
      (function _ -> Lambda (t, function p ->
         Lambda (E, function x -> ctrl_subst (V "xpro") (PV "xxpro") x p)))
      [("to","",["to"])])
    tns_shapes

(* `that' selects a VP by barrier: a complement still owing a mover is refused, so an embedded tense licensee cannot reach the matrix head (D21) *)
let that_cp_at ev = makelexcat
[(VP,RightB);(ThatP,Cat)]
(function _ -> Lambda (CF (ev, CF (S,TF)), function p ->
   Lambda (W, function w ->
     (* D172: a plural shape's participation is a sum, which only a PV ranges over (Eval: V over atoms, PV over the domain) *)
     let ee = (if ev = PS then PV (genevent 1) else V (genevent 1)) and e = V (genevent 1) in
     at_world (Ex (ee, Ex (e, Conj (naiveapply (naiveapply p ee) e, T ("Wld", [e; w]))))) w)))
[("that","",["that"])];;

(* D253: the one-eventuality stative clause, D250's entry and D251's habit, which the two-event entries above cannot take *)
let that_cp_one = makelexcat
[(VP,RightB);(ThatP,Cat)]
(function _ -> Lambda (CF (PS,TF), function p ->
   Lambda (W, function w -> let sg = PV (genplurevent 1) in
     at_world (Ex (sg, Conj (naiveapply p sg, T ("Wld", [sg; w])))) w)))
[("that","",["that"])];;

let that_cp = that_cp_at PS @ that_cp_at S @ that_cp_one;;

(* `want NP to V' (Bresnan 1972, Hornstein 2003): the subject takes case from a null `for'; `to' passes it up as a mover *)
let to_ecm =
  List.concat_map (fun t ->
    makelexcat
      [(LvP,Right);(INF,SPos);(ToF,Cat)]
      (function _ -> Lambda (t, function p -> p))
      [("to","",["to"])])
    tns_shapes

(* closes the events and abstracts a world, as `that' does, and checks the subject's case *)
let for_ecm_at ev = makelexcat
[(ToF,Right);(K,Pos);(ForP,Cat)]
(function _ -> Lambda (CF (ev, CF (S,TF)), function p ->
   Lambda (W, function w ->
     let ee = (if ev = PS then PV (genevent 1) else V (genevent 1)) and e = V (genevent 1) in
     Ex (ee, Ex (e, Conj (naiveapply (naiveapply p ee) e, T ("Wld", [e; w])))))))
[("\\emp","",["(for)"])];;

let for_ecm = for_ecm_at PS @ for_ecm_at S;;

(* D159: von Fintel's three conjuncts keyed to a want state s, over its content at each world *)
let want_conditions s at =
  let w = V "w" in
  Conj (Ex (w, Conj (T ("Dox", [s; w]), at w)),
    Conj (Ex (w, Conj (T ("Dox", [s; w]), Neg (at w))),
          Un (w, Impl (T ("Bst", [s; w]), at w))))

(* D159: having a want is a state, on intend's shape, so Holder or Holder* supplies the holder and the stative tense heads locate it *)
let want_entry sel ty content (phon, pred) forms feats = makelexcat ([(sel,Right);(StatPv,Cat)] @ feats)
  (function z -> Lambda (ty, function p ->
     Lambda (PS, function ss -> Lambda (S, function s -> held_anchor ss s @@
       Un (V "se", Impl (AtPlurPart (V "se", ss),
         Conj (T (z, [V "se"]), want_conditions (V "se") (content p (V "se")))))))))
  [(phon, pred, forms)]
let want_stat sel ty content =
  List.concat_map (fun (lemma, pres, past) ->
    let entry = want_entry sel ty content (lemma, lemma) in
    entry [lemma] [] @ entry [pres] [(SG3,SMinus)] @ entry [past] [(PST,SMinus)] @ entry [lemma] [(INF,SMinus)]
    @ entry [past] [(PRF,SMinus)])
    [("want", "wants", "wanted"); ("wish", "wishes", "wished")]

(* `want NP to V' (D22): the ECM clause's own world is the content *)
let want_ecm_content q _ w = naiveapply q w
let want_ecm = want_stat ForP (CF (W,TF)) want_ecm_content

(* D155: `predict NP to V' on want's null-`for' clause; the forecast's content worlds are its Con worlds, and the clause is untensed *)
let predict_ecm =
  makelexcat
    [(ForP,Right);(VB,Cat);(ATT,SMinus)]
    (function z -> Lambda (CF (W,TF), function q ->
       Lambda (S, function s ->
         let w = V "w" in
         Conj (T (z, [s]), Un (w, Impl (T ("Con", [s; w]), naiveapply q w))))))
    [("predict","predict",["predict";"predicts";"predicted";"predicting"])]

(* Attitude classes: believe is Hintikka over Dox; hope takes want's conditions; the hope/wish contrast follows Anand & Hacquard 2013 fn. 13; `want' takes no finite complement *)
let communicative =
  [("say",["say";"says";"said";"saying"]); ("reply",["reply";"replies";"replied";"replying"]);
   ("answer",["answer";"answers";"answered";"answering"]); ("exclaim",["exclaim";"exclaims";"exclaimed";"exclaiming"]);
   ("cry",["cry";"cries";"cried";"crying"]); ("declare",["declare";"declares";"declared";"declaring"])]

let attitude_cp_at opaque =
  List.concat_map (fun (word, forms, kind) ->
    makelexcat
      [(ThatP,Right);(VB,Cat);(ATT,SMinus)]
      (function z -> Lambda (CF (W,TF), function q ->
         Lambda (S, function s ->
           let w = V "w" in
           let at v = if opaque then acq_opaque s v (naiveapply q v) else naiveapply q v in
           let core = match kind with
             | `Doxastic -> Un (w, Impl (T ("Dox", [s; w]), at w))
             (* D192: knowledge, over its own alternatives Epi; factivity is the model condition that a knower's world is among them *)
             | `Epistemic -> Un (w, Impl (T ("Epi", [s; w]), at w))
             | `Bouletic ->
                 Conj (Ex (w, Conj (T ("Dox", [s; w]), at w)),
                       Un (w, Impl (T ("Bst", [s; w]), at w)))
             (* wish: counterfactual -- no doxastic alternative verifies it, von Fintel (58) *)
             | `Counterfactual ->
                 Conj (Neg (Ex (w, Conj (T ("Dox", [s; w]), at w))),
                       Un (w, Impl (T ("Bst", [s; w]), at w)))
             (* a saying's content: every world compatible with what was said; nothing about belief *)
             | `Communicative -> Un (w, Impl (T ("Con", [s; w]), at w)) in
           Conj (T (z, [s]), core))))
      [(word, word, forms)])
    ([ ("believe", ["believe"; "believes"; "believed"; "believing"], `Doxastic);
      ("know",    ["know"; "knows"; "knew"; "knowing"],             `Epistemic);
      (* D357: `see that S' is know's epistemic, factive reading, not perception of the state S describes *)
      ("see",     ["see"; "sees"; "saw"; "seeing"],                 `Epistemic);
      ("hope",    ["hope"; "hopes"; "hoped"; "hoping"],             `Bouletic);
      (* D138: `think' and `suppose' as belief *)
      ("think",   ["think"; "thinks"; "thought"; "thinking"],       `Doxastic);
      ("suppose", ["suppose"; "supposes"; "supposed"; "supposing"], `Doxastic);
      ("wish",    ["wish"; "wishes"; "wished"; "wishing"],          `Counterfactual);
      (* D155: a forecast's content is what was said of the future; a `that'-complement only, no bare-clause or quote frame *)
      ("predict", ["predict"; "predicts"; "predicted"; "predicting"], `Communicative);
      (* D368: find/discover that S on know's content; the coming to know is not modelled *)
      ("find", ["find"; "finds"; "found"; "finding"], `Epistemic);
      ("discover", ["discover"; "discovers"; "discovered"; "discovering"], `Epistemic) ]
    @ List.map (fun (w, fs) -> (w, fs, `Communicative)) communicative
    |> List.filter (fun (_, _, k) -> not opaque || k = `Doxastic || k = `Epistemic));;
let attitude_cp = attitude_cp_at false @ attitude_cp_at true;;

(* the plural twin: a `that'-complement identifies no controller, so only the licensee differs, (ATTP,SMinus), which `vstar_hm_att' checks *)
let attitude_cp_pl =
  List.map (fun (e : Lxcn.t) ->
    let (words, feats) = e.Lxcn.syntactic_cat in
    { e with Lxcn.syntactic_cat =
        (words, List.map (fun f -> if f = (ATT, SMinus) then (ATTP, SMinus) else f) feats) })
    attitude_cp;;

(* D139: belief verbs take the bare clause too, over Dox; the null complementiser lives in the verb, so no null head is built over every VP *)
let doxastic_bare =
  [("believe",["believe";"believes";"believed";"believing"]); ("think",["think";"thinks";"thought";"thinking"]);
   ("suppose",["suppose";"supposes";"supposed";"supposing"])]
let attitude_bare_at rel verbs =
  List.concat_map (fun ev -> List.concat_map (fun (word, forms) ->
    makelexcat [(VP,RightB);(VB,Cat);(ATT,SMinus)]
      (function z -> Lambda (CF (ev, CF (S,TF)), function p ->
         Lambda (S, function s ->
           let w = V "w" and e = V (genevent 1) in
           let ee = if ev = PS then PV (genevent 1) else V (genevent 1) in
           Conj (T (z, [s]), Un (w, Impl (T (rel, [s; w]),
             at_world (Ex (ee, Ex (e, Conj (naiveapply (naiveapply p ee) e, T ("Wld", [e; w]))))) w))))))
      [(word, word, forms)]) verbs) [PS; S]
(* D368: know takes the bare clause too, over its own Epi *)
let epistemic_bare = [("know",["know";"knows";"knew";"knowing"])]
let attitude_bare = attitude_bare_at "Con" communicative @ attitude_bare_at "Dox" doxastic_bare @ attitude_bare_at "Epi" epistemic_bare;;

(* the quotative tag, `my name is truth she replied' and `no more said the fox': the speaker is the verb's complement and the quote its specifier, so a complement landing inverts and a specifier landing does not *)
let quote_tag =
  nom_twins (
  List.concat_map (fun ev -> List.concat_map (fun (lemma, form) ->
    makelexcat [(DP,Right);(KObj,Pos);(VP,RightB);(ST,Cat)]
      (function _ -> let tt = V (geninterval 1) in
         Lambda (E, function x -> Lambda (CF (ev, CF (S,TF)), function q ->
           Lambda (S, function e1 -> Lambda (S, function e2 ->
             let w = V "w" and e = V (genevent 1) in
             let ee = if ev = PS then PV (genevent 1) else V (genevent 1) in
             Conj (Conj (Conj (T ("Agent",[e1;x]), T (lemma,[e2])), T ("cause",[Sing e1; e2])),
               Conj (Un (w, Impl (T ("Con",[e2;w]),
                       at_world (Ex (ee, Ex (e, Conj (naiveapply (naiveapply q ee) e, T ("Wld",[e;w]))))) w)),
                     Conj (Conj (T ("Tau",[e2;tt]), T ("Prec",[tt; Now])), in_world e2))))))))
      [(lemma, lemma, [form])])
    [("say","said"); ("reply","replied"); ("answer","answered"); ("exclaim","exclaimed"); ("cry","cried"); ("rejoin","rejoined"); ("return","returned")])
    [PS; S]);;

(* D126: a formula as the quote, `no', `yes', `thank you': no propositional content, so the saying is related to what was uttered *)
let utters f = Lambda (S, function e -> T ("Utters", [e; Name f]))
let quote_formula =
  makelexcat [(QuoteF,Cat)] (function z -> utters z) [("no","no",["no"]); ("yes","yes",["yes"])]
  @ makelexcat [(QFy,Cat)] (function _ -> utters "thank you") [("you","",["you"])]
  @ makelexcat [(QFy,Right);(QuoteF,Cat)] (function _ -> Lambda (CF (S,TF), function q -> q)) [("thank","",["thank"])]
  (* a formula followed by another, `no thank you' *)
  @ makelexcat [(QuoteF,Right);(QuoteF,Cat)]
      (function z -> Lambda (CF (S,TF), function q -> Lambda (S, function e -> Conj (T ("Utters", [e; Name z]), naiveapply q e))))
      [("no","no",["no"]); ("yes","yes",["yes"])]
(* the formula before the verb, `no rejoined the shepherd': quote_tag's shape with the formula for the clause *)
let quote_formula_tag =
  nom_twins (
  List.concat_map (fun (lemma, form) ->
    makelexcat [(DP,Right);(KObj,Pos);(QuoteF,RightB);(ST,Cat)]
      (function _ -> let tt = V (geninterval 1) in
         Lambda (E, function x -> Lambda (CF (S,TF), function q ->
           Lambda (S, function e1 -> Lambda (S, function e2 ->
             Conj (Conj (Conj (T ("Agent",[e1;x]), T (lemma,[e2])), T ("cause",[Sing e1; e2])),
               Conj (naiveapply q e2, Conj (Conj (T ("Tau",[e2;tt]), T ("Prec",[tt; Now])), in_world e2))))))))
      [(lemma, lemma, [form])])
    [("say","said"); ("reply","replied"); ("answer","answered"); ("exclaim","exclaimed"); ("cry","cried"); ("rejoin","rejoined"); ("return","returned")])
(* the formula after the verb, `the ass replied thank you': a plain verb whose complement is the formula *)
let quote_formula_vb =
  List.concat_map (fun (word, forms) ->
    makelexcat [(QuoteF,Right);(VB,Cat)]
      (function z -> Lambda (CF (S,TF), function q -> Lambda (S, function s -> Conj (T (z,[s]), naiveapply q s))))
      [(word, word, forms)]) communicative @
  makelexcat [(QuoteF,Right);(VB,Cat)]
    (function z -> Lambda (CF (S,TF), function q -> Lambda (S, function s -> Conj (T (z,[s]), naiveapply q s))))
    [("rejoin","rejoin",["rejoin";"rejoins";"rejoined";"rejoining"])]

(* D318: a quote that is not a clause is mentioned: the saying is related to the quote's words, as D126's formulas are *)
let quote_bare_wh = makelexcat [(QuoteF,Cat)] (function z -> utters z) [("why","why",["why"]); ("what","what",["what"])]
(* phrases only a quotative selects: the vocative `you fellows', the exclamative `what a head'; only their words are used *)
let quote_phrase =
  List.concat_map (fun c -> makelexcat [(c,RightQ);(QuoteP,Cat)] (function _ -> Lambda (E, function n -> n)) [("you","",["you"])]) [N; Npl]
  @ makelexcat [(DP,RightQ);(QuoteP,Cat)] (function _ -> Lambda (E, function n -> n)) [("what","",["what"])]
(* say and answer take a DP object already, so a DP or vocative quote would double `said a word' *)
let quote_dp_ok lemma = not (lemma = "say" || lemma = "answer" || lemma = "return")
let quote_tag_verbs = [("say","said"); ("reply","replied"); ("answer","answered"); ("exclaim","exclaimed"); ("cry","cried"); ("rejoin","rejoined")]
(* the quote after the verb, `they replied the dew': no AP (a depictive) and no PP (an adjunct), which would double a parse *)
let quote_mention_vb =
  List.concat_map (fun (lemma, forms) ->
    List.concat_map (fun c ->
      makelexcat [(c,RightQ);(VB,Cat)]
        (function z -> Lambda (E, function n -> Lambda (S, function s -> Conj (T (z,[s]), T ("Utters",[s; n])))))
        [(lemma, lemma, forms)])
      ([QC; JusP; QuoteP] @ (if quote_dp_ok lemma then [DP; VocDP] else [])))
    [("say",["say";"says";"said";"saying"]); ("reply",["reply";"replies";"replied";"replying"]);
     ("answer",["answer";"answers";"answered";"answering"]); ("exclaim",["exclaim";"exclaims";"exclaimed";"exclaiming"]);
     ("cry",["cry";"cries";"cried";"crying"]); ("rejoin",["rejoin";"rejoins";"rejoined";"rejoining"])]
(* the quote before the tag, `the master he replied', `by no means replied the fox': no vocative, which D283 reads over inv_tag *)
(* D393: `returned' tags only a question or an imperative, since `the fox returned the kite' would read a DP quote *)
(* an AP or PP quote takes only the inverted tag (KObj2, as inv_tag): before `he replied' it is a fronted adjunct *)
let quote_mention_tag =
  nom_twins (
  List.concat_map (fun (lemma, form) ->
    List.concat_map (fun c ->
      makelexcat [(DP,Right);((if c = APred || c = ByP || c = PP then KObj2 else KObj),Pos);(c,RightQ);(ST,Cat)]
        (function _ -> let tt = V (geninterval 1) in
           Lambda (E, function x -> Lambda (E, function n ->
             Lambda (S, function e1 -> Lambda (S, function e2 ->
               Conj (Conj (Conj (T ("Agent",[e1;x]), T (lemma,[e2])), T ("cause",[Sing e1; e2])),
                 Conj (T ("Utters",[e2; n]), Conj (Conj (T ("Tau",[e2;tt]), T ("Prec",[tt; Now])), in_world e2))))))))
        [(lemma, lemma, [form])])
      ((if lemma = "return" then [QC; JusP] else [APred; ByP; PP; QC; JusP; QuoteP]) @ (if quote_dp_ok lemma then [DP] else [])))
    (quote_tag_verbs @ [("return","returned")]))
let quote_mention = quote_bare_wh @ quote_phrase @ quote_mention_vb @ quote_mention_tag

(* the inverted tag with its quote in an adjacent sentence, `then said the wolf': the speaker lands only on the right (KObj2), and the content is left open *)
let inv_tag =
  nom_twins (
  List.concat_map (fun (lemma, form) ->
    makelexcat [(DP,Right);(KObj2,Pos);(ST,Cat)]
      (function _ -> let tt = V (geninterval 1) in
         Lambda (E, function x -> Lambda (S, function e1 -> Lambda (S, function e2 ->
           Conj (Conj (Conj (T ("Agent",[e1;x]), T (lemma,[e2])), T ("cause",[Sing e1; e2])),
                 Conj (Conj (T ("Tau",[e2;tt]), T ("Prec",[tt; Now])), in_world e2))))))
      [(lemma, lemma, [form])])
    [("say","said"); ("reply","replied"); ("answer","answered"); ("exclaim","exclaimed"); ("cry","cried"); ("rejoin","rejoined")]);;

(* D408: a tag inside its quote, `i will said the man at once show you': the tag phrase is a marker naming speaker and verb *)
let qtag_mark = "QTagMark"
let split_tag_p = nom_twins (List.concat_map (fun (lemma, form) ->
  makelexcat [(DP,Right);(KObj,Pos);(QTagP,Cat)]
    (function _ -> Lambda (E, function x -> T (qtag_mark, [x; Name lemma])))
    [(lemma, lemma, [form])]) quote_tag_verbs)
(* the tag before an LvP that only will/shall select, so `the fox said the lion relaxed' gets no split reading *)
let split_tag_adj = List.concat_map (fun t ->
  makelexcat [(LvP,Right);(QTagP,Right);(LvPt,Cat);(QTG,SMinus)]
    (function _ -> Lambda (t, function q -> Lambda (TF, function m -> under_lambdas (fun b -> Conj (b, m)) q)))
    [("\\emp","",["(split-tag)"])]) tns_shapes
let split_tag_fut = List.map (fun (e : Lxcn.t) -> let (w, fs) = e.Lxcn.syntactic_cat in
  { e with Lxcn.syntactic_cat = (w, List.map (fun f -> if f = (LvP,Right) then (LvPt,Right) else f) fs) })
  (tns_fut @ tns_shall)
(* the marker found in a body, and the body without it *)
let qtag_find body = let r = ref [] in
  ignore (map_bottom_up (fun e -> (match e with T (m, [x; Name l]) when m = qtag_mark -> r := (x, l) :: !r | _ -> ()); e) body); !r
let qtag_strip body = map_bottom_up (fun e -> match e with
  | Conj (a, T (m, _)) when m = qtag_mark -> a
  | Conj (T (m, _), b) when m = qtag_mark -> b
  | e -> e) body
(* D408: quote_tag's LF over the host clause, the speaker and verb read off the marker the tag left *)
let split_tag_top = List.concat_map (fun ev ->
  makelexcat [(VP,Right);(QTG,SPos);(ST,Cat)]
    (function _ -> let tt = V (geninterval 1) in
       Lambda (CF (ev, CF (S,TF)), function q ->
         let probe = naiveapply (naiveapply q (make_dummy ev)) (make_dummy S) in
         let found = (match qtag_find probe with
           | [(x, l)] -> [(x, l)]
           | _ -> if probe = Vcs () then [(V "", "say")] else []) in
         match found with
         | [] | _ :: _ :: _ -> Uncomposed
         | [(x, lemma)] ->
           let q' = under_lambdas qtag_strip q in
           Lambda (S, function e1 -> Lambda (S, function e2 ->
             let w = V "w" and e = V (genevent 1) in
             let ee = if ev = PS then PV (genevent 1) else V (genevent 1) in
             Conj (Conj (Conj (T ("Agent",[e1;x]), T (lemma,[e2])), T ("cause",[Sing e1; e2])),
               Conj (Un (w, Impl (T ("Con",[e2;w]),
                       at_world (Ex (ee, Ex (e, Conj (naiveapply (naiveapply q' ee) e, T ("Wld",[e;w]))))) w)),
                     Conj (Conj (T ("Tau",[e2;tt]), T ("Prec",[tt; Now])), in_world e2)))))))
    [("\\emp","",["(split-tag-top)"])]) [PS; S]
let split_tag = split_tag_p @ split_tag_adj @ split_tag_fut @ split_tag_top

let attitude_bare_pl =
  List.map (fun (e : Lxcn.t) ->
    let (words, feats) = e.Lxcn.syntactic_cat in
    { e with Lxcn.syntactic_cat =
        (words, List.map (fun f -> if f = (ATT, SMinus) then (ATTP, SMinus) else f) feats) })
    attitude_bare;;

(* D123: `pray' before an imperative returns the Jussive property unchanged; its politeness is not modelled *)
let pray_imp = makelexcat [(JusP,Right);(JusP,Cat)] (function _ -> Lambda (CF (E,TF), function p -> p)) [("pray","",["pray"])]

(* D113: a negated clause is closed and embeds by binding its free `wactual'; a closed clause without it would embed with no world link, so it is refused *)
let mentions_actual p =
  let s = (try readableLF p with _ -> "") and k = "wactual" in
  let n = String.length s and m = String.length k in
  let rec at i = i + m <= n && (String.sub s i m = k || at (i + 1)) in
  at 0

let that_cp_closed = makelexcat [(VP,RightB);(ThatP,Cat)]
  (function _ -> Lambda (TF, function p ->
     if mentions_actual p then Lambda (W, function w -> at_world p w) else Uncomposed))
  [("that","",["that"])]

let whether_c_closed_w word = makelexcat [(VP,RightB);(QCemb,Cat)]
  (function _ -> Lambda (TF, function p ->
     if mentions_actual p
     then Lambda (W, function w -> Lambda (W, function w' -> Bicond (at_world p w, at_world p w')))
     else Uncomposed))
  [(word,"",[word])]
let whether_c_closed = whether_c_closed_w "whether"

let attitude_bare_closed_at rel verbs =
  List.concat_map (fun (word, forms) ->
    makelexcat [(VP,RightB);(VB,Cat);(ATT,SMinus)]
      (function z -> Lambda (TF, function p ->
         if mentions_actual p
         then Lambda (S, function s -> let w = V "w" in
                Conj (T (z, [s]), Un (w, Impl (T (rel, [s; w]), at_world p w))))
         else Uncomposed))
      [(word, word, forms)]) verbs
let attitude_bare_closed = attitude_bare_closed_at "Con" communicative @ attitude_bare_closed_at "Dox" doxastic_bare @ attitude_bare_closed_at "Epi" epistemic_bare

let attitude_bare_closed_pl =
  List.map (fun (e : Lxcn.t) ->
    let (words, feats) = e.Lxcn.syntactic_cat in
    { e with Lxcn.syntactic_cat =
        (words, List.map (fun f -> if f = (ATT, SMinus) then (ATTP, SMinus) else f) feats) })
    attitude_bare_closed

(* Imperatives (D107): the null subject is not PRO (Zanuttini 2008), so it has its own licensee, which only the Jussive head checks *)
let pro_imp = makelexcat
[(DP,Cat);(IMPS,SMinus)]
(function _ -> V "ximp")
[("\\emp","",["(pro-imp)"])];;

(* Jussive head: abstracts the subject, restricts it to the addressee, closes the events under a non-past interval; with ~neg the negation sits inside the property *)
let jus_at ?sel_feats ~neg ~sel ~shapes words =
  let sel_feats = match sel_feats with Some f -> f | None -> [(sel,Right)] in
  List.concat_map (fun t ->
    let ii = V (geninterval 1) in
    let e = V (genevent 1) in
    let nonpast = Neg (T ("Prec", [ii; Now])) in
    let pol f = if neg then Conj (Neg f, nonpast) else f in
    let close body = match t with
      | CF (te, CF (S, TF)) ->
          let ee = if te = PS then PV (genevent 1) else V (genevent 1) in
          if neg then pol (Ex (ee, Ex (e, Conj (naiveapply (naiveapply body ee) e, T ("Tau", [e; ii])))))
          else Ex (ee, Ex (e, Conj (naiveapply (naiveapply body ee) e, Conj (T ("Tau", [e; ii]), nonpast))))
      | CF (te, TF) ->
          let ss = if te = PS then PV (genevent 1) else V (genevent 1) in
          if neg then pol (Ex (ss, Conj (naiveapply body ss, T ("Tau", [ss; ii]))))
          else Ex (ss, Conj (naiveapply body ss, Conj (T ("Tau", [ss; ii]), nonpast)))
      | _ -> Uncomposed in
    makelexcat
      (sel_feats @ [(INF,SPos);(IMPS,SPos);(JusP,Cat)])
      (function _ -> Lambda (t, function p ->
         Lambda (E, function x ->
           Conj (Identity (x, V "xaddressee"), close (under_lambdas (subst_var (V "ximp") x) p)))))
      words)
    shapes

(* the null subject is singular, so both spines give <v,<v,t>>: the eventive one at LvP, the stative one at SLvP *)
let ev_sg = [CF (S, CF (S,TF))] and st_sh = [CF (S, CF (S,TF))]
let jus = jus_at ~neg:false ~sel:LvP ~shapes:ev_sg [("\\emp","",["(jus)"])]
        @ jus_at ~neg:false ~sel:SLvP ~shapes:st_sh [("\\emp","",["(jus-st)"])]
(* `do not relax' takes do-support's low `not' (NegD); `don't relax' takes the bare clause *)
let jus_neg = jus_at ~neg:true ~sel:NegD ~shapes:ev_sg [("do","",["do"])]
            @ jus_at ~neg:true ~sel:LvP ~shapes:ev_sg [("don't","",["don't"])]
            @ jus_at ~neg:true ~sel:SLvP ~shapes:st_sh [("don't","",["don't"])]

(* D320: archaic imperative + `not': a null head raises the verb, and `not' is the Jussive head with jus_neg's meaning, so `attempt not' is `do not attempt' *)
let jus_auxv = makelexcat [(LvP,CLeftO);(JAuxV,Cat);(NTV,SMinus)]
  (function _ -> Lambda (CF (S, CF (S,TF)), function p -> p)) [("\\emp","",["(jus-auxv)"])]
(* the NTA / NTB checks answer D320's verb-raising adjunct twins below *)
let auxv_nt = [[]; [(NTA,SPos)]; [(NTA,SPos);(NTB,SPos)]]
let jus_notv = List.concat_map (fun nt ->
    jus_at ~sel_feats:([(JAuxV,CRight);(NTV,SPos)] @ nt) ~neg:true ~sel:JAuxV ~shapes:ev_sg [("not","",["not"])]) auxv_nt

(* D400: imperative `nothing', a variable the negative jussive twin binds, so `eat nothing' is ~Ex y (thing(y) & eat y) *)
let nothing_imp = makelexcat [(DP,Cat);(K,Minus);(NegI,SMinus)] (function _ -> V "xnothing") [("nothing","",["nothing"])]
(* jus_at's negative body over S events, with the existential over nothing_imp's variable outside the event closure *)
let jus_negi =
  let ii = V (geninterval 1) and e = V (genevent 1) and ee = V (genevent 1) and y = V "xnothing" in
  makelexcat [(LvP,Right);(NegI,SPos);(INF,SPos);(IMPS,SPos);(JusP,Cat)]
    (function _ -> Lambda (CF (S, CF (S,TF)), function p -> Lambda (E, function x ->
       let body = under_lambdas (subst_var (V "ximp") x) p in
       Conj (Identity (x, V "xaddressee"),
         Conj (Neg (Ex (y, Conj (T ("thing", [y]), Ex (ee, Ex (e, Conj (naiveapply (naiveapply body ee) e, T ("Tau", [e; ii]))))))),
               Neg (T ("Prec", [ii; Now])))))))
    [("\\emp","",["(jus-negi)"])]

(* a vocative phrase, `my good friend': caseless, and only the possessive `my' + noun, since `the boy' and `a boy' are not vocatives *)
let voc_my = makelexcat
[(N,Right);(VocDP,Cat)]
(function z -> Lambda (CF (E,TF), function p ->
   let x = gensingular 1 in Iota (x, Conj (apply p (V x), T ("poss", [V x; V z])))))
[("my","xspeaker",["my"])];;

(* a vocative on an imperative: an identity that says its phrase is the addressee (Portner 2005), before or after it *)
let vocative =
  makelexcat [(JusP,Right);(VocDP,Right);(JusP,Cat)]
    (function _ -> Lambda (CF (E,TF), function p -> Lambda (E, function d ->
       Lambda (E, function x -> Conj (naiveapply p x, Identity (x, d))))))
    [("\\emp","",["(vocative)"])]
  @ makelexcat [(VocDP,Right);(JusP,Right);(JusP,Cat)]
    (function _ -> Lambda (E, function d -> Lambda (CF (E,TF), function p ->
       Lambda (E, function x -> Conj (naiveapply p x, Identity (x, d))))))
    [("\\emp","",["(vocative-final)"])];;

(* the plural controller: PRO, `to' and the holder description each at the plural type (D20) *)
let pro_ctrl_pl = makelexcat
[(DP,Cat);(PRO,SMinus)]
(function _ -> PV "xxpro")
[("\\emp","",["(pro-pl)"])];;

let to_ctrl_pl =
  List.concat_map (fun t ->
    makelexcat ~herit:(pro_presup (PV "xxpro") PE)
      [(LvP,Right);(INF,SPos);(PRO,SPos);(ToC,Cat)]
      (function _ -> Lambda (t, function p ->
         Lambda (PE, function xx -> ctrl_subst (PV "xxpro") (V "xpro") xx p)))
      [("to","",["to"])])
    tns_shapes

(* Plural ATT licensors: vstar_hm and vstar_w_hm with (ATT,SPos), so a plural matrix subject keeps both maximaliser readings *)
let vstar_hm_att =
  List.concat_map (fun (exh, morph) ->
    makelexcat
      [(CausP,CRight);(VB,MinusJoin);(VB,Join);(DP,Right);(ATTP,SPos);(LvP,Cat)]
      (function z ->
        Lambda (PE, function xx ->
          Lambda (PS, function ee ->
            Un (V "x",
              (if exh then (fun a b -> Bicond (a,b)) else (fun a b -> Impl (a,b)))
                (AtPlurPart (V "x", xx))
                (Ex (V "se", Conj (AtPlurPart (V "se", ee), T (z, [V "se"; V "x"]))))))))
      [("\\emp","Agent",[morph])])
    [ (true, "(voice*-hm-att)"); (false, "(voice*w-hm-att)") ]

(* de se (D27): the property holds of the centre of each alternative; only the second half of Chierchia's criterion is enforced *)
let want_de_se p se w =
  let xc = V (gensingular 1) and ee2 = V (genevent 1) and e2 = V (genevent 1) in
  Un (xc, Impl (T ("Cpt", [se; w; xc]),
    Ex (ee2, Ex (e2, Conj (naiveapply (naiveapply (naiveapply p xc) ee2) e2, T ("Wld", [e2; w]))))))
let want_at = want_stat ToC (CF (E, CF (S, CF (S, TF)))) want_de_se

(* Object control (D112): to_ctrl plus OCT, landing the infinitive after the object; ToCO, not ToC, or every ToC selector carries the licensee to the root *)
let to_oc = makelexcat ~herit:(pro_presup (V "xpro") E)
  [(LvP,Right);(INF,SPos);(PRO,SPos);(ToCO,Cat);(OCT,Minus)]
  (function _ -> Lambda (CF (S, CF (S,TF)), function p ->
     Lambda (E, function x -> ctrl_subst (V "xpro") (PV "xxpro") x p)))
  [("to","",["to"])]

let oc_property = CF (E, CF (S, CF (S, TF)))
let oc_property_pl = CF (PE, CF (PS, CF (S, TF)))

(* The plural twin, over to_ctrl_pl's plural PRO, for `ordered them to break it' *)
let to_oc_pl = makelexcat ~herit:(pro_presup (PV "xxpro") PE)
  [(LvP,Right);(INF,SPos);(PRO,SPos);(ToCO,Cat);(OCT,Minus)]
  (function _ -> Lambda (CF (PS, CF (S,TF)), function p ->
     Lambda (PE, function xx -> ctrl_subst (PV "xxpro") (V "xpro") xx p)))
  [("to","",["to"])]

(* one event of the controlled property, minted per application as `want_at' mints its own *)
let oc_complement pl p y rel =
  let ee2 = (if pl then PV (genevent 1) else V (genevent 1)) and e2 = V (genevent 1) in
  Ex (ee2, Ex (e2, Conj (naiveapply (naiveapply (naiveapply p y) ee2) e2, rel e2)))

let oc_root pl role core words = makelexcat ~herit:(oc_controller_presup pl)
  [(DP,Right);(KObj,Pos);(ToCO,Right);(OCT,Pos);(VB,Cat)]
  (function z -> Lambda ((if pl then PE else E), function y ->
     Lambda ((if pl then oc_property_pl else oc_property), function p ->
       Lambda (S, function s ->
         Conj (Conj (T (z,[s]), T (role,[s;y])), core s (oc_complement pl p y))))))
  words

let oc_class role core words = oc_root false role core words @ oc_root true role core words

(* D276: the bare infinitive of `make/let/bid/see him go', to_oc's meaning under a null head *)
let bare_oc = makelexcat ~herit:(pro_presup (V "xpro") E)
  [(LvP,Right);(INF,SPos);(PRO,SPos);(BareCO,Cat);(OCT,Minus)]
  (function _ -> Lambda (CF (S, CF (S,TF)), function p ->
     Lambda (E, function x -> ctrl_subst (V "xpro") (PV "xxpro") x p)))
  [("\\emp","",["(bare-oc)"])]
let bare_oc_pl = makelexcat ~herit:(pro_presup (PV "xxpro") PE)
  [(LvP,Right);(INF,SPos);(PRO,SPos);(BareCO,Cat);(OCT,Minus)]
  (function _ -> Lambda (CF (PS, CF (S,TF)), function p ->
     Lambda (PE, function xx -> ctrl_subst (PV "xxpro") (V "xpro") xx p)))
  [("\\emp","",["(bare-oc)"])]
(* oc_root over BareCO; an empty role adds no thematic conjunct *)
let bare_root pl role core words = makelexcat ~herit:(oc_controller_presup pl)
  [(DP,Right);(KObj,Pos);(BareCO,Right);(OCT,Pos);(VB,Cat)]
  (function z -> Lambda ((if pl then PE else E), function y ->
     Lambda ((if pl then oc_property_pl else oc_property), function p ->
       Lambda (S, function s ->
         let own = if role = "" then T (z,[s]) else Conj (T (z,[s]), T (role,[s;y])) in
         Conj (own, core s (oc_complement pl p y))))))
  words
let bare_class role core words = bare_root false role core words @ bare_root true role core words
let bare_roots =
  (* `make': the causee's event happens and the making causes it, oc_cause's core *)
  bare_class "" (fun s comp -> comp (fun e2 -> T ("cause",[Sing s; e2])))
    [("make","making",["make";"makes";"made";"making"])]
  (* `let': permission, oc_permission's possible worlds *)
  @ bare_class "To" (fun s comp -> let w = V "w" in Ex (w, Conj (T ("Perm",[s;w]), comp (fun e2 -> T ("Wld",[e2;w])))))
    [("let","let",["let";"lets";"letting"])]
  (* `bid': a directive, oc_directive's fulfilment worlds *)
  @ bare_class "To" (fun s comp -> let w = V "w" in Un (w, Impl (T ("Ful",[s;w]), comp (fun e2 -> T ("Wld",[e2;w])))))
    [("bid","bid",["bid";"bids";"bade";"bidding"])]
  (* perception: the perceived event is actual and is what the perceiving is of *)
  @ bare_class "" (fun s comp -> comp (fun e2 -> Conj (T ("Percept",[s;e2]), in_world e2)))
    [("see","see",["see";"sees";"saw";"seeing"]); ("hear","hear",["hear";"hears";"heard";"hearing"]);
     ("watch","watch",["watch";"watches";"watched";"watching"]); ("feel","feel",["feel";"feels";"felt";"feeling"])]

(* Negated infinitives (D116): `not to V' closes the property at `wactual', as D113's negation closes a clause *)
let not_to_at pl cat licensees = makelexcat
  ([(ToC,Right);(cat,Cat)] @ licensees)
  (function _ -> Lambda ((if pl then oc_property_pl else oc_property), function p ->
     Lambda ((if pl then PE else E), function x -> Neg (close_in_world world_actual (naiveapply p x)))))
  [("not","",["not"])]
let not_to = not_to_at false ToCn [] @ not_to_at true ToCn []
let not_to_oc = not_to_at false ToCOn [(OCT,Minus)] @ not_to_at true ToCOn [(OCT,Minus)]

(* D122: `want not to V': D116's negated property at each centre, its wactual bound to the centre's world *)
let want_at_neg = want_stat ToCn (CF (E, TF)) (fun pn se w ->
  let xc = V (gensingular 1) in Un (xc, Impl (T ("Cpt", [se; w; xc]), at_world (naiveapply pn xc) w)))

(* D345: `would like (DP) to V' is want's entry at the bare INF form only, so only an INF-checking head reaches it *)
let like_inf = want_entry ToC (CF (E, CF (S, CF (S, TF)))) want_de_se ("like", "want") ["like"] [(INF,SMinus)]
  @ want_entry ForP (CF (W,TF)) want_ecm_content ("like", "want") ["like"] [(INF,SMinus)]
(* D345: `willing to V', of_ger_a's adjective shape over to_ctrl's infinitive, its content under want's conditions de se *)
let willing_to = makelexcat [(ToC,Right);(APred,Cat)]
  (function z -> Lambda (CF (E, CF (S, CF (S, TF))), function p -> Lambda (S, function s ->
     Conj (T (z, [s]), want_conditions s (want_de_se p s)))))
  [("willing","Willing",["willing"])]

let oc_root_neg pl role quant words = makelexcat ~herit:(oc_controller_presup pl)
  [(DP,Right);(KObj,Pos);(ToCOn,Right);(OCT,Pos);(VB,Cat)]
  (function z -> Lambda ((if pl then PE else E), function y ->
     Lambda (CF ((if pl then PE else E), TF), function pn ->
       Lambda (S, function s ->
         Conj (Conj (T (z,[s]), T (role,[s;y])), quant s (fun w -> at_world (naiveapply pn y) w))))))
  words

let oc_world_class role quant words =
  oc_class role (fun s comp -> quant s (fun w -> comp (fun e2 -> T ("Wld",[e2;w])))) words
  @ oc_root_neg false role quant words @ oc_root_neg true role quant words

(* directives: the property holds of the addressee in every world where the directive is fulfilled (Pearson's universal; flavour not represented) *)
let oc_directive = oc_world_class "To"
  (fun s at -> let w = V "w" in Un (w, Impl (T ("Ful",[s;w]), at w)))
  [("order","order",["order";"orders";"ordered";"ordering"]);
   ("command","command",["command";"commands";"commanded";"commanding"]);
   ("tell","tell",["tell";"tells";"told";"telling"]); ("bid","bid",["bid";"bids";"bade";"bidding"]);
   ("ask","ask",["ask";"asks";"asked";"asking"]); ("beg","beg",["beg";"begs";"begged";"begging"]);
   ("beseech","beseech",["beseech";"beseeches";"besought";"beseeching"]);
   ("entreat","entreat",["entreat";"entreats";"entreated";"entreating"]);
   ("advise","advise",["advise";"advises";"advised";"advising"]); ("urge","urge",["urge";"urges";"urged";"urging"]);
   ("warn","warn",["warn";"warns";"warned";"warning"]); ("invite","invite",["invite";"invites";"invited";"inviting"])]

(* permission: the property holds of the permittee in some world the allowing permits (Chierchia 1984 p. 317, simple possibility) *)
let oc_permission = oc_world_class "To"
  (fun s at -> let w = V "w" in Ex (w, Conj (T ("Perm",[s;w]), at w)))
  [("allow","allow",["allow";"allows";"allowed";"allowing"]);
   ("permit","permit",["permit";"permits";"permitted";"permitting"]);
   (* D233: the permission root (object control); the plain transitive keeps D102's purpose reading *)
   ("authorise","authorise",["authorise";"authorises";"authorised";"authorize";"authorizes";"authorized";"authorising";"authorizing"])]

(* Causative implicatives: the property's event happens, caused by the forcing; no worlds, and the cause link is provisional *)
(* D234: `cause y to V', compel's causative core without its patient role, since the causee need not be acted on (`caused ChatGPT to generate') *)
let oc_cause =
  let root pl = makelexcat ~herit:(oc_controller_presup pl)
    [(DP,Right);(KObj,Pos);(ToCO,Right);(OCT,Pos);(VB,Cat)]
    (function z -> Lambda ((if pl then PE else E), function y ->
       Lambda ((if pl then oc_property_pl else oc_property), function p ->
         Lambda (S, function s -> Conj (T (z,[s]), oc_complement pl p y (fun e2 -> T ("cause",[Sing s; e2])))))))
    (* `causing', not `cause': a one-place `cause' would share the causal relation's tuples (D227) *)
    [("cause","causing",["cause";"causes";"caused";"causing"])] in
  root false @ root true

(* D236: `deploy y to V', the object the one to V in the deployment's purpose worlds, D102's Pur keyed to the object; the transitive keeps D102's subject-control purpose adjunct *)
let oc_deploy = oc_world_class "patient"
  (fun s at -> let w = V "w" in Un (w, Impl (T ("Pur",[s;w]), at w)))
  [("deploy","deploy",["deploy";"deploys";"deployed";"deploying"])]

(* D494: the theme of a transfer or a hiring is the one to V, oc_deploy's entry; the subject's purpose adjunct stays *)
let oc_theme_words = [("send","send",["send";"sends";"sent";"sending"]); ("bring","bring",["bring";"brings";"brought";"bringing"]);
  ("hire","hire",["hire";"hires";"hired";"hiring"])]
let give_word = ("give","give",["give";"gives";"gave";"given";"giving"])
let pur_of pl p y s = let w = V "w" in Un (w, Impl (T ("Pur",[s;w]), oc_complement pl p y (fun e2 -> T ("Wld",[e2;w]))))
let oc_theme = oc_world_class "patient" (fun s at -> let w = V "w" in Un (w, Impl (T ("Pur",[s;w]), at w))) oc_theme_words
  (* ditrans with the infinitive after the theme *)
  @ List.concat_map (fun (tr, pl) -> makelexcat ~herit:(Stage (fun _ -> oc_controller_presup pl))
      [(DP,Right);(KObj,Pos);(DP,Right);(KObj2,Pos);(ToCO,Right);(OCT,Pos);(VB,Cat)]
      (function z -> Lambda (tr, function r -> Lambda ((if pl then PE else E), function y ->
         Lambda ((if pl then oc_property_pl else oc_property), function p -> Lambda (S, function s ->
           Conj (Conj (Conj (T (z,[s]), T ("patient",[s;y])), T ("To",[s;r])), pur_of pl p y s))))))
      (give_word :: List.filter (fun (w, _, _) -> w <> "hire") oc_theme_words)) [(E,false); (E,true); (PE,false); (PE,true)]
  (* the theme, then its goal, price or direction, then the infinitive: `sent him home to rest'; the middle phrase merges first, so a quantified theme scopes over the infinitive alone *)
  @ List.concat_map (fun pl -> makelexcat ~herit:(Stage (fun _ -> oc_controller_presup pl))
      [(MidO,Right);(DP,Right);(KObj,Pos);(OCT,Pos);(ToCO,Right);(OCT,Pos);(VB,Cat)]
      (function z -> Lambda (CF (S,TF), function m -> Lambda ((if pl then PE else E), function y ->
         Lambda ((if pl then oc_property_pl else oc_property), function p -> Lambda (S, function s ->
           Conj (Conj (Conj (T (z,[s]), T ("patient",[s;y])), naiveapply m s), pur_of pl p y s))))))
      (give_word :: oc_theme_words)) [false; true]
let mid_o =
  let rows = [("to","To",["to"]); ("for","For",["for"])] in
  List.concat_map (fun ty -> makelexcat [(DP,Right);(KObj,Pos);(MidO,Cat);(OCT,Minus)]
    (function z -> Lambda (ty, function y -> Lambda (S, function s -> T (z,[s;y])))) rows) [E; PE]
  (* a quantified one composes where it merges, as idm_catch's does *)
  @ makelexcat [(DP,Right);(KObj,Pos);(MidO,Cat);(OCT,Minus)]
    (function z -> Lambda (CF (CF (E,TF),TF), function q -> Lambda (S, function s -> naiveapply q (Lambda (E, function y -> T (z,[s;y])))))) rows
  @ makelexcat [(MidO,Cat);(OCT,Minus)] (function z -> Lambda (S, function s -> T (z,[s])))
    [("home","home",["home"]); ("away","away",["away"]); ("back","back",["back"])]

(* D236: `inform y that S', a saying's content (attitude_cp's `Con') with y its addressee (`To', as the directives have it) *)
let inform_c = makelexcat [(ThatP,Right);(InfC,Cat);(OCT,Minus)]
  (function _ -> Lambda (CF (W,TF), function q -> q)) [("\\emp","",["(inform-c)"])]
let inform_root = List.concat_map (fun pl -> makelexcat [(DP,Right);(KObj,Pos);(InfC,Right);(OCT,Pos);(VB,Cat)]
  (function z -> Lambda ((if pl then PE else E), function y -> Lambda (CF (W,TF), function q ->
     Lambda (S, function s -> let w = V "w" in
       Conj (Conj (T (z,[s]), T ("To",[s;y])), Un (w, Impl (T ("Con",[s;w]), naiveapply q w)))))))
  [("inform","inform",["inform";"informs";"informed";"informing"]);
   (* D368: `warn y that S' on inform's entry *)
   ("warn","warn",["warn";"warns";"warned";"warning"])]) [false; true]

(* D327: an inquiry's Con worlds cross a cell of its question, wonder's `Open' over Con, not Dox *)
let inquire_open s q = let w1 = V "w1" and w2 = V "w2" in
  Ex (w1, Ex (w2, Conj (Conj (T ("Con", [s; w1]), T ("Con", [s; w2])), Neg (naiveapply (naiveapply q w1) w2))))
(* D327: `inquire of y Q', inform_root's shape with y the addressee; `of' is a category only inquire selects, as of_full is full's *)
let of_inq = List.concat_map (fun ty -> makelexcat [(DP,Right);(KObj,Pos);(OfInq,Cat)]
  (function _ -> Lambda (ty, function y -> y)) [("of","",["of"])]) [E; PE]
let inquire_c = makelexcat [(QCemb,Right);(InqC,Cat);(OCT,Minus)]
  (function _ -> Lambda (CF (W, CF (W,TF)), function q -> q)) [("\\emp","",["(inquire-c)"])]
let inquire_words = [("inquire","inquire",["inquire";"inquires";"inquired";"inquiring"])]
let inquire_of = List.concat_map (fun pl -> makelexcat [(OfInq,Right);(InqC,Right);(OCT,Pos);(VB,Cat)]
  (function z -> Lambda ((if pl then PE else E), function y -> Lambda (CF (W, CF (W,TF)), function q ->
     Lambda (S, function s -> Conj (Conj (T (z,[s]), T ("To",[s;y])), inquire_open s q)))))
  inquire_words) [false; true]
(* D327: bare `inquire Q', no addressee *)
let inquire_q = makelexcat [(QCemb,Right);(VB,Cat)]
  (function z -> Lambda (CF (W, CF (W,TF)), function q -> Lambda (S, function s -> Conj (T (z,[s]), inquire_open s q))))
  inquire_words
(* D334: `ask y Q', inform_root's shape over inquire_c, y the addressee; `ask Q' is inquire_q's *)
let ask_words = [("ask","ask",["ask";"asks";"asked";"asking"])]
let ask_q_dp = List.concat_map (fun pl -> makelexcat [(DP,Right);(KObj,Pos);(InqC,Right);(OCT,Pos);(VB,Cat)]
  (function z -> Lambda ((if pl then PE else E), function y -> Lambda (CF (W, CF (W,TF)), function q ->
     Lambda (S, function s -> Conj (Conj (T (z,[s]), T ("To",[s;y])), inquire_open s q)))))
  ask_words) [false; true]
let ask_q = makelexcat [(QCemb,Right);(VB,Cat)]
  (function z -> Lambda (CF (W, CF (W,TF)), function q -> Lambda (S, function s -> Conj (T (z,[s]), inquire_open s q))))
  ask_words

let oc_compel = oc_class "patient"
  (fun s comp -> comp (fun e2 -> T ("cause",[Sing s; e2])))
  [("compel","compel",["compel";"compels";"compelled";"compelling"]);
   ("force","force",["force";"forces";"forced";"forcing"])]

(* Instrumentation only: the complementiser, so chart_spans can be pointed at it *)
let comp_that =
  List.concat_map (fun t -> makelexcat
  [(TP,Right);(K,Pos);(CP,Cat)]
  (function _ -> Lambda (t, function p ->
     Lambda (W, function w ->
       let ev_of = function PS -> (fun n -> PV n) | _ -> (fun n -> V n) in
       match t with
       | CF (te, CF (S,TF)) ->
           let ee = (ev_of te) (genevent 1) and e = V (genevent 1) in
           at_world (Ex (ee, Ex (e, Conj (naiveapply (naiveapply p ee) e, T ("Wld", [e; w]))))) w
       | CF (te, TF) ->
           let ss = (ev_of te) (genevent 1) in
           at_world (Ex (ss, Conj (naiveapply p ss, T ("Wld", [ss; w])))) w
       | _ -> Uncomposed)))
  [("that","",["that"]);]) tns_shapes;;

(* Embedded `whether': `that' with a Groenendijk & Stokhof partition, lam w lam w'. p(w) <-> p(w'); applied once so both worlds share one topic time; QCemb keeps it out of matrix positions *)
let whether_c_at ?(word = "whether") ev = makelexcat
[(VP,RightB);(QCemb,Cat)]
(function _ -> Lambda (CF (ev, CF (S,TF)), function p ->
   let ee = (if ev = PS then PV (genevent 1) else V (genevent 1)) and e = V (genevent 1) in
   let core = naiveapply (naiveapply p ee) e in
   let prop w = at_world (Ex (ee, Ex (e, Conj (core, T ("Wld", [e; w]))))) w in
   Lambda (W, function w -> Lambda (W, function w' -> Bicond (prop w, prop w')))))
[(word,"",[word])];;

let whether_c = whether_c_at PS @ whether_c_at S;;
(* D327: embedded `if', whether's entries under the other word *)
let if_c = whether_c_at ~word:"if" PS @ whether_c_at ~word:"if" S @ whether_c_closed_w "if";;

(* `know whether' and `wonder whether' quantify universally and existentially over one partition: no two doxastic alternatives cross a cell, or two do *)
let attitude_q =
  List.concat_map (fun (word, forms, kind) ->
    makelexcat
      [(QCemb,Right);(VB,Cat);(ATT,SMinus)]
      (function z -> Lambda (CF (W, CF (W,TF)), function q ->
         Lambda (S, function s ->
           let w1 = V "w1" and w2 = V "w2" in
           let alts = Conj (T ("Dox", [s; w1]), T ("Dox", [s; w2])) in
           let agree = naiveapply (naiveapply q w1) w2 in
           let core = match kind with
             | `Resolves -> Un (w1, Un (w2, Impl (alts, agree)))
             | `Open     -> Ex (w1, Ex (w2, Conj (alts, Neg agree))) in
           Conj (T (z, [s]), core))))
      [(word, word, forms)])
    [ ("know",   ["know"; "knows"; "knew"; "knowing"],                `Resolves);
      ("wonder", ["wonder"; "wonders"; "wondered"; "wondering"],      `Open);
      (* D295: Dox of a showing is what it shows, so `show Q' resolves Q *)
      ("show",   ["show"; "shows"; "showed"; "shown"; "showing"],      `Resolves) ];;

(* the plural twin, exactly as `attitude_cp_pl' is built from `attitude_cp' *)
let attitude_q_pl =
  List.map (fun (e : Lxcn.t) ->
    let (words, feats) = e.Lxcn.syntactic_cat in
    { e with Lxcn.syntactic_cat =
        (words, List.map (fun f -> if f = (ATT, SMinus) then (ATTP, SMinus) else f) feats) })
    attitude_q;;

(* singular Voice, plus the one licensor for ATT -- `voice_hm_trn''s shape exactly *)
let voice_hm_att = makelexcat
[(CausP,CRight);(VB,MinusJoin);(VB,Join);(DP,Right);(ATT,SPos);(LvP,Cat)]
(function z -> Lambda (E, function x -> Lambda (S, function s -> T (z,[s;x]))))
[("\\emp","Agent",["(voice-hm)";"(v-hm)"])];;

(* `was able to' (Bhatt 1999, Hacquard 2009): the actualising entry applies the complement to the modal's own event and carries (PFV,SMinus), which only tns_past_mod_pfv checks *)
let able_body same_event =
  let rec body ty p = match ty with
    | CF ((E | PE) as a, rest) -> Lambda (a, function x -> body rest (naiveapply p x))
    | CF (te, CF (S, TF)) ->
        Lambda (te, function ee -> Lambda (S, function e ->
          let w = V "w" in
          let described d = Conj (naiveapply (naiveapply p ee) d, T ("Wld", [d; w])) in
          Ex (w, Conj (T ("Acc", [e; w]),
                       if same_event then described e
                       else let e2 = V (genevent 1) in Ex (e2, described e2)))))
    | CF (te, TF) ->
        Lambda (te, function ss ->
          let w = V "w" in
          let described d = Conj (naiveapply p d, T ("Wld", [d; w])) in
          Ex (w, Conj (T ("Acc", [ss; w]),
                       if same_event then described ss
                       else let e2 = V (genevent 1) in Ex (e2, described e2))))
    | _ -> Uncomposed in
  body

(* `to': the bare-infinitive licensor, semantically the identity -- `perf_have''s shape exactly. *)
let to_inf =
  List.concat_map (fun t ->
    makelexcat
      [(LvP,Right);(INF,SPos);(ToP,Cat)]
      (function _ -> Lambda (t, function p -> p))
      [("to","",["to"])])
    tns_shapes

let able_at same_event =
  List.concat_map (fun t ->
    makelexcat
      ([(ToP,Right);(AblP,Cat)] @ (if same_event then [(PFV,SMinus)] else []))
      (function _ -> Lambda (t, function p -> able_body same_event t p))
      [("able","",["able"])])
    tns_shapes

(* D267: `was about to' as able_at's frame with the purpose infinitive's goal worlds: the event occurs in every world Pur relates to the modal's event, not in the actual one; imminence is not modelled *)
let about_body =
  let rec body ty p = match ty with
    | CF ((E | PE) as a, rest) -> Lambda (a, function x -> body rest (naiveapply p x))
    | CF (te, CF (S, TF)) ->
        Lambda (te, function ee -> Lambda (S, function e ->
          let w = V "w" and e2 = V (genevent 1) in
          Un (w, Impl (T ("Pur", [e; w]), Ex (e2, Conj (naiveapply (naiveapply p ee) e2, T ("Wld", [e2; w])))))))
    | CF (te, TF) ->
        Lambda (te, function ss ->
          let w = V "w" and e2 = V (genevent 1) in
          Un (w, Impl (T ("Pur", [ss; w]), Ex (e2, Conj (naiveapply p e2, T ("Wld", [e2; w]))))))
    | _ -> Uncomposed in
  body
let about_to =
  List.concat_map (fun t ->
    makelexcat [(ToP,Right);(AblP,Cat)]
      (function _ -> Lambda (t, function p -> about_body t p))
      [("about","",["about"])])
    tns_shapes

(* The auxiliary: prog_are's shape over AblP, projecting ModP; headword `are', not `be', or split_infinitive mints a bare `be' twin nothing selects *)
let be_able =
  List.concat_map (fun t ->
    makelexcat
      [(AblP,Right);(ModP,Cat)]
      (function _ -> Lambda (t, function p -> p))
      [("are","", agree t ["is";"was"] ["are";"were"])])
    tns_shapes
(* D331: `I am able to', be_able's `am' checking NSG3 as perf_have_nsg3's `have' does *)
let be_able_nsg3 =
  List.concat_map (fun t ->
    makelexcat [(AblP,Right);(NSG3,SPos);(ModP,Cat)] (function _ -> Lambda (t, function p -> p)) [("are","",["am"])])
    (List.filter (fun t -> not (shape_is_plural t)) tns_shapes)

(* `be to' (obligation or destiny): a necessity root modal over the to-infinitive, projecting ModP as be_able does *)
let be_to =
  modal_entry ~inf:false ~force:true ~neg:false ~sel:ToP ~cat:ModP
    ~shapes:(List.filter (fun t -> not (shape_is_plural t)) tns_shapes) [("are","",["is";"was"])]
  @ modal_entry ~inf:false ~force:true ~neg:false ~sel:ToP ~cat:ModP
    ~shapes:(List.filter shape_is_plural tns_shapes) [("are","",["are";"were"])]

(* the prohibition `is not to': negation inside the modal, as modal_nec_neg; the raised neg_aux still gives the outer reading *)
let not_to_low =
  List.concat_map (fun t -> makelexcat [(ToP,Right);(NegTo,Cat)] (function _ -> Lambda (t, function p -> p)) [("not","",["not"])])
    tns_shapes
let be_to_neg =
  modal_entry ~inf:false ~force:true ~neg:true ~sel:NegTo ~cat:ModP
    ~shapes:(List.filter (fun t -> not (shape_is_plural t)) tns_shapes) [("are","",["is";"was"])]
  @ modal_entry ~inf:false ~force:true ~neg:true ~sel:NegTo ~cat:ModP
    ~shapes:(List.filter shape_is_plural tns_shapes) [("are","",["are";"were"])]

let agrs_prog = makelexcat
[(ProgP,Right);(K,Pos);(VP,Cat)]
(function z -> Vcs ())
[("\\emp","",["(agrs-prog)"])];;

(* Caus must keep head movement: a rightward-selecting Caus lets coordination parse but makes SOV (`the boys the cats admired') derivable *)

let co_sem = (function _ -> Lambda (CF (PS, CF (S,TF)), function q ->
   Lambda (CF (PS, CF (S,TF)), function p ->
     Lambda (PS, function ee -> Lambda (S, function e -> Conj (co_close p ee e, co_close q ee e))))))

(* Coordination attaches at CausP, the first level where a transitive conjunct is contiguous (at VB the object is still a mover); CausPco is selected phrasally *)
let and_causp = makelexcat
[(CausP,Right);(CausP,Right);(CausPco,Cat)]
co_sem
[("and","",["and";"but"]);];;

(* Participial coordination: checks one PRG per conjunct and re-emits one, so the SMC sees a single mover; the plain entry stays for coordinations with at most one marked conjunct *)
let and_causp_prg = makelexcat
(* One SPos per conjunct, each before the next selector: the SMC clash happens during the second merge *)
[(CausP,Right);(PRG,SPos);(CausP,Right);(PRG,SPos);(CausPco,Cat);(PRG,SMinus)]
co_sem
[("and","",["and";"but"]);];;

(* Past-finite coordination: and_causp_prg with PST for PRG; the conjuncts share one topic time; mixed tense still composes through the plain entry *)
let and_causp_past = makelexcat
[(CausP,Right);(PST,SPos);(CausP,Right);(PST,SPos);(CausPco,Cat);(PST,SMinus)]
co_sem
[("and","",["and";"but"]);];;

(* D366: the 3sg present as and_causp_past, so two -s conjuncts re-emit one SG3 for the singular present head *)
let and_causp_sg3 = makelexcat
[(CausP,Right);(SG3,SPos);(CausP,Right);(SG3,SPos);(CausPco,Cat);(SG3,SMinus)]
co_sem
[("and","",["and";"but"]);];;

(* TRN absorbed per conjunct and re-emitted once, as PST and PRG are; nine combinations of form setting and TRN pattern, the all-intransitive three being the entries above *)
let and_causp_trn =
  let sem = co_sem in
  List.concat_map (fun (chk, emit) ->
    List.concat_map (fun (t1, t2) ->
      let trn b = if b then [(TRN,SPos)] else [] in
      makelexcat
        ([(CausP,Right)] @ trn t1 @ chk
         @ [(CausP,Right)] @ trn t2 @ chk
         (* Re-emit TRN only when nothing else is owed: a phrase owing a form licensee and TRN would be a second mover *)
         @ [(CausPco,Cat)] @ emit @ (if emit = [] then [(TRN,SMinus)] else []))
        sem
        [("and","",["and"; "but"])])
      (* The present with one plural object already composes through the plain entry, so those two combinations are skipped *)
      (if chk = [] then [(true,true)] else [(true,false); (false,true); (true,true)]))
    [ ([], []); ([(PST,SPos)], [(PST,SMinus)]); ([(PRG,SPos)], [(PRG,SMinus)]); ([(SG3,SPos)], [(SG3,SMinus)]) ]

(* D300: a conjunct closed over its own event, so an object quantifier's QT scope stops at the conjunct; the Voice event is a placeholder the coordinator fills *)
let causp_ee = PV "ssco" and causp_e = V "sco"
let causp_qclose = makelexcat
[(CausP,Right);(QT,SPos);(CausPq,Cat)]
(function _ -> Lambda (CF (PS, CF (S,TF)), function p ->
   let e2 = V (genevent 1) in
   Ex (e2, Conj (naiveapply (naiveapply p causp_ee) e2, T (coloc, [e2; causp_e])))))
[("\\emp","",["(causp-qclose)"])];;
(* D300: each CausP coordinator with one conjunct a QT landing site (k = 0 the right, 1 the left); the other closes by co_close *)
let causp_fill ee e q = let q = subst_var causp_e e (subst_var causp_ee ee q) in if is_sum ee then plural_caused ee q else q
let and_causp_q_at ks =
  let fill = causp_fill in
  let sem k = (function _ ->
    if k = 0 then Lambda (TF, function q -> Lambda (CF (PS, CF (S,TF)), function p ->
      Lambda (PS, function ee -> Lambda (S, function e -> Conj (co_close p ee e, fill ee e q)))))
    else Lambda (CF (PS, CF (S,TF)), function q -> Lambda (TF, function p ->
      Lambda (PS, function ee -> Lambda (S, function e -> Conj (fill ee e p, co_close q ee e)))))) in
  List.concat_map (fun (en : Lxcn.t) ->
    let ftrs = snd en.Lxcn.syntactic_cat in
    List.concat_map (fun k ->
      let rec sw i = function
        | [] -> []
        | (CausP, Right) :: tl when i = k -> (CausPq, Right) :: tl
        | ((CausP, Right) as f) :: tl -> f :: sw (i + 1) tl
        | f :: tl -> f :: sw i tl in
      makelexcat (sw 0 ftrs) (sem k) [("and","",["and";"but"])]) ks)
    (and_causp @ and_causp_prg @ and_causp_past @ and_causp_sg3 @ and_causp_trn)
let and_causp_q = and_causp_q_at [0; 1]

(* D326: the right conjunct a coordination, applied to the clause event rather than co-closed, so A and B and C is one flat conjunction *)
let co_sem_iter = (function _ -> Lambda (CF (PS, CF (S,TF)), function q ->
   Lambda (CF (PS, CF (S,TF)), function p ->
     Lambda (PS, function ee -> Lambda (S, function e -> Conj (co_close p ee e, naiveapply (naiveapply q ee) e))))))
let co_sem_iter_q = (function _ -> Lambda (CF (PS, CF (S,TF)), function q -> Lambda (TF, function p ->
   Lambda (PS, function ee -> Lambda (S, function e -> Conj (causp_fill ee e p, naiveapply (naiveapply q ee) e))))))
(* the complement slot becomes CausPco; a CausPco owing PST or PRG has absorbed TRN, so a TRN check on it is dropped as dead *)
let and_causp_iter =
  let twin sem (en : Lxcn.t) = match snd en.Lxcn.syntactic_cat with
    | (CausP, Right) :: (TRN, SPos) :: _ as fs when List.exists (fun f -> f = (PST,SPos) || f = (PRG,SPos) || f = (SG3,SPos)) fs -> []
    | (CausP, Right) :: tl -> makelexcat ((CausPco, Right) :: tl) sem [("and","",["and";"but"])]
    | _ -> [] in
  List.concat_map (twin co_sem_iter) (and_causp @ and_causp_prg @ and_causp_past @ and_causp_sg3 @ and_causp_trn)
  @ List.concat_map (twin co_sem_iter_q) (and_causp_q_at [1])

(* D326: a past conjunct whose verb owes ATT/ATTP carries it ahead of PST on one mover, so the past coordinator checks the controller licensee first and re-emits it for voice_co_att *)
let and_causp_att =
  List.concat_map (fun lic -> List.concat_map (fun k -> List.concat_map (fun t ->
    let att = [(CausP,Right);(lic,SPos);(PST,SPos)]
    and oth = [(CausP,Right)] @ (if t then [(TRN,SPos)] else []) @ [(PST,SPos)] in
    makelexcat ((if k = 0 then att @ oth else oth @ att) @ [(CausPco,Cat);(lic,SMinus);(PST,SMinus)])
      co_sem [("and","",["and";"but"])]) [false; true]) [0; 1]) [ATT; ATTP]
  (* the same with a past coordination as the right conjunct, as and_causp_iter has it *)
  @ List.concat_map (fun lic ->
      let emit = [(CausPco,Cat);(lic,SMinus);(PST,SMinus)] and mk fs = makelexcat fs co_sem_iter [("and","",["and";"but"])] in
      mk ([(CausPco,Right);(PST,SPos);(CausP,Right);(lic,SPos);(PST,SPos)] @ emit)
      @ List.concat_map (fun t -> mk ([(CausPco,Right);(lic,SPos);(PST,SPos);(CausP,Right)]
                                      @ (if t then [(TRN,SPos)] else []) @ [(PST,SPos)] @ emit)) [false; true])
    [ATT; ATTP]

(* D365: three past CausP conjuncts under one `and' (`lost his footing stumbled and fell'), co_sem over three; the second specifier lands left of the first *)
let co_sem3 = (function _ -> Lambda (CF (PS, CF (S,TF)), function r -> Lambda (CF (PS, CF (S,TF)), function q ->
   Lambda (CF (PS, CF (S,TF)), function p ->
     Lambda (PS, function ee -> Lambda (S, function e -> Conj (co_close p ee e, Conj (co_close q ee e, co_close r ee e))))))))
let and_causp3_past = makelexcat
[(CausP,Right);(PST,SPos);(CausP,Right);(PST,SPos);(CausP,Right);(PST,SPos);(CausPco,Cat);(PST,SMinus)]
co_sem3
[("and","",["and"])]

(* D337: a frame adverb before a right conjunct dates that conjunct's own event; only the twins below select CausPa *)
let causp_frame = makelexcat [(CausP,Right);(AdvF,Right);(CausPa,Cat)]
  (function _ -> Lambda (CF (PS, CF (S,TF)), function q -> Lambda (CF (I,TF), function adv ->
     Lambda (PS, function ee -> Lambda (S, function s -> Conj (naiveapply (naiveapply q ee) s, locate_runtime adv s))))))
  [("\\emp","",["(causp-frame)"])]
let and_causp_adv =
  List.concat_map (fun (en : Lxcn.t) -> let (w, fs) = en.Lxcn.syntactic_cat in match fs with
    | (CausP, Right) :: tl -> [{ en with Lxcn.syntactic_cat = (w, (CausPa, Right) :: tl) }]
    | _ -> [])
    (and_causp @ and_causp_prg @ and_causp_past @ and_causp_sg3 @ and_causp_trn @ and_causp_q_at [1])
(* D406: and_causp_att's rows with the frame-adverb conjunct on the right, `saw a wolf and immediately pretended to be lame' *)
let and_causp_att_adv =
  List.concat_map (fun (en : Lxcn.t) -> let (w, fs) = en.Lxcn.syntactic_cat in match fs with
    | (CausP, Right) :: tl -> [{ en with Lxcn.syntactic_cat = (w, (CausPa, Right) :: tl) }]
    | _ -> [])
    and_causp_att
(* D337: `after a while', after the contextual time as D140's `shortly'; the wait's length is not modelled *)
let after_while =
  makelexcat [(TmpNe,Right);(TmpAw,Cat)]
    (function _ -> Lambda (CF (I,TF), function _ -> Lambda (I, function i -> T ("Prec", [V "ithen"; i])))) [("a","",["a";"an"])]
  @ makelexcat [(TmpAw,Right);(AdvF,Cat)] (function _ -> Lambda (CF (I,TF), function p -> p)) [("after","",["after"])]

(* D293: `and' before yet/still, a vacuous specifier that only the particle coordinators below select *)
let and_w = makelexcat [(AndW,Cat)] (function z -> Name z) [("and","and",["and";"but"])]
(* D293: `p and yet q': a coordinator's twin spelled yet/still, AndW merged before the first conjunct; pi the particle of the closed second conjunct *)
let prt_coord ?(close = close_all_prt) qt entries =
  List.concat_map (fun (e : Lxcn.t) ->
    let ftrs = snd e.Lxcn.syntactic_cat in
    let rec ins seen = function
      | [] -> []
      | ((_, Right) as f) :: tl when seen -> (AndW, Right) :: f :: tl
      | ((_, Right) as f) :: tl -> f :: ins true tl
      | f :: tl -> f :: ins seen tl in
    makelexcat
      ~presup:(function z -> Lambda (qt, function q -> T (z, [close q])))
      (ins false ftrs)
      (function _ -> Lambda (qt, function q -> Lambda (E, function _ -> naiveapply e.Lxcn.expression q)))
      [("yet","Yet",["yet"]); ("still","Still",["still"])])
    entries
(* a closed second conjunct's pi binds the Voice-event and clause-event placeholders, as close_all_prt binds an open one's lambdas *)
let close_qclosed q = let ss = PV "ss_prt1" and s = V "s_prt2" in Ex (ss, Ex (s, causp_fill ss s q))
let and_prt =
  prt_coord (CF (PS, CF (S,TF))) (and_causp @ and_causp_prg @ and_causp_past @ and_causp_sg3 @ and_causp_trn)
  @ prt_coord (CF (S,TF)) (and_apred @ and_statp_cum)
  @ prt_coord ~close:close_qclosed TF (and_causp_q_at [0])
  @ prt_coord (CF (PS, CF (S,TF))) (and_causp_q_at [1])

(* D355: `p and so q', and_prt's shape spelled `so'; each conjunct closes its own event as co_close does, and cause relates the first's to the second's *)
let and_so =
  let sem = function _ -> Lambda (CF (PS, CF (S,TF)), function q -> Lambda (E, function _ ->
    Lambda (CF (PS, CF (S,TF)), function p -> Lambda (PS, function ee -> Lambda (S, function e ->
      let v1 = V (genevent 1) and v2 = V (genevent 1) in
      Ex (v1, Conj (Conj (naiveapply (naiveapply p ee) v1, T (coloc, [v1; e])),
        Ex (v2, Conj (Conj (naiveapply (naiveapply q ee) v2, T (coloc, [v2; e])), T ("cause", [Sing v1; v2])))))))))) in
  List.concat_map (fun (en : Lxcn.t) ->
    let rec ins seen = function
      | [] -> []
      | ((_, Right) as f) :: tl when seen -> (AndW, Right) :: f :: tl
      | ((_, Right) as f) :: tl -> f :: ins true tl
      | f :: tl -> f :: ins seen tl in
    makelexcat (ins false (snd en.Lxcn.syntactic_cat)) sem [("so","",["so"])])
    (and_causp @ and_causp_prg @ and_causp_past @ and_causp_sg3 @ and_causp_trn)

(* D367: `not only p but q', each co_sem coordinator's `but' with `not only' as an outer specifier; p and q at issue, as `but' is *)
let not_only = makelexcat [(OnlyW,Right);(NotOnly,Cat)] (function z -> Lambda (E, function _ -> Name z)) [("not","notonly",["not"])]
  @ makelexcat [(OnlyW,Cat)] (function z -> Name z) [("only","only",["only"])]
let but_not_only =
  let t = CF (PS, CF (S,TF)) in
  List.concat_map (fun (en : Lxcn.t) ->
    let rec ins = function
      | [] -> []
      | ((CausPco, Cat) as f) :: tl -> (NotOnly, Right) :: f :: tl
      | f :: tl -> f :: ins tl in
    makelexcat (ins (snd en.Lxcn.syntactic_cat))
      (function _ -> Lambda (t, function q -> Lambda (t, function p -> Lambda (E, function _ ->
         naiveapply (naiveapply en.Lxcn.expression q) p))))
      [("and","",["but"])])
    (and_causp @ and_causp_prg @ and_causp_past @ and_causp_sg3 @ and_causp_trn)

(* Voice* and Voice*_w selecting CausPco phrasally, where the ordinary entries select CausP by CRight *)
let vstar_co = makelexcat
[(CausPco,Right);(VB,MinusJoin);(VB,Join);(DP,Right);(LvP,Cat)]
(function z ->
  Lambda (PE, function xx ->
    Lambda (PS, function ee ->
      Un (V "x",
        Bicond (AtPlurPart (V "x", xx),
          Ex (V "se", Conj (AtPlurPart (V "se", ee), T (z, [V "se"; V "x"]))))))))
[("\\emp","Agent",["(voice*co)"])];;

(* Singular Voice for a coordinated complement: voice_hm selecting CausPco phrasally; the consumer, not the coordinator's type, gates the subject's number *)
let voice_co_sg = makelexcat
[(CausPco,Right);(VB,MinusJoin);(VB,Join);(DP,Right);(LvP,Cat)]
(function z -> Lambda (E, function x -> Lambda (S, function s -> T (z,[s;x]))))
[("\\emp","Agent",["(voice-co-sg)"])];;
(* D366: voice_co_sg checking the TRN a plain present coordination passes up, as voice_hm_trn does for one CausP *)
let voice_co_sg_t = makelexcat
[(CausPco,Right);(VB,MinusJoin);(VB,Join);(DP,Right);(TRN,SPos);(LvP,Cat)]
(function z -> Lambda (E, function x -> Lambda (S, function s -> T (z,[s;x]))))
[("\\emp","Agent",["(voice-co-sg)"])];;

let vstar_w_co = makelexcat
[(CausPco,Right);(VB,MinusJoin);(VB,Join);(DP,Right);(LvP,Cat)]
(function z ->
  Lambda (PE, function xx ->
    Lambda (PS, function ee ->
      Un (V "x",
        Impl (AtPlurPart (V "x", xx),
          Ex (V "se", Conj (AtPlurPart (V "se", ee), T (z, [V "se"; V "x"]))))))))
[("\\emp","Agent",["(voice*wco)"])];;

(* D326: the coordinated-complement Voices with voice_hm_att's and vstar_hm_att's licensor, so a to-infinitive conjunct's ATT is checked *)
let voice_co_att =
  let add l (e : Lxcn.t) = let (w, fs) = e.Lxcn.syntactic_cat in
    { e with Lxcn.syntactic_cat = (w, List.concat_map (fun f -> if f = (DP,Right) then [f; (l,SPos)] else [f]) fs) } in
  List.map (add ATT) voice_co_sg @ List.map (add ATTP) (vstar_co @ vstar_w_co)

(* Clause shapes for a connective that relates the clauses' own events, the stative <vv,t> included *)
let event_cond_shapes = [ CF (PS, CF (S,TF)); CF (S, CF (S,TF)); CF (PS, TF) ]
(* D120: `t' too, a clause closed by a quantified subject or a negation *)
let cond_shapes = event_cond_shapes @ [TF]

(* Finds a clause's topic time: only a free variable counts, and SubInt/ProperlyInside's first argument is preferred to Tau's; returns a list since `Some' is a gq constructor here *)
let index_search ?(matrix = false) hit =
  let rec go bound expr = match expr with
    | T _ -> (match hit expr with [V i] when List.mem i bound -> [] | l -> l)
    | Conj (a,b) | Disj (a,b) | Impl (a,b) | Bicond (a,b) ->
        (match go bound a with [] -> go bound b | l -> l)
    | (Ex (V w, _) | Un (V w, _)) when matrix && w <> "" && w.[0] = 'w' -> []
    | Ex (x, b) | Un (x, b) -> go (match x with V v | PV v -> v :: bound | _ -> bound) b
    (* a quantified subject's clause: the topic time is in the nuclear scope *)
    | D (_, x, _, b) | Com (_, x, _, b) | Num (_, x, _, b) -> go (match x with V v | PV v -> v :: bound | _ -> bound) b
    | Neg a -> go bound a
    | Lambda (t, f) -> go bound (f (make_dummy t))
    | _ -> [] in
  go []

let topic_atom ?matrix = index_search ?matrix (function
  | T (("SubInt" | "ProperlyInside"), [V i; _]) -> [V i] | _ -> [])
let tau_atom ?matrix = index_search ?matrix (function T ("Tau", [_; i]) -> [i] | _ -> [])
(* the perfect's topic time is in no SubInt and no Tau, only in the tense's relation to now *)
let anchor_atom ?matrix = index_search ?matrix (function
  | T ("Prec", [V i; Now]) | T ("Prec", [Now; V i]) | T ("SubInt", [Now; V i]) -> [V i] | _ -> [])

(* the matrix clause's index before any complement's; the whole form is searched only if the matrix has none *)
let tense_index expr =
  let search matrix = match topic_atom ~matrix expr with
    | [] -> (match tau_atom ~matrix expr with [] -> anchor_atom ~matrix expr | l -> l)
    | l -> l in
  match search true with [] -> search false | l -> l

(* existential_closure_top with a continuation: hands the innermost eventuality to k so a relation is stated inside the binder; a list, since `Some' is a gq constructor here *)
let rec close_k expr last k = match expr with
  | Lambda (PS, f) -> let v = PV (genplurevent 1) in Ex (v, close_k (f v) [v] k)
  | Lambda (S,  f) -> let v = V  (genevent 1)     in Ex (v, close_k (f v) [v] k)
  | e -> k e last

(* Causal adjunct `because'/`since', content domain only (Sweetser 1990); Sing because cause takes a plurality first (model class (iv)) *)
let because_clause =
  List.concat_map (fun t1 ->
    List.concat_map (fun t2 ->
      makelexcat
        [(ST,Right);(ST,Right);(ST,Cat)]
        (function _ -> Lambda (t1, function phi -> Lambda (t2, function psi ->
           (* phi is the because-clause (complement), psi the main clause (specifier) *)
           close_k psi [] (fun psi_body e_main ->
             close_k phi [] (fun phi_body e_sub ->
               match e_main, e_sub with
               | [em], [es] ->
                   Conj (Conj (psi_body, phi_body), T ("cause", [Sing es; em]))
               | _ -> Uncomposed)))))
        [("because","",["because"]);("since","",["since"])])
      event_cond_shapes)
    event_cond_shapes

(* D175: `because' inside an open clause, so a `that'-complement can hold it (narrow scope); the main event stays open for the closing head *)
let because_vp =
  List.concat_map (fun t1 ->
    List.concat_map (fun ev ->
      makelexcat
        [(ST,Right);(VP,Right);(VP,Cat)]
        (function _ -> Lambda (t1, function phi -> Lambda (CF (ev, CF (S, TF)), function psi ->
           Lambda (ev, function ee -> Lambda (S, function e ->
             close_k phi [] (fun phi_body e_sub ->
               match e_sub with
               | [es] -> Conj (naiveapply (naiveapply psi ee) e, Conj (phi_body, T ("cause", [Sing es; e])))
               | _ -> Uncomposed))))))
        [("because","",["because"])])
      [PS; S])
    event_cond_shapes

let when_clause =
  List.concat_map (fun t1 ->
    List.concat_map (fun t2 ->
      makelexcat
        [(ST,Right);(ST,Right);(ST,Cat)]
        (function _ -> Lambda (t1, function phi -> Lambda (t2, function psi ->
           (* phi is the when-clause (complement), psi the main clause (specifier) *)
           match tense_index phi, tense_index psi with
           | i_sub :: _, i_main :: _ ->
               Conj (Conj (existential_closure_top psi, existential_closure_top phi),
                     T ("SubInt", [i_main; i_sub]))
           | _ -> Uncomposed)))
        (* `while' shares when's containment, SubInt(main,sub): its durative sense; the concessive is not modelled *)
        [("when","",["when";"while"])])
      cond_shapes)
    cond_shapes

(* Preposed `when p, q': the same denotation, spelled as a phrase that adv_front fronts over the main clause *)
let when_pre =
  List.concat_map (fun t1 ->
    List.concat_map (fun t2 ->
      makelexcat
        [(ST,Right);(AdvCl,Cat)]
        (function _ -> Lambda (t1, function phi -> Lambda (t2, function psi ->
           match tense_index phi, tense_index psi with
           | i_sub :: _, i_main :: _ ->
               Conj (Conj (existential_closure_top psi, existential_closure_top phi),
                     T ("SubInt", [i_main; i_sub]))
           | _ -> Uncomposed)))
        [("when","",["when";"while"])])
      cond_shapes)
    cond_shapes

(* D400: `when next p, q' and `q when next p': when's denotation with Next on the when-clause's time, uninterpreted as First is (D379) *)
let when_next =
  List.concat_map (fun t1 ->
    makelexcat [(ST,Right);(NextS,Cat)] (function _ -> Lambda (t1, function phi -> phi)) [("next","",["next"])]
    @ List.concat_map (fun t2 ->
      let sem = function _ -> Lambda (t1, function phi -> Lambda (t2, function psi ->
           match tense_index phi, tense_index psi with
           | i_sub :: _, i_main :: _ ->
               Conj (Conj (existential_closure_top psi, existential_closure_top phi),
                     Conj (T ("SubInt", [i_main; i_sub]), T ("Next", [i_sub])))
           | _ -> Uncomposed)) in
      makelexcat [(NextS,Right);(ST,Right);(ST,Cat)] sem [("when","",["when"])]
      @ makelexcat [(NextS,Right);(AdvCl,Cat)] sem [("when","",["when"])])
      cond_shapes)
    cond_shapes

(* clause coordination at ST, where both conjuncts are complete: `when' without its temporal conjunct (D49's entry) *)
let and_clause =
  List.concat_map (fun t1 -> List.concat_map (fun t2 ->
    makelexcat [(ST,Right);(ST,Right);(ST,Cat)]
      (function _ -> Lambda (t1, function phi -> Lambda (t2, function psi ->
         Conj (existential_closure_top psi, existential_closure_top phi))))
      [("and","",["and";"but"])]) cond_shapes) cond_shapes

(* D362: a gapping remnant, a nominative DP and one complement (a PP, or an object DP); only and_gap selects GapR; the PP is applied so the chart key tells its readings apart *)
(* the KNom twin admits a pronoun remnant, as subject heads check K or KNom (D348) *)
let gap_rem =
  List.concat_map (fun xs ->
    makelexcat [(PP,Right);(DP,Right);(K,Pos);(GapR,Cat);(GapL,SMinus)]
      (function _ -> Lambda (CF (S,TF), function pp -> Lambda (xs, function x -> T ("GapPair", [x; naiveapply pp (V "s_gap")]))))
      [("\\emp","",["(gap-rem)"])]
    @ List.concat_map (fun ys ->
      makelexcat [(DP,Right);(KObj,Pos);(DP,Right);(K,Pos);(GapR,Cat);(GapL,SMinus)]
        (function _ -> Lambda (ys, function y -> Lambda (xs, function x -> T ("GapPair", [x; y]))))
        [("\\emp","",["(gap-rem-obj)"])]) [E; PE]) [E; PE]
  |> fun es -> es @ List.map (fun (e : Lxcn.t) -> let (w, fs) = e.Lxcn.syntactic_cat in
       { e with Lxcn.syntactic_cat = (w, List.map (fun f -> if f = (K,Pos) then (KNom,Pos) else f) fs) }) es
(* D362: `S and/but DP XP', the verb and auxiliary copied from S; the copy is built by Recognize.gap_resolve *)
let and_gap =
  List.concat_map (fun t1 ->
    makelexcat [(GapR,Right);(GapL,SPos);(ST,Right);(ST,Cat)]
      (function _ -> Lambda (TF, function r -> Lambda (t1, function psi -> T ("GapCopy", [r; psi]))))
      [("and","",["and";"but"])]) cond_shapes

(* D177: clausal `or', at ST only, where both disjuncts are closed propositions; the sub-clausal sites stay without it (see `and_apred') *)
let or_clause =
  List.concat_map (fun t1 -> List.concat_map (fun t2 ->
    makelexcat [(ST,Right);(ST,Right);(ST,Cat)]
      (function _ -> Lambda (t1, function phi -> Lambda (t2, function psi ->
         Disj (existential_closure_top psi, existential_closure_top phi))))
      [("or","",["or"])]) cond_shapes) cond_shapes
(* `either p or q': the same disjunction projecting OrP, which only `either' selects, so `either p' alone has no parse *)
let or_either =
  List.concat_map (fun t1 -> List.concat_map (fun t2 ->
    makelexcat [(ST,Right);(ST,Right);(OrP,Cat)]
      (function _ -> Lambda (t1, function phi -> Lambda (t2, function psi ->
         Disj (existential_closure_top psi, existential_closure_top phi))))
      [("or","",["or"])]) cond_shapes) cond_shapes
let either_head = makelexcat [(OrP,Right);(ST,Cat)] (function _ -> Lambda (TF, function p -> p)) [("either","",["either"])]

(* `after'/`before': when's two orders with precedence between the topic times in place of containment *)
let seq_rel word i_main i_sub = if word = "after" then T ("Prec", [i_sub; i_main]) else T ("Prec", [i_main; i_sub])
let seq_body word phi psi =
  match tense_index phi, tense_index psi with
  | i_sub :: _, i_main :: _ ->
      Conj (Conj (existential_closure_top psi, existential_closure_top phi), seq_rel word i_main i_sub)
  | _ -> Uncomposed
let seq_clause =
  List.concat_map (fun word -> List.concat_map (fun t1 -> List.concat_map (fun t2 ->
    makelexcat [(ST,Right);(ST,Right);(ST,Cat)]
      (function _ -> Lambda (t1, function phi -> Lambda (t2, function psi -> seq_body word phi psi)))
      [(word,"",[word])]) cond_shapes) cond_shapes) ["after"; "before"]
let seq_pre =
  List.concat_map (fun word -> List.concat_map (fun t1 -> List.concat_map (fun t2 ->
    makelexcat [(ST,Right);(AdvCl,Cat)]
      (function _ -> Lambda (t1, function phi -> Lambda (t2, function psi -> seq_body word phi psi)))
      [(word,"",[word])]) cond_shapes) cond_shapes) ["after"; "before"]

(* D283: `o' + noun is a vocative phrase, as `my' + noun is, without the possessive *)
let voc_o = makelexcat
[(N,Right);(VocDP,Cat)]
(function z -> Lambda (CF (E,TF), function p -> let x = gensingular 1 in Iota (x, apply p (V x))))
[("o","",["o"])];;

(* D510: `dear' + noun is a vocative phrase too *)
let dear_desc p = let x = gensingular 1 in Iota (x, Conj (apply p (V x), T ("Dear", [V x])))
let voc_dear = makelexcat [(N,Right);(VocDP,Cat)] (function _ -> Lambda (CF (E,TF), dear_desc)) [("dear","",["dear"])]

(* D283: a vocative before a root declarative (VocS, never embedded) or a question, D108's identity with the addressee; clause-final ones would double every `V my N' with an optional object *)
let voc_id d = Identity (V "xaddressee", d)
let vocative_st =
  List.concat_map (fun t ->
    makelexcat [(ST,Right);(VocDP,Right);(VocS,Cat)]
      (function _ -> Lambda (t, function psi -> Lambda (E, function d -> Conj (existential_closure_top psi, voc_id d))))
      [("\\emp","",["(vocative-st)"])]) cond_shapes
(* D510: after its clause `dear N' is no object, as `my N' may be; lib/recognize.ml's dear_voc_embedded keeps the clause at the root *)
let voc_dear_final =
  List.concat_map (fun t -> makelexcat [(N,Right);(ST,Right);(ST,Cat)]
    (function _ -> Lambda (CF (E,TF), function p -> Lambda (t, function psi -> Conj (existential_closure_top psi, voc_id (dear_desc p)))))
    [("dear","",["dear"])]) cond_shapes
let q_ty = CF (W, CF (W, TF))
let vocative_q =
  makelexcat [(QC,Right);(VocDP,Right);(QC,Cat)]
    (function _ -> Lambda (q_ty, function q -> Lambda (E, function d ->
       Lambda (W, function w -> Lambda (W, function w' -> Conj (naiveapply (naiveapply q w) w', voc_id d))))))
    [("\\emp","",["(vocative-q)"])]
  @ makelexcat [(N,Right);(QC,Right);(QC,Cat)]
    (function _ -> Lambda (CF (E,TF), function p -> Lambda (q_ty, function q ->
       Lambda (W, function w -> Lambda (W, function w' -> Conj (naiveapply (naiveapply q w) w', voc_id (dear_desc p)))))))
    [("dear","",["dear"])]

(* D384: plural `my' + noun as a vocative (poss_pl's description), before a root clause it is the plural addressee, as plural `you' *)
let voc_my_pl = makelexcat [(Npl,Right);(VocDP,Cat)]
  (function z -> Lambda (CF (E,TF), function p -> let xx = genplural 1 in
     PIota (xx, Un (V "x", Bicond (AtPlurPart (V "x", PV xx), Conj (apply p (V "x"), T ("poss", [V "x"; V z])))))))
  [("my","xspeaker",["my"])]
let vocative_st_pl =
  List.concat_map (fun t ->
    makelexcat [(ST,Right);(VocDP,Right);(VocS,Cat)]
      (function _ -> Lambda (t, function psi -> Lambda (PE, function dd ->
         Conj (existential_closure_top psi, Identity (PV "xxaddressees", dd)))))
      [("\\emp","",["(vocative-st-pl)"])]) cond_shapes
(* D500: a direct quote's `would' is a root one, so its world variable is renamed out of sot_would's reach *)
let root_would p = map_bottom_up (function
  | Un (V w, b) when w = would_world -> Un (V "w", subst_var (V would_world) (V "w") b)
  | e -> e) p
(* D384: a vocative and a root clause after a communicative verb: the clause is the saying's content and the vocative its addressee, inform's To *)
let voc_quote =
  List.concat_map (fun d -> List.concat_map (fun t ->
    makelexcat [(ST,Right);(VocDP,Right);(VocQ,Cat)]
      (function _ -> Lambda (t, function psi -> Lambda (d, function y ->
         let p = root_would (existential_closure_top psi) in
         if not (mentions_actual p) then Uncomposed else
         Lambda (S, function s -> let w = V "w" in
           Conj (T ("To", [s; y]), Un (w, Impl (T ("Con", [s; w]), at_world p w)))))))
      [("\\emp","",["(voc-quote)"])]) cond_shapes) [E; PE]
let say_voc =
  List.concat_map (fun (word, forms) ->
    makelexcat [(VocQ,RightB);(VB,Cat);(ATT,SMinus)]
      (function z -> Lambda (CF (S,TF), function q -> Lambda (S, function s -> Conj (T (z, [s]), naiveapply q s))))
      [(word, word, forms)]) communicative
let say_voc_pl = List.map (fun (e : Lxcn.t) -> let (w, fs) = e.Lxcn.syntactic_cat in
  { e with Lxcn.syntactic_cat = (w, List.map (fun f -> if f = (ATT, SMinus) then (ATTP, SMinus) else f) fs) }) say_voc

(* D283: `oh', `ah': contentless discourse particles before a clause, a question or an imperative *)
let interjection =
  List.concat_map (fun t -> makelexcat [(ST,Right);(VocS,Cat)] (function _ -> Lambda (t, function psi -> psi))
    [("oh","",["oh"]); ("ah","",["ah"])]) (cond_shapes @ [TF])
  @ makelexcat [(QC,Right);(QC,Cat)] (function _ -> Lambda (q_ty, function q -> q)) [("oh","",["oh"]); ("ah","",["ah"])]
  @ makelexcat [(JusP,Right);(JusP,Cat)] (function _ -> Lambda (CF (E,TF), function p -> p)) [("oh","",["oh"]); ("ah","",["ah"])]

(* D284: `before' under an imperative is non-veridical: no subordinate event whose runtime the commanded one fails to precede *)
let before_imp =
  List.concat_map (fun t ->
    makelexcat [(ST,Right);(JusP,Right);(JusP,Cat)]
      (function _ -> Lambda (t, function psi -> Lambda (CF (E,TF), function p -> Lambda (E, function x ->
         let body = naiveapply p x in
         match tense_index body with
         | i_main :: _ ->
             let j = V (geninterval 1) in
             let late = close_k psi [] (fun b ev -> match ev with
               | e :: _ -> Conj (b, Ex (j, Conj (T ("Tau", [e; j]), Neg (T ("Prec", [i_main; j])))))
               | [] -> Uncomposed) in
             (match late with Uncomposed -> Uncomposed | l -> Conj (body, Neg l))
         | _ -> Uncomposed))))
      [("before","",["before"])]) cond_shapes

(* clause-initial `but' and `and': each takes a finished clause and returns it; the link to prior discourse is not modelled *)
let but_front =
  List.concat_map (fun t -> makelexcat [(ST,Right);(ST,Cat)] (function _ -> Lambda (t, function psi -> psi))
    [("but","",["but"]); ("and","",["and"])]) (cond_shapes @ [TF])
(* D290: clause-initial yet is but_front's but *)
let yet_front =
  List.concat_map (fun t -> makelexcat [(ST,Right);(ST,Cat)] (function _ -> Lambda (t, function psi -> psi))
    [("yet","",["yet"])]) (cond_shapes @ [TF])

(* D178: historical necessity and possibility, fronted over a closed clause: every / some history agreeing with the actual one through now *)
let adv_modal =
  List.concat_map (fun t ->
    makelexcat [(ST,Right);(ST,Cat)]
      (function z -> Lambda (t, function psi ->
         let phi = existential_closure_top psi and h = V "w_h" in
         let through = T ("Agree", [world_actual; h; Now]) in
         if z = "Possibly" then Ex (h, Conj (through, at_world phi h)) else Un (h, Impl (through, at_world phi h))))
      [("necessarily","Necessarily",["necessarily"]); ("inevitably","Necessarily",["inevitably"]); ("possibly","Possibly",["possibly"])])
    (cond_shapes @ [TF])

(* D127: a closed clause has no event left to restrict, so a fronted temporal takes its tense index, the located event's time *)
let front_closed rel phi = match tense_index phi with i :: _ -> Conj (phi, rel i) | [] -> Uncomposed

(* clause-initial temporal adverbs: D68's conjunct on the clause's own event where the clause still abstracts it *)
let temporal_front =
  List.concat_map (fun ev ->
    List.concat_map (fun (word, rel) ->
      makelexcat [(ST,Right);(ST,Cat)]
        (function _ -> Lambda (CF (ev, CF (S, TF)), function psi ->
           Lambda (ev, function ee -> Lambda (S, function s ->
             let i = V "i_adv" in
             Conj (naiveapply (naiveapply psi ee) s, Ex (i, Conj (T ("Tau", [ee; i]), rel i)))))))
        [(word, "", [word])])
      temporal_adverbs)
    [PS; S]
  @ List.concat_map (fun (word, rel) ->
      makelexcat [(ST,Right);(ST,Cat)] (function _ -> Lambda (TF, function phi -> front_closed rel phi)) [(word, "", [word])])
    temporal_adverbs

(* D379: fronted `not long afterwards', afterwards's relation; the shortness is not modelled, as for `shortly' *)
let not_long_afterwards =
  let rel = List.assoc "afterwards" temporal_adverbs in
  makelexcat [(NlaLong,Cat)] (function z -> Name z) [("long","long",["long"])]
  @ makelexcat [(NlaLong,Right);(NlaNot,Cat)] (function _ -> Lambda (E, function x -> x)) [("not","",["not"])]
  @ List.concat_map (fun ev ->
      makelexcat [(ST,Right);(NlaNot,Right);(ST,Cat)]
        (function _ -> Lambda (CF (ev, CF (S, TF)), function psi -> Lambda (E, function _ ->
           Lambda (ev, function ee -> Lambda (S, function s ->
             let i = V "i_adv" in
             Conj (naiveapply (naiveapply psi ee) s, Ex (i, Conj (T ("Tau", [ee; i]), rel i))))))))
        [("afterwards","",["afterwards"])]) [PS; S]
  @ makelexcat [(ST,Right);(NlaNot,Right);(ST,Cat)]
      (function _ -> Lambda (TF, function phi -> Lambda (E, function _ -> front_closed rel phi))) [("afterwards","",["afterwards"])]

(* D125: `at last', `at once': D110's relation, after the contextual time; finality and immediacy are not modelled *)
let at_temporal_rel i = T ("Prec", [V "ithen"; i])
let at_temporal_noun = makelexcat [(TmpX,Cat)]
  (function _ -> Lambda (I, function i -> at_temporal_rel i))
  [("last","",["last"]); ("once","",["once"])]
let at_temporal =
  makelexcat [(TmpX,Right);(AdvF,Cat)] (function _ -> Lambda (CF (I,TF), function p -> p)) [("at","",["at"])]
(* the fronted order, overt so only its sentences pay: `last'/`once' takes the clause on its right, `at' takes that *)
let at_temporal_front =
  List.concat_map (fun ev ->
    makelexcat [(ST,Right);(TmpY,Cat)]
      (function _ -> Lambda (CF (ev, CF (S, TF)), function psi -> Lambda (ev, function ee -> Lambda (S, function s ->
         let i = V "i_adv" in Conj (naiveapply (naiveapply psi ee) s, Ex (i, Conj (T ("Tau", [ee; i]), at_temporal_rel i)))))))
      [("last","",["last"]); ("once","",["once"])]
    @ makelexcat [(TmpY,Right);(ST,Cat)] (function _ -> Lambda (CF (ev, CF (S, TF)), function p -> p)) [("at","",["at"])])
    [PS; S]
  @ makelexcat [(ST,Right);(TmpY,Cat)] (function _ -> Lambda (TF, function phi -> front_closed at_temporal_rel phi))
      [("last","",["last"]); ("once","",["once"])]
  @ makelexcat [(TmpY,Right);(ST,Cat)] (function _ -> Lambda (TF, function p -> p)) [("at","",["at"])]

(* D140: `in vain', the event's futility an uninterpreted predicate of it; `in' takes only this noun here *)
let in_vain = makelexcat [(VainX,Cat)] (function _ -> Lambda (S, function e -> T ("Vain", [e]))) [("vain","",["vain"])]
  @ makelexcat [(VainX,Right);(AdvP,Cat)] (function _ -> Lambda (CF (S,TF), function p -> p)) [("in","",["in"])]
(* D127: bare-NP adverbials. A temporal noun is a property of intervals; the determiner fixes the relation to the event *)
let tmp_nouns = ["day"; "night"; "morning"; "evening"; "winter"; "summer"; "hour"; "time"; "year"]
(* frame: the runtime lies inside the interval; extent: the interval lies inside the runtime *)
let tmp_rel_frame e i = let j = V "i_adv" in Ex (j, Conj (T ("Tau", [e; j]), T ("SubInt", [j; i])))
let tmp_rel_extent e i = let j = V "i_adv" in Ex (j, Conj (T ("Tau", [e; j]), T ("SubInt", [i; j])))
let tmp_det_ex p q = let i = V "i_frame" in Ex (i, Conj (naiveapply p i, naiveapply q i))
let tmp_det_def p q = naiveapply q (Iota ("i_def", naiveapply p (V "i_def")))
(* `next P': the first P-interval after the contextual time *)
let tmp_next p = Lambda (I, function i -> let k = V "i_next" in
  Conj (naiveapply p i, Conj (T ("Prec", [V "ithen"; i]),
    Neg (Ex (k, Conj (naiveapply p k, Conj (T ("Prec", [V "ithen"; k]), T ("Prec", [k; i]))))))))
let tmp_noun = makelexcat [(TmpN,Cat)] (function z -> Lambda (I, function i -> T (z, [i])))
  (List.map (fun w -> (w, w, [w])) tmp_nouns)
let tmp_while = makelexcat [(TmpNe,Cat)] (function _ -> Lambda (I, function i -> T ("while", [i]))) [("while","",["while"])]
let tmp_mods =
  makelexcat [(TmpN,Right);(TmpNm,Cat)] (function _ -> Lambda (CF (I,TF), tmp_next))
    [("next","",["next"]); ("following","",["following"])]
  @ List.concat_map (fun c -> makelexcat [(c,Right);(c,Cat)]
      (function _ -> Lambda (CF (I,TF), function p -> Lambda (I, function i -> Conj (naiveapply p i, T ("Long", [i])))))
      [("long","",["long"])]) [TmpN; TmpNe]
let tmp_adv shape det rel rows = makelexcat [(shape,Right);(AdvP,Cat)]
  (function _ -> Lambda (CF (I,TF), function p -> Lambda (S, function e -> det p (Lambda (I, function i -> rel e i))))) rows
(* `every day' is not built: with the tense index identified with the runtime, each day's event would share one runtime *)
(* D271: a frame NP is a condition on the runtime j, as adv_temporal is; extents stay event predicates at VB *)
let tmp_adv_frame shape det rows = makelexcat [(shape,Right);(AdvF,Cat)]
  (function _ -> Lambda (CF (I,TF), function p -> Lambda (I, function j -> det p (Lambda (I, function i -> T ("SubInt", [j; i])))))) rows
let tmp_adverbials =
  tmp_adv_frame TmpN tmp_det_ex [("one","",["one"])]
  @ tmp_adv_frame TmpN tmp_det_def [("that","",["that"]); ("this","",["this"])]
  @ tmp_adv_frame TmpNm tmp_det_def [("the","",["the"])]
  @ tmp_adv TmpN tmp_det_ex tmp_rel_extent [("all","",["all"])]
  @ List.concat_map (fun c -> tmp_adv c tmp_det_ex tmp_rel_extent [("a","",["a";"an"])]) [TmpN; TmpNe]
(* fronted frames, overt as D125's are: the noun takes the clause, and the determiner is passed in to it *)
let tmp_detty = CF (CF (I,TF), CF (CF (I,TF), TF))
let tmp_det_expr det = Lambda (CF (I,TF), function p -> Lambda (CF (I,TF), function q -> det p q))
let tmp_front_frame z det locate = naiveapply (naiveapply det (Lambda (I, function i -> T (z, [i])))) (Lambda (I, locate))
let tmp_front =
  List.concat_map (fun (clause, restrict) ->
    let takes_noun shape det rows = makelexcat [(shape,Right);(ST,Cat)]
      (function _ -> Lambda (CF (tmp_detty, clause), function x -> naiveapply x (tmp_det_expr det))) rows in
    makelexcat [(ST,Right);(TmpF,Cat)]
      (function z -> Lambda (clause, function psi -> Lambda (tmp_detty, function det -> restrict psi z det)))
      (List.map (fun w -> (w, w, [w])) tmp_nouns)
    @ makelexcat [(TmpF,Right);(TmpFm,Cat)]
      (function _ -> Lambda (CF (tmp_detty, clause), function x -> Lambda (tmp_detty, function det ->
         naiveapply x (Lambda (CF (I,TF), function p -> Lambda (CF (I,TF), function q ->
           naiveapply (naiveapply det (tmp_next p)) q))))))
      [("next","",["next"]); ("following","",["following"])]
    @ takes_noun TmpF tmp_det_ex [("one","",["one"])]
    @ takes_noun TmpF tmp_det_def [("that","",["that"]); ("this","",["this"])]
    @ takes_noun TmpFm tmp_det_def [("the","",["the"])])
    (List.map (fun ev -> (CF (ev, CF (S, TF)), fun psi z det ->
        Lambda (ev, function ee -> Lambda (S, function s ->
          Conj (naiveapply (naiveapply psi ee) s, tmp_front_frame z det (fun k -> tmp_rel_frame ee k)))))) [PS; S]
     @ [(TF, fun phi z det -> front_closed (fun i -> tmp_front_frame z det (fun k -> T ("SubInt", [i; k]))) phi)])

(* D130: locative `there', the event at a place the context supplies, a free variable as a deictic pronoun is *)
let there_rel s = T ("At", [s; V "xthere"])
let adv_there = makelexcat [(AdvP,Cat)] (function _ -> Lambda (S, there_rel)) [("there","",["there"])]
let there_front =
  List.concat_map (fun ev -> makelexcat [(ST,Right);(ST,Cat)]
    (function _ -> Lambda (CF (ev, CF (S, TF)), function psi ->
       Lambda (ev, function ee -> Lambda (S, function s -> Conj (naiveapply (naiveapply psi ee) s, there_rel s)))))
    [("there","",["there"])]) [PS; S]

(* a fronted verbal PP, `in the agony of death the bird exclaimed': it conjoins with the clause's caused event, as pp_adjoin does inside VB *)
let pp_front =
  List.concat_map (fun ev -> makelexcat [(ST,Right);(PP,Right);(ST,Cat)]
    (function _ -> Lambda (CF (ev, CF (S,TF)), function psi -> Lambda (CF (S,TF), function pp ->
       Lambda (ev, function ee -> Lambda (S, function s -> Conj (naiveapply (naiveapply psi ee) s, naiveapply pp s))))))
    [("\\emp","",["(pp-front)"])]) [PS; S]

(* the null head that puts an AdvCl in its specifier and passes the main clause through, so the AdvCl applies to it by type *)
let adv_front =
  List.concat_map (fun t2 ->
    makelexcat ~herit:Defer
      [(ST,Right);(AdvCl,Right);(ST,Cat)]
      (function _ -> Lambda (t2, function psi -> psi))
      [("\\emp","",["(adv-front)"])])
    cond_shapes

(* D381: adv_front's pass-through at TP and TPco, so an AdvCl sits after the subject, which raises past it to agrs *)
let adv_medial =
  List.concat_map (fun c -> List.concat_map (fun t2 ->
    makelexcat ~herit:Defer
      [(c,Right);(AdvCl,Right);(c,Cat)]
      (function _ -> Lambda (t2, function psi -> psi))
      [("\\emp","",["(adv-medial)"])]) cond_shapes) [TP; TPco]

(* D382: a fronted PP over a closed clause: pp_front's predication of the located event, stated inside its binder; never under a negation *)
exception No_located_event
let rec pp_on_located pp f = match f with
  | Ex (v, b) when List.mem (T ("Wld", [v; world_actual])) (conj_leaves_s b) -> Ex (v, Conj (b, naiveapply pp v))
  | Ex (v, b) -> Ex (v, pp_on_located pp b)
  | D (q, x, r, b) -> D (q, x, r, pp_on_located pp b)
  | Num (n, x, r, b) -> Num (n, x, r, pp_on_located pp b)
  | Un (x, Impl (r, b)) -> Un (x, Impl (r, pp_on_located pp b))
  (* a plural subject's restrictor and scope: the PP goes to the one side that holds a located event, else it is refused *)
  | Conj (a, b) ->
      (match (try [pp_on_located pp a] with No_located_event -> []), (try [pp_on_located pp b] with No_located_event -> []) with
       | [a'], [] -> Conj (a', b) | [], [b'] -> Conj (a, b') | _ -> raise No_located_event)
  | _ -> raise No_located_event
and conj_leaves_s e = match e with Conj (a, b) -> conj_leaves_s a @ conj_leaves_s b | e -> [e]
let pp_front_closed = makelexcat [(ST,Right);(PP,Right);(ST,Cat)]
  (function _ -> Lambda (TF, function phi -> Lambda (CF (S,TF), function pp ->
     try pp_on_located pp phi with No_located_event -> Uncomposed)))
  [("\\emp","",["(pp-front-closed)"])]

(* D397: a fronted event adverb, `early the fox relaxed': pp_front's and pp_front_closed's sites with AdvP for PP *)
let much_adv adv = let g = (try readableLF (naiveapply adv (V "s_frq")) with _ -> "") and k = "Meas(Much," in
  let n = String.length k in let rec go i = i + n <= String.length g && (String.sub g i n = k || go (i + 1)) in go 0
(* `much' and `very much' do not front *)
let adv_front_ev =
  List.concat_map (fun ev -> makelexcat [(ST,Right);(AdvP,Right);(ST,Cat)]
    (function _ -> Lambda (CF (ev, CF (S,TF)), function psi -> Lambda (CF (S,TF), function adv -> if much_adv adv then Uncomposed else
       Lambda (ev, function ee -> Lambda (S, function s -> Conj (naiveapply (naiveapply psi ee) s, naiveapply adv s))))))
    [("\\emp","",["(adv-front-ev)"])]) [PS; S]
  @ makelexcat [(ST,Right);(AdvP,Right);(ST,Cat)]
      (function _ -> Lambda (TF, function phi -> Lambda (CF (S,TF), function adv -> if much_adv adv then Uncomposed else
         try pp_on_located adv phi with No_located_event -> Uncomposed)))
      [("\\emp","",["(adv-front-ev-closed)"])]
(* D397: two event adverbs as one, both predicates of the one event, as and_apred is of one state *)
let and_advp = makelexcat [(AdvP,Right);(AdvP,Right);(AdvP,Cat)]
  (function _ -> Lambda (CF (S,TF), function q -> Lambda (CF (S,TF), function p ->
     Lambda (S, function e -> Conj (naiveapply p e, naiveapply q e)))))
  [("and","",["and"])]

(* D356: the material if takes no counterfactual consequent; an overt if with `would have' is D188's cf_if *)
let counterfactual_consequent psi = try any_node (function T ("Closer", [_; V ("w_pf2" | "w_cf2"); _]) -> true | _ -> false) (existential_closure_top psi) with _ -> false
(* D464: rewrites a closed clause along its own spine, never into a world quantifier's scope, a term, or (restr) an indefinite's restrictor *)
let rec on_spine ?(restr=false) f e =
  let go = on_spine ~restr f in
  let starts c = function V n | PV n -> n <> "" && n.[0] = c | _ -> false in
  match f e with
  | Stdlib.Option.Some e' -> e'
  | Stdlib.Option.None ->
    match e with
    | Ex (v, _) | Un (v, _) when starts 'w' v -> e
    | Ex (v, Conj (r, b)) when not restr && starts 'x' v -> Ex (v, Conj (r, go b))
    | Ex (v, b) -> Ex (v, go b)
    | Un (v, Impl (r, b)) -> Un (v, Impl (r, go b))
    | D (q, x, r, b) -> D (q, x, r, go b)
    | Com (q, x, r, b) -> Com (q, x, r, go b)
    | Num (n, x, r, b) -> Num (n, x, r, go b)
    | Conj (a, b) -> Conj (go a, go b)
    | Disj (a, b) -> Disj (go a, go b)
    | Neg a -> Neg (go a)
    | _ -> e
(* the past tense of `if p' is fake: not before now; a past perfect is past already and keeps it. None if the clause is not past *)
let fake_past p =
  let pasts = ref [] and perfs = ref [] in
  ignore (on_spine (function
    | T ("Prec", [V t; Now]) -> pasts := t :: !pasts; Stdlib.Option.None
    | T ("Prec", [_; V t]) -> perfs := t :: !perfs; Stdlib.Option.None
    | _ -> Stdlib.Option.None) p);
  if !pasts = [] then Stdlib.Option.None else
  Stdlib.Option.Some (on_spine (function
    | T ("Prec", [V t; Now]) as a when not (List.mem t !perfs) -> Stdlib.Option.Some (Neg a)
    | _ -> Stdlib.Option.None) p)
(* `would' without its own Acc: the prejacent's event takes the modal state's world, and its tense with Now replaced by [later] *)
let is_would m = function Un (V w, Impl (T ("Acc", [e; _]), _)) -> w = would_world && e = m | _ -> false
let drop_would ~later m b =
  let leaves = conj_leaves_s b in
  let mentions l = any_node (fun x -> x = m) l in
  let own = match List.find_map (function T ("Wld", [e; w]) when e = m -> Stdlib.Option.Some w | _ -> Stdlib.Option.None) leaves with
    | Stdlib.Option.Some w -> w | Stdlib.Option.None -> world_actual in
  let tense = List.filter (fun l -> mentions l && not (is_would m l) && (match l with T ("Wld", _) -> false | _ -> true)) leaves in
  let open_at inner =
    let stative e = any_node (function AtPlurPart (x, _) -> x = e | _ -> false) inner in
    let at e = List.map (map_bottom_up (fun y -> match y with
      | T ("Within", [i; tt]) when stative e -> T ("SubInt", [tt; i]) | y -> if y = m then e else y)) tense in
    on_spine ~restr:true (function
      | T ("Wld", [e; V w]) when w = would_world -> Stdlib.Option.Some (conj_or (T ("Wld", [e; own])) (T ("Wld", [e; own]) :: at e))
      | _ -> Stdlib.Option.None) inner in
  conj_or (Identity (m, m)) (List.filter_map (fun l ->
    if is_would m l then (match l with Un (_, Impl (_, inner)) -> Stdlib.Option.Some (open_at inner) | _ -> Stdlib.Option.None)
    else if mentions l then Stdlib.Option.None
    else Stdlib.Option.Some (map_bottom_up (function T ("SubInt", [Now; V t]) -> later (V t) | y -> y) l)) leaves)
(* root `would' in a conditional's consequent, not before now. None if the clause's modal is not `would' *)
let open_would q =
  let hit = ref false in
  let q' = on_spine (function
    | Ex (m, b) when List.exists (is_would m) (conj_leaves_s b) ->
        hit := true; Stdlib.Option.Some (drop_would ~later:(fun t -> Neg (T ("Prec", [t; Now]))) m b)
    | _ -> Stdlib.Option.None) q in
  if !hit then Stdlib.Option.Some q' else Stdlib.Option.None

(* D500: in the content of an attitude event s, whose world restrictor T (rel, [s; w]) names it, `would V' puts V after s, and `would have V-en' is anchored at s *)
let att_rels = ["Con"; "Dox"; "Epi"; "Bst"; "Ful"; "Pret"; "Fel"]
let () = sot_would := fun body ->
  let targets = [V would_world; V "w_pf2"] in
  if not (any_node (fun x -> List.mem x targets) body) then body else
  let after s rel t = let i = V "i_att" in Ex (i, Conj (T ("Tau", [s; i]), rel i t)) in
  let prec i t = T ("Prec", [i; t]) and within i t = T ("SubInt", [i; t]) in
  (* an attitude event with its own present or future tense anchors nothing *)
  let nonpast = let taus = ref [] and ins = ref [] and tts = ref [] in
    ignore (map_bottom_up (fun x -> (match x with
      | T ("Tau", [s; i]) -> taus := (s, i) :: !taus
      | T ("SubInt", [Now; t]) | T ("Prec", [Now; t]) -> tts := t :: !tts
      | T (("Within" | "ProperlyInside" | "SubInt"), [i; t]) -> ins := (i, t) :: (t, i) :: !ins
      | _ -> ()); x) body);
    fun s -> List.exists (fun (s', i) -> s' = s && List.exists (fun (i', t) -> i' = i && List.mem t !tts) !ins) !taus in
  let att_event w b = List.find_map (function T (r, [s; w']) when w' = w && List.mem r att_rels -> Stdlib.Option.Some s | _ -> Stdlib.Option.None)
    (conj_leaves_s (match b with Impl (r, _) -> r | b -> b)) in
  let wants inner = let hit = ref false in
    ignore (on_spine (function T ("want", _) -> hit := true; Stdlib.Option.None | _ -> Stdlib.Option.None) inner); !hit in
  let closest = any_node (function T ("Closer", [_; V "w_pf2"; _]) -> true | _ -> false) in
  let rec go att e =
    let g = go att in
    match e, att with
    | (Ex (V w as v, b) | Un (V w as v, b)), _ when w <> "" && w.[0] = 'w' ->
        let att = (match att_event v b with
          | Stdlib.Option.None -> att
          | Stdlib.Option.Some s when nonpast s -> Stdlib.Option.None
          | here -> here) in
        (match e with Ex _ -> Ex (v, go att b) | _ -> Un (v, go att b))
    | Ex (m, b), Stdlib.Option.Some s when List.exists (fun l -> is_would m l && not (match l with Un (_, Impl (_, i)) -> wants i | _ -> false)) (conj_leaves_s b) ->
        drop_would ~later:(after s prec) m (g b)
    | Ex (m, b), Stdlib.Option.Some s when List.exists (function Un (V "w_pf", Impl (r, _)) -> closest r | _ -> false) (conj_leaves_s b) ->
        Ex (m, conj_or b (List.map (function T ("SubInt", [Now; V t]) -> after s within (V t) | l -> g l) (conj_leaves_s b)))
    | _ ->
      match e with
      | Ex (v, b) -> Ex (v, g b) | Un (v, b) -> Un (v, g b)
      | Conj (a, b) -> Conj (g a, g b) | Disj (a, b) -> Disj (g a, g b) | Impl (a, b) -> Impl (g a, g b) | Bicond (a, b) -> Bicond (g a, g b)
      | Neg a -> Neg (g a) | D (q, x, r, b) -> D (q, x, g r, g b) | Com (q, x, r, b) -> Com (q, x, g r, g b) | Num (n, x, r, b) -> Num (n, x, g r, g b)
      | T (n, args) -> T (n, List.map g args) | Iota (x, p) -> Iota (x, g p) | PIota (x, p) -> PIota (x, g p)
      | Sing a -> Sing (g a) | AtPlurPart (a, b) -> AtPlurPart (g a, g b) | _ -> e in
  go Stdlib.Option.None body
(* an adjunct joined above the tense, rewritten if the main clause is past *)
let sot_under main p =
  let past = ref false in
  ignore (on_spine (function T ("Prec", [_; Now]) -> past := true; Stdlib.Option.None | _ -> Stdlib.Option.None) main);
  if !past then !sot_would p else p
(* q at every closest p-world (Lewis 1973, the limit assumption) *)
let cf_at w v p q = Un (w, Impl (Conj (p w, Neg (Ex (v, Conj (p v, T ("Closer", [world_actual; v; w]))))), at_world q w))
let closest_worlds w v p q = cf_at w v (at_world p) q
(* the closed `if phi, psi', with the antecedent as the filter wants it: Lewis's for past + `would', else material *)
let if_body phi psi =
  let p = existential_closure_top phi and q = existential_closure_top psi in
  match fake_past p with
  | Stdlib.Option.None -> (p, Impl (p, q))
  | Stdlib.Option.Some p' -> (match open_would q with
      | Stdlib.Option.None -> (p, Impl (p, q))
      | Stdlib.Option.Some q' -> (p', closest_worlds (V "w_cp") (V "w_cp2") p' q'))
let if_filter phi_a = Filter (fun psi_a psi_pi -> match psi_pi with
  (* Karttunen: p -> T is T, so an unpresupposing consequent leaves nothing to filter *)
  | Top -> Top
  | _ -> Impl (fst (if_body phi_a psi_a), psi_pi))
(* Conditional `psi if phi': Stage captures the antecedent, and Filter puts the consequent's presupposition under its at-issue content *)
let conditional =
  List.concat_map (fun t1 ->
    List.concat_map (fun t2 ->
      makelexcat
        ~herit:(Stage if_filter)
        [(ST,Right);(ST,Right);(ST,Cat)]
        (function z -> Lambda (t1, function phi -> Lambda (t2, function psi ->
           if counterfactual_consequent psi then Uncomposed else snd (if_body phi psi))))
        [("if","",["if"])])
      cond_shapes)
    cond_shapes;;

(* D135: the preposed `if p, q'; D64's Filter fires because adv_front defers its clause's pi to it *)
let if_pre =
  List.concat_map (fun t1 ->
    List.concat_map (fun t2 ->
      makelexcat
        ~herit:(Stage if_filter)
        [(ST,Right);(AdvCl,Cat)]
        (function z -> Lambda (t1, function phi -> Lambda (t2, function psi ->
           if counterfactual_consequent psi then Uncomposed else snd (if_body phi psi))))
        [("if","",["if"])])
      cond_shapes)
    cond_shapes;;

(* D188: Lewis's counterfactual: the consequent holds at every closest antecedent world; Closer(w, w1, w2) is w1 strictly more similar to w than w2 *)
let cf_body phi psi = closest_worlds (V "w_cf") (V "w_cf2") (existential_closure_top phi) (existential_closure_top psi)
let cf_if =
  List.concat_map (fun t1 ->
    List.concat_map (fun t2 ->
      makelexcat [(ST,Right);(ST,Right);(CFM,SPos);(ST,Cat)]
        (function _ -> Lambda (t1, function phi -> Lambda (t2, function psi -> cf_body phi psi)))
        [("if","",["if"])])
      cond_shapes)
    cond_shapes

(* `q unless p' is `q if not p': the antecedent negated in the at-issue coordinate and in the filter *)
let unless_clause =
  List.concat_map (fun t1 ->
    List.concat_map (fun t2 ->
      makelexcat
        ~herit:(Stage (fun phi_a ->
                  Filter (fun _ psi_pi -> match psi_pi with
                    | Top -> Top
                    | _ -> Impl (Neg (existential_closure_top phi_a), psi_pi))))
        [(ST,Right);(ST,Right);(ST,Cat)]
        (function z -> Lambda (t1, function phi -> Lambda (t2, function psi ->
           Impl (Neg (existential_closure_top phi), existential_closure_top psi))))
        [("unless","",["unless"])])
      cond_shapes)
    cond_shapes;;

(* `q though p' asserts both; the contrast is a conventional implicature and is not modelled *)
let though_clause =
  List.concat_map (fun t1 ->
    List.concat_map (fun t2 ->
      makelexcat
        [(ST,Right);(ST,Right);(ST,Cat)]
        (function z -> Lambda (t1, function phi -> Lambda (t2, function psi ->
           Conj (existential_closure_top psi, existential_closure_top phi))))
        [("though","",["though";"although"])])
      cond_shapes)
    cond_shapes;;

(* D353: clausal `psi for phi' asserts both; reason(phi, psi) between the closed propositions is not-at-issue (Sweetser 1990: epistemic, not content-domain cause) *)
let for_clause =
  List.concat_map (fun t1 ->
    List.concat_map (fun t2 ->
      makelexcat
        ~presup:(function _ -> Lambda (t1, function phi -> Lambda (t2, function psi ->
           T ("reason", [existential_closure_top phi; existential_closure_top psi]))))
        [(ST,Right);(ST,Right);(ST,Cat)]
        (function _ -> Lambda (t1, function phi -> Lambda (t2, function psi ->
           Conj (existential_closure_top psi, existential_closure_top phi))))
        [("for","",["for"])])
      cond_shapes)
    cond_shapes;;

(* D293: `even' before a subordinator, a vacuous specifier that only the concessive twins below select *)
let even_w = makelexcat [(EvenW,Cat)] (function z -> Name z) [("even","even",["even"])]
(* D293: `psi even though/if/when phi': the subordinator's meaning at issue, EvenW merged after phi, Even(phi) in pi *)
let even_sub =
  List.concat_map (fun t1 ->
    List.concat_map (fun t2 ->
      let pi = function z -> Lambda (t1, function phi -> T (z, [existential_closure_top phi])) in
      let sem body = function _ -> Lambda (t1, function phi -> Lambda (E, function _ -> Lambda (t2, function psi -> body phi psi))) in
      let though_b phi psi = Conj (existential_closure_top psi, existential_closure_top phi) in
      let if_b phi psi = snd (if_body phi psi) in
      let when_b phi psi = match tense_index phi, tense_index psi with
        | i_sub :: _, i_main :: _ ->
            Conj (Conj (existential_closure_top psi, existential_closure_top phi), T ("SubInt", [i_main; i_sub]))
        | _ -> Uncomposed in
      List.concat_map (fun (body, words) ->
        makelexcat ~presup:pi [(ST,Right);(EvenW,Right);(ST,Right);(ST,Cat)] (sem body) words
        @ makelexcat ~presup:pi [(ST,Right);(EvenW,Right);(AdvCl,Cat)] (sem body) words)
        [ (though_b, [("though","Even",["though";"although"])]);
          (if_b, [("if","Even",["if"])]);
          (when_b, [("when","Even",["when"])]) ])
      cond_shapes)
    cond_shapes;;

(* D375: vacuous specifier words, each selected only by its own subordinator below, as even_w is *)
let sub_w = makelexcat [(NowW,Cat)] (function z -> Name z) [("now","now",["now"])]
  @ makelexcat [(SoW,Cat)] (function z -> Name z) [("so","so",["so"])]
  @ makelexcat [(SoonW,Cat)] (function z -> Name z) [("soon","soon",["soon"])]
  @ makelexcat [(SoonW,Right);(AsSoonW,Cat)] (function _ -> Lambda (E, function n -> n)) [("as","",["as"])]
(* D375: a subordinator spelled with a specifier word, preposed (AdvCl, which adv_front fronts) and postposed, as even_sub *)
let sub_with_w ?(pre=true) ?(post=true) ?(t1s=cond_shapes) ?(t2s=cond_shapes) w body words =
  List.concat_map (fun t1 -> List.concat_map (fun t2 ->
    let sem = function _ -> Lambda (t1, function phi -> Lambda (E, function _ -> Lambda (t2, function psi -> body phi psi))) in
    (if post then makelexcat [(ST,Right);(w,Right);(ST,Right);(ST,Cat)] sem words else [])
    @ (if pre then makelexcat [(ST,Right);(w,Right);(AdvCl,Cat)] sem words else [])) t2s) t1s
(* D375: `as soon as': after's precedence of the topic times plus an uninterpreted immediacy, Soon(main, sub), as just_as adds Exact *)
let as_soon_as = sub_with_w AsSoonW (fun phi psi -> match tense_index phi, tense_index psi with
  | i_sub :: _, i_main :: _ ->
      Conj (Conj (existential_closure_top psi, existential_closure_top phi),
            Conj (T ("Prec", [i_sub; i_main]), T ("Soon", [i_main; i_sub])))
  | _ -> Uncomposed) [("as","",["as"])]
(* D375: `now that' is because/since's content-domain cause; that the reason holds at the topic time is not modelled *)
let cause_body ~sub_causes phi psi =
  close_k psi [] (fun psi_body e_main -> close_k phi [] (fun phi_body e_sub ->
    match e_main, e_sub with
    | [em], [es] -> Conj (Conj (psi_body, phi_body), if sub_causes then T ("cause", [Sing es; em]) else T ("cause", [Sing em; es]))
    | _ -> Uncomposed))
let now_that = sub_with_w ~t1s:event_cond_shapes ~t2s:event_cond_shapes NowW (cause_body ~sub_causes:true) [("that","",["that"])]
(* D375: `so that': purpose, the clause true in the main event's goal worlds (purp_adjoin's Pur), and result, because's cause reversed *)
(* D394: the purpose reading needs a root modal's Acc in the clause; will and shall are tenses and carry none *)
let so_that_purpose phi psi =
  if not (try any_node (function T ("Acc", _) -> true | _ -> false) (existential_closure_top phi) with _ -> false) then Uncomposed else
  close_k psi [] (fun psi_body e_main -> match e_main with
    | [em] -> let w = V "w_so" in Conj (psi_body, Un (w, Impl (T ("Pur", [em; w]), at_world (existential_closure_top phi) w)))
    | _ -> Uncomposed)
let so_that = sub_with_w ~pre:false ~t2s:event_cond_shapes SoW so_that_purpose [("that","",["that"])]
  @ sub_with_w ~pre:false ~t1s:event_cond_shapes ~t2s:event_cond_shapes SoW (cause_body ~sub_causes:false) [("that","",["that"])]

(* Relative clauses: a null operator with (K,Minus) and (WH,Minus) denotes `xrel', which the relativizer abstracts after closing the clause's events *)
let rel_op = makelexcat
[(DP,Cat);(K,Minus);(WH,Minus)]
(function z -> V "xrel")
[("\\emp","",["(rel-op)"])];;

(* One source for the PS and S relativizers; there is no null relativizer: a null head the SMC cannot bound keeps the chart from terminating *)
let relativizer_at ev = makelexcat
[(VP,Right);(WH,Pos);(RC,Cat)]
(function z -> Lambda (CF (ev, CF (S,TF)), function p ->
   Lambda (E, function x -> subst_var (V "xrel") x (existential_closure_top p))))
(* `which' and `who' are synonyms here; the animacy split is not modelled *)
[("who","",["who";"that";"whom";"which"])];;

let relativizer = relativizer_at PS;;
let relativizer_sg = relativizer_at S;;

(* D322: an overt subject relative pronoun owing agreement before case, as pro_sg_agr's `I', so a plural head's relative takes the bare present; KS as wh_dp's *)
let rel_op_agr = makelexcat
[(DP,Cat);(SG3R,SMinus);(KS,Minus);(WHpl,Minus)]
(function z -> V "xrel")
[("who","",["who";"that";"which"])];;
(* its relativizer is null, which recognize.ml's starved check bounds: it merges only a clause holding that pronoun *)
let relativizer_pl = makelexcat
[(VP,Right);(WHpl,Pos);(RCpl,Cat)]
(function z -> Lambda (CF (S, CF (S,TF)), function p ->
   Lambda (E, function x -> subst_var (V "xrel") x (existential_closure_top p))))
[("\\emp","",["(relativizer-pl)"])];;

(* D137: a pronoun heading a relative, `he who', `those who': a definite and a generic reading, as bare plurals have both *)
let pro_rel =
  let person x rc = Conj (T ("person", [x]), naiveapply rc x) in
  makelexcat [(RC,Right);(DP,Cat);(K,Minus)]
    (function _ -> Lambda (CF (E,TF), function rc -> Iota ("x_who", person (V "x_who") rc)))
    [("he","",["he";"him"])]
  @ makelexcat [(RC,Right);(DP,Cat);(K,Minus);(QT,SMinus)]
    (function _ -> Lambda (CF (E,TF), function rc -> let x = V (gensingular 1) in
       Lambda (CF (E,TF), function q -> D (Gen, x, person x rc, naiveapply q x))))
    [("he","",["he";"him"])]
  @ List.concat_map (fun rcat -> makelexcat [(rcat,Right);(DP,Cat);(K,Minus)]
    (function _ -> Lambda (CF (E,TF), function rc -> let xx = genplural 1 in
       PIota (xx, Un (V "x", Bicond (AtPlurPart (V "x", PV xx), person (V "x") rc)))))
    [("those","",["those";"they";"them"])]
  @ makelexcat [(rcat,Right);(DP,Cat);(K,Minus);(QT,SMinus)]
    (function _ -> Lambda (CF (E,TF), function rc -> let xx = genplural 1 in
       Lambda (CF (PE,TF), function q ->
         D (Gen, PV xx, Un (V "x", Impl (AtPlurPart (V "x", PV xx), person (V "x") rc)), naiveapply q (PV xx)))))
    [("those","",["those";"they";"them"])]) [RC; RCpl]

(* D351: non-restrictive `you who RC': the pronoun's term at issue, the relative predicated of the addressee (each, if plural) in pi *)
let you_rel = List.concat_map (fun rcat ->
  makelexcat ~presup:(function _ -> Lambda (CF (E,TF), function rc -> naiveapply rc (V "xaddressee")))
    [(rcat,Right);(DP,Cat);(K,Minus)]
    (function _ -> Lambda (CF (E,TF), function _ -> V "xaddressee")) [("you","",["you"])]
  @ makelexcat ~presup:(function _ -> Lambda (CF (E,TF), function rc ->
      Un (V "x", Impl (AtPlurPart (V "x", PV "xxaddressees"), naiveapply rc (V "x")))))
    [(rcat,Right);(DP,Cat);(K,Minus)]
    (function _ -> Lambda (CF (E,TF), function _ -> PV "xxaddressees")) [("you","",["you"])]) [RC; RCpl]

(* D131: the free relative `what', `the thing that': the relativizer's abstraction under a definite description *)
let what_free_at ev = makelexcat
[(VP,Right);(WH,Pos);(DP,Cat);(K,Minus)]
(function _ -> Lambda (CF (ev, CF (S,TF)), function p ->
   Iota ("x_what", subst_var (V "xrel") (V "x_what") (existential_closure_top p))))
[("what","",["what"])];;
let what_free = what_free_at PS @ what_free_at S;;

(* The noun is the specifier and the relative the complement, which orders them; same shape as pp_adjoin_n *)
let rel_adjoin = makelexcat
[(RC,Right);(N,Right);(N,Cat)]
(function z -> Lambda (CF (E,TF), function rc ->
   Lambda (CF (E,TF), function n ->
     Lambda (E, function x -> Conj (naiveapply n x, naiveapply rc x)))))
[("\\emp","",["(rel-adjoin)"])];;

let rel_adjoin_pl = makelexcat
[(RC,Right);(Npl,Right);(Npl,Cat)]
(function z -> Lambda (CF (E,TF), function rc ->
   Lambda (CF (E,TF), function n ->
     Lambda (E, function x -> Conj (naiveapply n x, naiveapply rc x)))))
[("\\emp","",["(rel-adjoin-pl)"])];;
let rel_adjoin_pl_agr = makelexcat
[(RCpl,Right);(Npl,Right);(Npl,Cat)]
(function z -> Lambda (CF (E,TF), function rc ->
   Lambda (CF (E,TF), function n ->
     Lambda (E, function x -> Conj (naiveapply n x, naiveapply rc x)))))
[("\\emp","",["(rel-adjoin-pl-agr)"])];;

(* Lets a relative clause reach an institutional noun (Ninst) *)
let rel_adjoin_inst = makelexcat
[(RC,Right);(Ninst,Right);(Ninst,Cat)]
(function z -> Lambda (CF (E,TF), function rc ->
   Lambda (CF (E,TF), function n ->
     Lambda (E, function x -> Conj (naiveapply n x, naiveapply rc x)))))
[("\\emp","",["(rel-adjoin-inst)"])];;

(* D456: no compound modifier holds a noun spelled as an adjective, or `a deep well', `the brink of a deep well' would be compounds too *)
let adj_homograph p = try any_node (function T (("plain" | "deep"), _) -> true | _ -> false) (naiveapply p (V "y_hom")) with _ -> false
(* Nominal compounding, the parser's own choice: head(x) & E y (mod(y) & Compound-rel(x, y)), with Compound-rel uninterpreted so truth turning on it is unsettled *)
let compound_pl = makelexcat
[(Npl,Right);(N,Right);(Npl,Cat)]
(function z -> Lambda (CF (E,TF), function head ->
   Lambda (CF (E,TF), function modifier -> if adj_homograph modifier then Uncomposed else
     Lambda (E, function x ->
       Conj (naiveapply head x,
             Ex (V "y", Conj (naiveapply modifier (V "y"),
                              T ("Compound-rel", [x; V "y"]))))))))
[("\\emp","",["(compound-pl)"])];;

let compound_sg = makelexcat
[(N,Right);(N,Right);(N,Cat)]
(function z -> Lambda (CF (E,TF), function head ->
   Lambda (CF (E,TF), function modifier -> if adj_homograph modifier then Uncomposed else
     Lambda (E, function x ->
       Conj (naiveapply head x,
             Ex (V "y", Conj (naiveapply modifier (V "y"),
                              T ("Compound-rel", [x; V "y"]))))))))
[("\\emp","",["(compound-sg)"])];;

let g0_voice_features = [(VB,Right);(VB,MinusJoin);(VB,Join);(DP,Right);(LvP,Cat)];;

(* Locality: every plural DP-object transitive carries (TRN,SMinus), so only (TRN,SPos) heads complete it; vstar_recip lacks it, blocking subject binding across an object *)
let vstar_hm_t = makelexcat
[(CausP,CRight);(VB,MinusJoin);(VB,Join);(DP,Right);(TRN,SPos);(LvP,Cat)]
(function z ->
  Lambda (PE, function xx ->
    Lambda (PS, function ee ->
      Un (V "x",
        Bicond (AtPlurPart (V "x", xx),
          Ex (V "se", Conj (AtPlurPart (V "se", ee), T (z, [V "se"; V "x"]))))))))
[("\\emp","Agent",["(voice*-hm)";"(vstar-hm)"])];;

let vstar_w_hm_t = makelexcat
[(CausP,CRight);(VB,MinusJoin);(VB,Join);(DP,Right);(TRN,SPos);(LvP,Cat)]
(function z ->
  Lambda (PE, function xx ->
    Lambda (PS, function ee ->
      Un (V "x",
        Impl (AtPlurPart (V "x", xx),
          Ex (V "se", Conj (AtPlurPart (V "se", ee), T (z, [V "se"; V "x"]))))))))
[("\\emp","Agent",["(voice*w-hm)";"(vstarw-hm)"])];;

let vstar_co_t = makelexcat
[(CausPco,Right);(VB,MinusJoin);(VB,Join);(DP,Right);(TRN,SPos);(LvP,Cat)]
(function z ->
  Lambda (PE, function xx ->
    Lambda (PS, function ee ->
      Un (V "x",
        Bicond (AtPlurPart (V "x", xx),
          Ex (V "se", Conj (AtPlurPart (V "se", ee), T (z, [V "se"; V "x"]))))))))
[("\\emp","Agent",["(voice*co-hm)"])];;

let vstar_w_co_t = makelexcat
[(CausPco,Right);(VB,MinusJoin);(VB,Join);(DP,Right);(TRN,SPos);(LvP,Cat)]
(function z ->
  Lambda (PE, function xx ->
    Lambda (PS, function ee ->
      Un (V "x",
        Impl (AtPlurPart (V "x", xx),
          Ex (V "se", Conj (AtPlurPart (V "se", ee), T (z, [V "se"; V "x"]))))))))
[("\\emp","Agent",["(voice*wco-hm)"])];;

(* Resolved Voice* heads by cover-fixing: each strong head gets a DPmax twin and no weak head does; derived, so a new strong head cannot be missed *)
let resolved_twin (es : Lxcn.t list) : Lxcn.t list =
  List.map (fun (e : Lxcn.t) ->
    let (w, ftrs) = e.Lxcn.syntactic_cat in
    (* The subject must be the head's only (DP,Right); a head with two DP selectors fails loudly rather than being mis-derived *)
    (match List.length (List.filter (fun f -> f = (DP,Right)) ftrs) with
     | 1 -> ()
     | n -> failwith ("resolved_twin: expected ONE (DP,Right) subject selector, found "
                      ^ string_of_int n));
    { e with
      Lxcn.syntactic_cat =
        (w, List.map (fun f -> if f = (DP,Right) then (DPmax,Right) else f) ftrs);
      (* The null form must stay null so null-insertion still reaches it; only the debug labels get the -max suffix *)
      Lxcn.morphology =
        infl (List.map (fun x -> if is_null_form x then x else x ^ "-max")
                (Inflection.elements e.Lxcn.morphology)) })
    es

let vstar_max =
  resolved_twin (vstar @ vstar_recip @ vstar_recip_obj @ vstar_hm @ vstar_set @ vstar_co
                 @ vstar_hm_t @ vstar_co_t)

(* Deliberately no DPmax twin for be_atom or the collective stative spine; one would let `all the girls are numerous' compose *)

(* Participle split: -ing forms move to a twin with (PRG,SMinus), which only prog_are checks; guarded on (VB,Cat), since `interesting' is an adjective *)
let is_ing_form w = let n = String.length w in n > 4 && String.sub w (n-3) 3 = "ing" && not (List.mem w Open_class.declared_bases)
let is_verb (e : Lxcn.t) = List.exists (fun f -> f = (VB,Cat)) (snd e.Lxcn.syntactic_cat)
(* A modal is what projects a modal phrase; ModPPI is included and carries no past form *)
let is_modal (e : Lxcn.t) =
  List.exists (fun f -> f = (ModP,Cat) || f = (ModPPI,Cat) || f = (ModPw,Cat)) (snd e.Lxcn.syntactic_cat)

let split_participles (es : Lxcn.t list) : Lxcn.t list =
  List.concat_map (fun (e : Lxcn.t) ->
    if not (is_verb e) then [e]
    else
      let forms = Inflection.elements e.Lxcn.morphology in
      let ings = List.filter is_ing_form forms
      and fins = List.filter (fun w -> not (is_ing_form w)) forms in
      (if fins = [] then [] else [ { e with Lxcn.morphology = infl fins } ])
      @ (if ings = [] then [] else
           [ { e with Lxcn.morphology = infl ings;
                      Lxcn.syntactic_cat =
                        (fst e.Lxcn.syntactic_cat,
                         snd e.Lxcn.syntactic_cat @ [(PRG,SMinus)]) } ]))
    es

(* Irregular preterites for split_past; a missing one silently composes as a present; `sunk' is listed, `written' is not *)
let irregular_pasts =
  ["ran"; "swam"; "slept"; "stood"; "sank"; "sunk"; "caught"; "met"; "was"; "were";
   "flew"; "gave"; "wrote";
   "knew";
   "froze";
   (* `had' is too short for is_past_form's n > 3 guard *)
   "had";
   (* `could' splits like any past; `might' is not here, being ModPPI with no past *)
   "could";
   (* D343: only become_of is a VB with this form *)
   "became"] @ Open_class.irregular_pasts

let is_past_form w =
  let n = String.length w in
  not (List.mem w Open_class.declared_bases) && ((n > 3 && String.sub w (n-2) 2 = "ed") || List.mem w irregular_pasts)

(* Keys on any copular form and on the copula's categories, not one inflection, since earlier splits move forms; a new copular projection must be added here *)
let is_copula (e : Lxcn.t) =
  List.exists (fun w -> Inflection.mem w e.Lxcn.morphology)
    ["were"; "was"; "are"; "is"; "been"; "be"]
  && List.exists (fun f -> f = (LvP,Cat) || f = (StatP,Cat) || f = (ProgP,Cat) || f = (PassP,Cat)
                           || f = (StatPsl,Cat) || f = (SLvP,Cat) || f = (PerfP,Cat)
                           || f = (SLvPw,Cat) || f = (SLvPt,Cat) || f = (StatPs,Cat) || f = (StatPpl,Cat) || f = (StatPsls,Cat) || f = (StatPslpl,Cat)
                           (* be_able, or `was able to' composes as a present *)
                           || f = (ModP,Cat))
       (snd e.Lxcn.syntactic_cat)

(* Irregular participles for split_perfect: a separate list since `sank' is preterite-only and `sunk' participle-only; overlaps irregular_pasts on syncretic forms *)
let irregular_participles =
  ["sunk"; "caught"; "met"; "slept"; "stood"; "run"; "swum"; "flown"; "given"; "written";
   "frozen"; "begun"; "had";
   (* D373: the archaic participle of hide, `a treasure hid in' *)
   "been"; "hid"] @ Open_class.irregular_participles

(* participles equal to the base, kept out of irregular_participles since declared bases never count as participle forms *)
let base_participles = ["come"; "overcome"; "outrun"; "become"]

let is_participle_form w =
  let n = String.length w in
  not (List.mem w Open_class.declared_bases) && ((n > 3 && String.sub w (n-2) 2 = "ed") || List.mem w irregular_participles)

(* Participle-only forms (`been', `given') leave the source entry or they compose as presents; syncretic forms stay, since their preterite lives there *)
let split_perfect (es : Lxcn.t list) : Lxcn.t list =
  let participle_only w = is_participle_form w && not (is_past_form w) in
  List.map (fun (e : Lxcn.t) ->
    if not (is_verb e || is_copula e) then e
    else
      (* a headword that is also a participle (`run') keeps its base use *)
      let keep = List.filter (fun w -> not (participle_only w) || List.mem w (fst e.Lxcn.syntactic_cat))
                   (Inflection.elements e.Lxcn.morphology) in
      if keep = Inflection.elements e.Lxcn.morphology then e
      else { e with Lxcn.morphology = infl keep }) es
  @ List.filter_map (fun (e : Lxcn.t) ->
    if not (is_verb e || is_copula e) then None
    else
      let parts = List.filter (fun w -> is_participle_form w || List.mem w Open_class.syncretic_pasts || List.mem w base_participles)
                    (Inflection.elements e.Lxcn.morphology) in
      if parts = [] then None
      else
        let feats = List.filter (fun f -> f <> (PST,SMinus) && f <> (PRG,SMinus))
                      (snd e.Lxcn.syntactic_cat) in
        Some { e with Lxcn.morphology = infl parts;
                      Lxcn.syntactic_cat = (fst e.Lxcn.syntactic_cat, feats @ [(PRF,SMinus)]) }) es

(* Bare-infinitive split: a twin with (INF,SMinus), which only the modals check; the bare form is the headword and stays in the source entry; `be' exists only in the twin *)
let split_infinitive (es : Lxcn.t list) : Lxcn.t list =
  let has_form_licensee (e : Lxcn.t) =
    List.exists (fun f -> f = (PST,SMinus) || f = (PRG,SMinus) || f = (PRF,SMinus))
      (snd e.Lxcn.syntactic_cat) in
  let bare (e : Lxcn.t) =
    match fst e.Lxcn.syntactic_cat with
    | [w] when is_verb e && Inflection.mem w e.Lxcn.morphology -> [w]
    | ["be"] when is_copula e -> ["be"]
    | _ -> [] in
  es
  @ List.filter_map (fun (e : Lxcn.t) ->
    if has_form_licensee e then None
    else match bare e with
      | [] -> None
      | bs -> Some { e with Lxcn.morphology = infl bs;
                            Lxcn.syntactic_cat =
                              (fst e.Lxcn.syntactic_cat, snd e.Lxcn.syntactic_cat @ [(INF,SMinus)]) }) es

(* Keyed on (PerfP,Cat), not on `had', so the perfect auxiliary's past is split *)
let is_perfect_aux (e : Lxcn.t) = List.mem (PerfP,Cat) (snd e.Lxcn.syntactic_cat)
(* iv_set projects VBset, not VB, so the guards below test it separately *)
let is_verb_set (e : Lxcn.t) = List.mem (VBset,Cat) (snd e.Lxcn.syntactic_cat)

(* a present -s form is third-person singular; the bare form is everything else *)
let is_pres3sg_form w =
  let n = String.length w in
  n > 2 && String.sub w (n-1) 1 = "s" && not (is_past_form w) && not (List.mem w Open_class.declared_bases)

(* Main verbs only, on (VB,Cat): the copula and auxiliaries spell agreement with whole words *)
let split_pres3sg (es : Lxcn.t list) : Lxcn.t list =
  List.concat_map (fun (e : Lxcn.t) ->
    if not (is_verb e || is_verb_set e) then [e]
    else
      let forms = Inflection.elements e.Lxcn.morphology in
      let threes = List.filter is_pres3sg_form forms
      and rest   = List.filter (fun w -> not (is_pres3sg_form w)) forms in
      (if rest = [] then [] else [ { e with Lxcn.morphology = infl rest } ])
      @ (if threes = [] then [] else
           [ { e with Lxcn.morphology = infl threes;
                      Lxcn.syntactic_cat =
                        (fst e.Lxcn.syntactic_cat,
                         snd e.Lxcn.syntactic_cat @ [(SG3,SMinus)]) } ]))
    es

(* D346: D277's `become AP' copula, which is_copula does not key on, so `became' would compose as a present *)
let is_inchoative (e : Lxcn.t) =
  Inflection.mem "became" e.Lxcn.morphology
  && List.exists (fun f -> f = (StatP,Cat) || f = (StatPsl,Cat)) (snd e.Lxcn.syntactic_cat)

let split_past (es : Lxcn.t list) : Lxcn.t list =
  List.concat_map (fun (e : Lxcn.t) ->
    (* A head whose forms include a past must be listed here, or the split skips it silently *)
    if not (is_verb e || is_copula e || is_inchoative e || is_perfect_aux e || is_modal e || is_verb_set e) then [e]
    else
      let forms = Inflection.elements e.Lxcn.morphology in
      let pasts = List.filter (fun w -> is_past_form w || List.mem w Open_class.syncretic_pasts) forms
      and rest  = List.filter (fun w -> not (is_past_form w)) forms in
      (if rest = [] then [] else [ { e with Lxcn.morphology = infl rest } ])
      @ (if pasts = [] then [] else
           [ { e with Lxcn.morphology = infl pasts;
                      Lxcn.syntactic_cat =
                        (fst e.Lxcn.syntactic_cat,
                         snd e.Lxcn.syntactic_cat @ [(PST,SMinus)]) } ]))
    es

(* Subject wh: like rel_op an overt DP denoting a variable, but with KS, so it is licensed only as a subject and needs no inversion *)
let wh_dp = makelexcat
[(DP,Cat);(KS,Minus);(WHQ,Minus)]
(function z -> V "xwh")
[("who","",["who"; "what"])];;

(* D482: `which N' and `what N', subject and object; D484: `how many N' *)
let wh_np =
  let words = [("which","",["which"; "what"])] in
  List.concat_map (fun lic ->
    let lic = (DP,Cat) :: lic and pred f = function _ -> Lambda (CF (E,TF), function p -> f p) in
    List.concat_map (fun n -> makelexcat ((n,Right) :: lic) (pred wh_n) words) [N; Nmass]
    @ makelexcat ((Npl,Right) :: lic) (pred (wh_npl false)) words
    @ makelexcat ((ManyW,Right) :: lic) (pred (wh_npl true)) [("how","",["how"])])
    [[(KS,Minus);(WHQ,Minus)]; [(K,Minus);(WHQO,Minus)]]
  @ makelexcat [(Npl,Right);(ManyW,Cat)] (function _ -> Lambda (CF (E,TF), function p -> p)) [("many","",["many"])]

(* D278: adjunct wh, an event predicate relating the event to the question variable, licensed as the object wh is *)
let wh_adv = makelexcat
[(AdvP,Cat);(WHQO,Minus)]
(function z -> Lambda (S, function e -> T (z, [e; V "xwh"])))
[("why","Reason",["why"]); ("how","Manner",["how"]); ("where","At",["where"])]
(* D279: why and where also question a state; how is manner, and no manner adverb reaches a state *)
@ makelexcat [(AdvSt,Cat);(WHQO,Minus)]
(function z -> Lambda (S, function e -> T (z, [e; V "xwh"])))
[("why","Reason",["why"]); ("where","At",["where"])];;

(* Object wh: ordinary case plus WHQO, checked only by inverting `did'; with WHQ, `who the cats admired' would be a matrix question *)
let wh_dp_obj = makelexcat
[(DP,Cat);(K,Minus);(WHQO,Minus)]
(function z -> V "xwh")
[("who","",["who"; "what"; "whom"])];;

(* D144, ATB coordination at TP: the left conjunct's subject copy is dropped, and each conjunct's events close at the actual world *)
let and_tp_atb =
  let c q = close_in_world world_actual q in
  (* every pair: a shape's first sort counts Voice events, not the subject, so a plural active pairs with a singular-event passive *)
  let pairs = List.concat_map (fun t1 -> List.map (fun t2 -> (t1, t2)) clause_shapes_headable) clause_shapes_headable in
  let closed = List.concat_map (fun (t1, t2) ->
      makelexcat [(TP,RightO);(TP,RightATB);(TPco,Cat)]
        (function _ -> Lambda (t2, function phi -> Lambda (t1, function psi -> Conj (c psi, c phi))))
        [("and","",["and";"but"])]) pairs in
  let open_ sg = List.concat_map (fun (t1, t2) ->
      makelexcat [(TP,RightO);(TP,RightATB);(TPco,Cat)]
        (function _ -> Lambda (CF (sg, t2), function phi -> Lambda (CF (sg, t1), function psi ->
           Lambda (sg, function x -> Conj (c (naiveapply psi x), c (naiveapply phi x))))))
        [("and","",["and";"but"])]) pairs in
  closed @ open_ E @ open_ PE

(* D367: and_tp_atb with a negated conjunct; do-support's NegP is closed and negated already, so close_in_world leaves it as it is *)
let and_tp_neg =
  let c q = close_in_world world_actual q in
  let mk (l, r) tl tr sem = makelexcat [(r,RightO);(l,RightATB);(TPco,Cat)] (function _ -> Lambda (tr, function phi -> Lambda (tl, function psi -> sem psi phi)))
      [("and","",["and";"but"])] in
  let ty cat open_ t = match cat, open_ with
    | NegP, [] -> TF | NegP, sg :: _ -> CF (sg, TF)
    | _, [] -> t | _, sg :: _ -> CF (sg, t) in
  let shapes_for (l, r) = if l = NegP && r = NegP then [List.hd clause_shapes_headable] else clause_shapes_headable in
  List.concat_map (fun lr -> List.concat_map (fun t ->
      mk lr (ty (fst lr) [] t) (ty (snd lr) [] t) (fun psi phi -> Conj (c psi, c phi))
      @ List.concat_map (fun sg -> mk lr (ty (fst lr) [sg] t) (ty (snd lr) [sg] t)
          (fun psi phi -> Lambda (sg, function x -> Conj (c (naiveapply psi x), c (naiveapply phi x))))) [E; PE])
    (shapes_for lr)) [(TP, NegP); (NegP, TP); (NegP, NegP)]

(* D436: a TP conjunct closed at the actual world, where an object no/every's QT trace lands; recognize.ml admits no other mover here *)
let tp_qclose = List.concat_map (fun t -> makelexcat [(TP,Right);(QT,SPos);(TPq,Cat)]
  (function _ -> Lambda (t, function p -> close_in_world world_actual p)) [("\\emp","",["(tp-qclose)"])]) clause_shapes_headable
(* D436: and_tp_atb and and_tp_neg with one conjunct or both a closed TPq; the subject is composed, so no open twin *)
let and_tp_q =
  let c q = close_in_world world_actual q in
  let mk (l, r) tl tr = makelexcat [(r,RightO);(l,RightATB);(TPco,Cat)]
      (function _ -> Lambda (tr, function phi -> Lambda (tl, function psi -> Conj (c psi, c phi)))) [("and","",["and";"but"])] in
  let tys = function TP -> clause_shapes_headable | _ -> [TF] in
  List.concat_map (fun (l, r) -> List.concat_map (fun tl -> List.concat_map (fun tr -> mk (l, r) tl tr) (tys r)) (tys l))
    [(TPq, TP); (TP, TPq); (TPq, TPq); (TPq, NegP); (NegP, TPq)]

(* D382: a PP before the right conjunct, pp_front's conjunct on the caused event; TPpp keeps it out of every other TP *)
let pp_tp =
  List.concat_map (fun ev -> List.concat_map (fun lead ->
    let core = CF (ev, CF (S,TF)) in
    let add q pp = Lambda (ev, function ee -> Lambda (S, function s -> Conj (naiveapply (naiveapply q ee) s, naiveapply pp s))) in
    makelexcat [(TP,Right);(PP,Right);(TPpp,Cat)]
      (function _ -> match lead with
         | [] -> Lambda (core, function psi -> Lambda (CF (S,TF), function pp -> add psi pp))
         | a :: _ -> Lambda (CF (a, core), function psi -> Lambda (CF (S,TF), function pp ->
             Lambda (a, function x -> add (naiveapply psi x) pp))))
      [("\\emp","",["(pp-tp)"])]) [[]; [E]; [PE]]) [PS; S]
let and_tp_atb_pp = List.map (fun (e : Lxcn.t) -> let (w, fs) = e.Lxcn.syntactic_cat in
  { e with Lxcn.syntactic_cat = (w, List.map (fun f -> if f = (TP,RightO) then (TPpp,RightO) else f) fs) }) and_tp_atb

(* the case heads over a coordinated TP, as voice_co_sg is Voice over a coordinated CausP *)
let agrs_t_co = makelexcat
[(TPco,Right);(K,Pos);(VP,Cat)]
(function x -> Vcs ())
[("\\emp","",["(agrs-co)";]);];;
let agrs_wh_co = makelexcat
[(TPco,Right);(KS,Pos);(VP,Cat)]
(function x -> Vcs ())
[("\\emp","",["(agrs-wh-co)";]);];;

(* The agrs twin that checks KS: agrs_t feature for feature, with KS in place of K *)
let agrs_wh = makelexcat
[(TP,Right);(KS,Pos);(VP,Cat)]
(function x -> Vcs ())
[("\\emp","",["(agrs-wh)";]);];;

(* Constituent-question head: licensor WHQ, not WH, so the null relative operator cannot be a silent wh-subject; ?who P relates worlds where P's extension agrees *)
let c_wh_at ev = makelexcat
[(VP,Right);(WHQ,Pos);(QC,Cat)]
(function _ -> Lambda (CF (ev, CF (S,TF)), function p ->
   let ee = (if ev = PS then PV (genevent 1) else V (genevent 1)) and e = V (genevent 1) in
   let core = naiveapply (naiveapply p ee) e in
   let prop w = at_world (Ex (ee, Ex (e, Conj (core, T ("Wld", [e; w]))))) w in
   Lambda (W, function w -> Lambda (W, function w' ->
     wh_cells prop w w'))))
[("\\emp","",["(c-wh)"])];;

let c_wh = List.concat_map c_wh_at [PS; S];;

(* D295: embedded wh-question, c_wh_at's partition at QCemb with the fronted WHQO wh (how, or the object wh) in its specifier *)
let c_wh_emb_at ev = makelexcat
[(VP,Right);(WHQO,Pos);(QCemb,Cat)]
(function _ -> Lambda (CF (ev, CF (S,TF)), function p ->
   let ee = (if ev = PS then PV (genevent 1) else V (genevent 1)) and e = V (genevent 1) in
   let core = naiveapply (naiveapply p ee) e in
   let prop w = at_world (Ex (ee, Ex (e, Conj (core, T ("Wld", [e; w]))))) w in
   Lambda (W, function w -> Lambda (W, function w' ->
     wh_cells prop w w'))))
[("\\emp","",["(c-wh-emb)"])];;

let c_wh_emb = List.concat_map c_wh_emb_at [PS; S];;

(* Head-moves TAux (an inverted auxiliary) and takes the subject as specifier; it alone projects VPQ, so only inverted clauses become questions *)

let agrs_q = makelexcat
[(TAux,CRight);(K,Pos);(VPQ,Cat)]
(function x -> Vcs ())
[("\\emp","",["(agrs-q)";]);];;
(* D329: agrs_q over TAuxQ, the inversion-only auxiliary *)
let agrs_q_only = makelexcat
[(TAuxQ,CRight);(K,Pos);(VPQ,Cat)]
(function x -> Vcs ())
[("\\emp","",["(agrs-q-only)";]);];;

(* Yes/no question (Groenendijk & Stokhof 1984): ?p = lam w lam w'. p(w) <-> p(w'), partitioning the model's finite worlds *)
let c_q_at ev = makelexcat
[(VPQ,CLeftO);(QC,Cat)]
(* The clause is applied once and reused, so both worlds share one topic time *)
(function _ -> Lambda (CF (ev, CF (S,TF)), function p ->
   let ee = (if ev = PS then PV (genevent 1) else V (genevent 1)) and e = V (genevent 1) in
   let core = naiveapply (naiveapply p ee) e in
   let prop w = at_world (Ex (ee, Ex (e, Conj (core, T ("Wld", [e; w]))))) w in
   Lambda (W, function w -> Lambda (W, function w' ->
     Bicond (prop w, prop w')))))
[("\\emp","",["(c-q)"])];;

let c_q = List.concat_map c_q_at [PS; S];;

(* D278: wh twin of c_q, as do_q_wh_at is of do_q_at, so an inverted be or modal takes a fronted wh *)
let c_q_wh_at ev = makelexcat
[(VPQ,CLeftO);(WHQO,Pos);(QC,Cat)]
(function _ -> Lambda (CF (ev, CF (S,TF)), function p ->
   let ee = (if ev = PS then PV (genevent 1) else V (genevent 1)) and e = V (genevent 1) in
   let core = naiveapply (naiveapply p ee) e in
   let prop w = at_world (Ex (ee, Ex (e, Conj (core, T ("Wld", [e; w]))))) w in
   Lambda (W, function w -> Lambda (W, function w' ->
     wh_cells prop w w'))))
[("\\emp","",["(c-q-wh)"])];;

let c_q_wh = List.concat_map c_q_wh_at [PS; S];;

(* D363: did/does/do in T, as `will' is, so a QT subject scopes over the tense; only agrs_qd selects TAuxD *)
let rec voice_sort = function CF ((E | PE), r) -> voice_sort r | CF (a, _) -> a | t -> t
let do_t =
  let f = [(LvP,Right);(INF,SPos);(TAuxD,Cat)] in
  (* the unabstracted shapes only: a QT subject also takes the trace route, so the abstracted ones duplicate it *)
  tns_entry ~shapes:clause_shapes_headable ~phon:"did" f ["did"] deictic_past false
  @ tns_entry ~shapes:(List.filter (fun t -> voice_sort t = S) clause_shapes_headable) ~phon:"does" f ["does"] deictic_pres false
  @ tns_entry ~shapes:(List.filter (fun t -> voice_sort t = PS) clause_shapes_headable) ~phon:"do" f ["do"] deictic_pres false
let agrs_qd = makelexcat
[(TAuxD,CRight);(K,Pos);(VPQd,Cat)]
(function x -> Vcs ())
[("\\emp","",["(agrs-qd)";]);];;
(* D363: the QT landing site under the question; the scope route closes the clause's events inside the binder *)
let q_top_q = makelexcat [(VPQ,CRight);(QT,SPos);(VPQt,Cat)] (function _ -> Vcs ()) [("\\emp","",["(qtop-q)"])]
  @ makelexcat [(VPQd,CRight);(QT,SPos);(VPQt,Cat)] (function _ -> Vcs ()) [("\\emp","",["(qtop-qd)"])]
(* D363: c_q's partition over a closed proposition, so the quantifier sits inside each cell *)
let c_q_closed = makelexcat
[(VPQt,CLeftO);(QC,Cat)]
(function _ -> Lambda (TF, function p ->
   Lambda (W, function w -> Lambda (W, function w' -> Bicond (at_world p w, at_world p w')))))
[("\\emp","",["(c-q-closed)"])];;

(* D288: `just now', a past time close to the utterance; now's own SubInt(i, now) would contradict a past tense *)
let just_now_rel i = Conj (T ("Prec", [i; Now]), T ("Recent", [i]))
let just_now =
  makelexcat [(JustNowA,Cat)] (function z -> Name z) [("now","now",["now"])]
  @ makelexcat [(JustNowA,Right);(AdvF,Cat)] (function _ -> Lambda (E, function _ -> Lambda (I, just_now_rel))) [("just","",["just"])]
  @ List.concat_map (fun ev ->
      makelexcat [(ST,Right);(JustNowF,Cat)]
        (function _ -> Lambda (CF (ev, CF (S, TF)), function psi -> Lambda (ev, function ee -> Lambda (S, function s ->
           let i = V "i_adv" in Conj (naiveapply (naiveapply psi ee) s, Ex (i, Conj (T ("Tau", [ee; i]), just_now_rel i)))))))
        [("now","",["now"])]
      @ makelexcat [(JustNowF,Right);(ST,Cat)] (function _ -> Lambda (CF (ev, CF (S, TF)), function p -> p)) [("just","",["just"])])
    [PS; S]
  @ makelexcat [(ST,Right);(JustNowF,Cat)] (function _ -> Lambda (TF, function phi -> front_closed just_now_rel phi)) [("now","",["now"])]
  @ makelexcat [(JustNowF,Right);(ST,Cat)] (function _ -> Lambda (TF, function p -> p)) [("just","",["just"])]

(* D288: fronted `just as S1, S2', when_pre's containment plus an uninterpreted precision Exact(main, sub); `as' is vacuous and only `just' selects it *)
let just_as =
  List.concat_map (fun t1 ->
    makelexcat [(ST,Right);(JustAs,Cat)] (function _ -> Lambda (t1, function phi -> phi)) [("as","",["as"])]
    @ List.concat_map (fun t2 ->
      makelexcat [(JustAs,Right);(AdvCl,Cat)]
        (function _ -> Lambda (t1, function phi -> Lambda (t2, function psi ->
           match tense_index phi, tense_index psi with
           | i_sub :: _, i_main :: _ ->
               Conj (Conj (existential_closure_top psi, existential_closure_top phi),
                     Conj (T ("SubInt", [i_main; i_sub]), T ("Exact", [i_main; i_sub])))
           | _ -> Uncomposed)))
        [("just","",["just"])])
      cond_shapes)
    cond_shapes

(* D288: attributive `just' (fair), a predicate of the noun's referent as `same' is *)
let just_adj = makelexcat [(N,Right);(NP,MinusJoin);(NP,Join);(N,Cat)]
  (function _ -> Lambda (E, function x -> T ("just", [x]))) [("just","",["just"])]

(* D288: `just' before an event PP, an uninterpreted precision of the event's location, Exact(e) *)
let just_pp = makelexcat [(PP,Right);(PP,Cat)]
  (function _ -> Lambda (CF (S,TF), function pp -> Lambda (S, function e -> Conj (naiveapply pp e, T ("Exact", [e])))))
  [("just","",["just"])]

(* D288: postnominal `N enough', sufficiency an uninterpreted predicate of the N, Enough(x); adjoined as a PP is to a noun *)
let enough_n = makelexcat [(EnoughA,Cat)] (function _ -> Lambda (E, function x -> T ("Enough", [x]))) [("enough","",["enough"])]
  @ List.concat_map (fun c -> makelexcat [(EnoughA,Right);(c,Right);(c,Cat)]
      (function _ -> Lambda (CF (E,TF), function a -> Lambda (CF (E,TF), function n ->
         Lambda (E, function x -> Conj (naiveapply n x, naiveapply a x)))))
      [("\\emp","",["(adjoin-enough)"])]) [N; Npl; Nmass]

(* D288: true if a closed clause states a negation at its top, through conjunction, existentials and quantifiers *)
let rec negated_top f = match f with
  | Neg _ -> true
  | Conj (a, b) -> negated_top a || negated_top b
  | Ex (_, b) | D (_, _, _, b) -> negated_top b
  | _ -> false

(* D288: `S1 nor [be/modal S2]', S1 and not S2; the inverted clause is taken by head movement, as c_q takes it *)
let nor_clause =
  List.concat_map (fun ev -> List.concat_map (fun t2 ->
    makelexcat [(VPQ,CLeftO);(ST,Right);(ST,Cat)]
      (function _ -> Lambda (CF (ev, CF (S,TF)), function p -> Lambda (t2, function psi ->
         let first = existential_closure_top psi in
         if not (negated_top first) then Uncomposed else
         let ee = (if ev = PS then PV (genevent 1) else V (genevent 1)) and e = V (genevent 1) in
         let second = Ex (ee, Ex (e, Conj (naiveapply (naiveapply p ee) e, T ("Wld", [e; world_actual])))) in
         Conj (first, Neg second))))
      [("nor","",["nor"])]) cond_shapes) [PS; S]

(* The surface path's agrs: takes TP, so every surface clause is tensed *)
let agrs_t = makelexcat
[(TP,Right);(K,Pos);(VP,Cat)]
(function x -> Vcs ())
[("\\emp","",["(agrs)";]);];;

(* SLvP twin of each LvP selector, keeping the surface string, so the stative spine has consumers; (LvP,Cat) is not rewritten; fails on an entry with no LvP selector *)
let stative_twin_overt (es : Lxcn.t list) : Lxcn.t list =
  List.map (fun (e : Lxcn.t) ->
    let (w, ftrs) = e.Lxcn.syntactic_cat in
    let is_lvp_selector (c, sl) = c = LvP && sl <> Cat in
    (match List.length (List.filter is_lvp_selector ftrs) with
     | 0 -> failwith "stative_twin_overt: entry has no LvP SELECTOR; the twin would duplicate it"
     | _ -> ());
    { e with Lxcn.syntactic_cat =
        (w, List.map (fun (c, sl) -> if c = LvP && sl <> Cat then (SLvP, sl) else (c, sl)) ftrs) })
    es

(* The stative main verb's spine: Holder heads over StatPv project SLvPv, and each SLvP selector but the raising tense heads gets an SLvPv twin *)
let holder_v =
  List.map (fun (e : Lxcn.t) ->
    let (w, ftrs) = e.Lxcn.syntactic_cat in
    { e with Lxcn.syntactic_cat = (w, List.map (fun f ->
        if f = (StatP, CRight) then (StatPv, CRight) else if f = (SLvP, Cat) then (SLvPv, Cat) else f) ftrs) })
    (holder_star @ holder_star_w @ holder_sg)
let swap_feat a b (es : Lxcn.t list) =
  List.map (fun (e : Lxcn.t) -> let (w, ftrs) = e.Lxcn.syntactic_cat in
    { e with Lxcn.syntactic_cat = (w, List.map (fun f -> if f = a then b else f) ftrs) }) es
let slvpv_twin (es : Lxcn.t list) : Lxcn.t list =
  List.map (fun (e : Lxcn.t) ->
    let (w, ftrs) = e.Lxcn.syntactic_cat in
    if not (List.exists (fun (c, sl) -> c = SLvP && sl <> Cat) ftrs) then failwith "slvpv_twin: entry has no SLvP SELECTOR";
    { e with Lxcn.syntactic_cat = (w, List.map (fun (c, sl) -> if c = SLvP && sl <> Cat then (SLvPv, sl) else (c, sl)) ftrs) })
    es
let statv_selectors =
  slvpv_twin (stative_twin_overt perf_have @ stative_twin_overt perf_have_inf @ stative_twin_overt modal_nec @ stative_twin_overt modal_poss
                @ stative_twin_overt modal_cannot @ stative_twin_overt modal_might @ stative_twin_overt not_low
                @ stative_twin_overt to_ecm @ stative_twin_overt to_inf)

(* DPsl twins of the agentive subject sites (Diesing 1992 (14)): rewrites the first (DP,Right) only, the subject; the stative sites are deliberately absent *)
let to_dpsl (es : Lxcn.t list) : Lxcn.t list =
  List.map (fun (e : Lxcn.t) ->
    let (words, feats) = e.Lxcn.syntactic_cat in
    let swapped = ref false in
    let feats' = List.map (fun f ->
        if f = (DP, Right) && not !swapped then (swapped := true; (DPsl, Right)) else f) feats in
    { e with Lxcn.syntactic_cat = (words, feats') }) es

(* `there are boys in the lake': pivot and predicate form a small clause before the copula; (K,Pos) checks the pivot in situ (D24) *)
let sc_head = makelexcat
[(APredSL,Right);(DPpiv,Right);(SC,Cat)]
(function _ -> Lambda (CF (S,TF), function p ->
   Lambda (PE, function xx -> Lambda (PS, function ss -> Lambda (S, function s -> held_anchor ss s @@
     Conj (T ("Holder", [ss; xx]),
           Un (V "se", Impl (AtPlurPart (V "se", ss), naiveapply p (V "se")))))))))
[("\\emp","",["(sc)"])];;

(* Twin for a mass pivot, with a singular holder; its shape must stay in clause_shapes_headable or be_there refuses it *)
let sc_head_sg = makelexcat
[(APredSL,Right);(DPpivS,Right);(SC,Cat)]
(function _ -> Lambda (CF (S,TF), function p ->
   Lambda (E, function x -> Lambda (PS, function ss -> Lambda (S, function s -> held_anchor ss s @@
     Conj (T ("Holder", [ss; x]),
           Un (V "se", Impl (AtPlurPart (V "se", ss), naiveapply p (V "se")))))))))
[("\\emp","",["(sc-sg)"])];;

let be_there =
  List.concat_map (fun t ->
    makelexcat
      [(SC,Right);(SLvPw,Cat)]
      (function _ -> Lambda (t, function p -> p))
      (* be_there is exempt from agree: a there-copula agrees with the pivot, which the clause shape cannot supply; pivot agreement is not built *)
      [("are","",["are"; "is"; "were"; "was"])])
    tns_shapes

(* The pivot carries a covert (QT,SMinus), not case, so it stays in situ and q_top places its quantifier at the clause top, after tense *)
let bare_pl_piv = makelexcat
[(Npl,Right);(DPpiv,Cat);(QT,SMinus)]
(function _ -> Lambda (CF (E,TF), function p ->
   let xx = genplural 1 in
   Lambda (CF (PE,TF), function q ->
     Ex (PV xx, Conj (Un (V "x", Impl (AtPlurPart (V "x", PV xx), apply p (V "x"))),
                      apply q (PV xx))))))
[("\\emp","",["(bare-pl-piv)"])];;

let bare_mass_piv = makelexcat
[(Nmass,Right);(DPpivS,Cat);(QT,SMinus)]
(function _ -> Lambda (CF (E,TF), function p ->
   let x = gensingular 1 in
   Lambda (CF (E,TF), function q ->
     Ex (V x, Conj (apply p (V x), apply q (V x))))))
[("\\emp","",["(bare-mass-piv)"])];;

(* the expletive is the clause's case-bearer and nothing else: vacuous, so it owes no meaning *)
let there_dp = makelexcat
[(DPexpl,Cat);(K,Minus)]
(function _ -> Vcs ())
[("there","",["there"])];;

(* D179: event nouns denote eventualities; a battle is one, so its time and history are its own *)
let n_ev = makelexcat [(Nev,Cat)] (function z -> Lambda (S, function e -> T (z, [e])))
  ([("battle","battle",["battle"])]
   (* D234: harm-denoting event nouns, for the objects of `cause' and `prevent'; loss and damage stay count/mass nouns too *)
   @ List.map (fun w -> (w, w, [w])) ["loss"; "harm"; "damage"; "injury"; "collision"; "crash"; "accident"; "rejection"; "denial"; "misrepresentation"]
   (* D274: event nouns that can be the subject of a causative, through voice_cause *)
   @ List.map (fun w -> (w, w, [w])) ["shot"; "gunshot"; "blow"; "storm"; "explosion"; "blast"])

(* D234: the definite event description, Iota over eventualities; only `cause' selects DPev *)
let the_ev = makelexcat [(Nev,Right);(DPev,Cat);(K,Minus)]
  (function _ -> Lambda (CF (S,TF), function p -> let e = genevent 1 in Iota (e, naiveapply p (V e))))
  [("the","",["the"])]

(* D234: `x caused y', the verb's eventuality is y itself, so caus's cause({s},e) relates the subject's act to y (Wyner et al. 2012's missing agentive cause) *)
let cause_ev = makelexcat [(DPev,Right);(KObj,Pos);(VB,Cat)]
  (function z -> Lambda (S, function y -> Lambda (S, function e -> Identity (e, y))))
  [("cause","cause",["cause";"causes";"caused";"causing"])]
let compound_ev = makelexcat
[(Nev,Right);(N,Right);(Nev,Cat)]
(function _ -> Lambda (CF (S,TF), function head -> Lambda (CF (E,TF), function modifier -> if adj_homograph modifier then Uncomposed else
   Lambda (S, function e -> Conj (naiveapply head e, Ex (V "y", Conj (naiveapply modifier (V "y"), T ("Compound-rel", [e; V "y"]))))))))
[("\\emp","",["(compound-ev)"])];;
(* D179: `there is' over an event pivot is cheap existence; what tense locates is the pivot's own eventuality, closed inside any negation *)
let a_ev = makelexcat [(Nev,Right);(DPpivI,Cat)] (function _ -> Lambda (CF (S,TF), function p -> p)) [("a","",["a";"an"])]
let sc_exist = makelexcat
[(DPpivI,Right);(SC,Cat)]
(function _ -> Lambda (CF (S,TF), function p -> Lambda (PS, function ss -> Lambda (S, function s -> held_anchor ss s @@ naiveapply p s))))
[("\\emp","",["(sc-exist)"])];;

(* D177: a temporal adverb after an existential's small clause locates the state; its own category, so no manner adverb reaches a state *)
let adv_tmp =
  List.concat_map (fun (word, rel) ->
    makelexcat [(AdvTmp,Cat)]
      (function _ -> Lambda (S, function e -> let i = V "i_adv" in Ex (i, Conj (T ("Tau", [e; i]), rel i))))
      [(word, "", [word])])
    temporal_adverbs
let sc_temporal =
  makelexcat [(AdvTmp,Right);(SC,Right);(SC,Cat)]
    (function _ -> Lambda (CF (S,TF), function adv -> Lambda (CF (PS, CF (S,TF)), function p ->
       Lambda (PS, function ss -> Lambda (S, function s -> Conj (naiveapply (naiveapply p ss) s, naiveapply adv s))))))
    [("\\emp","",["(sc-tmp)"])]

(* D177: the there-copula's bare form for `will'; headword `are' as `be_there''s, so neither copula splitter re-mints it *)
let be_there_inf =
  List.concat_map (fun t ->
    makelexcat [(SC,Right);(SLvPw,Cat);(INF,SMinus)] (function _ -> Lambda (t, function p -> p)) [("are","",["be"])])
    tns_shapes

(* D177/D178: `it is ADJ that S'; the history is the clause's world of evaluation, the moment the copula state's run time *)
let modal_adj_content z s q =
  let i = V "i_t" and h = V "w_h" in
  let at_moment body = Ex (i, Conj (T ("Tau", [s; i]), body)) in
  match z with
  | "Settled" -> at_moment (Un (h, Impl (T ("Agree", [world_actual; h; i]), naiveapply q h)))
  | "Possible" -> at_moment (Ex (h, Conj (T ("Agree", [world_actual; h; i]), naiveapply q h)))
  | _ -> naiveapply q world_actual
let sc_adj_that = makelexcat
[(ThatP,Right);(SCt,Cat)]
(function z -> Lambda (CF (W,TF), function q ->
   Lambda (PS, function ss -> Lambda (S, function s -> held_anchor ss s @@ modal_adj_content z s q))))
[("true","True",["true"]); ("settled","Settled",["settled"]); ("necessary","Settled",["necessary"]); ("possible","Possible",["possible"])];;
let be_it =
  List.concat_map (fun t ->
    makelexcat [(SCt,Right);(SLvPt,Cat)] (function _ -> Lambda (t, function p -> p)) [("are","",["is";"was"])]
    @ makelexcat [(SCt,Right);(SLvPt,Cat);(INF,SMinus)] (function _ -> Lambda (t, function p -> p)) [("are","",["be"])])
    tns_shapes
(* D399: `it happened / came to pass that S', be_it over `true that S' in one head: the that-clause holds at the actual world *)
let happen_that =
  let sem = function _ -> Lambda (CF (W,TF), function q ->
    Lambda (PS, function ss -> Lambda (S, function s -> held_anchor ss s @@ modal_adj_content "True" s q))) in
  makelexcat [(ThatP,Right);(SLvPt,Cat);(PST,SMinus)] sem [("happen","",["happened"])]
  @ makelexcat [(ThatP,Right);(SLvPt,Cat)] sem [("happen","",["happens"])]
  @ makelexcat [(ThatP,Right);(HapPass,Cat)] (function _ -> Lambda (CF (W,TF), function q -> q)) [("pass","",["pass"])]
  @ makelexcat [(HapPass,Right);(HapTo,Cat)] (function _ -> Lambda (CF (W,TF), function q -> q)) [("to","",["to"])]
  @ makelexcat [(HapTo,Right);(SLvPt,Cat);(PST,SMinus)] sem [("come","",["came"])]
(* D358: `it is A to VP': on every normal occasion of the state (D251's GEN), its holder can VP, and that event is A *)
let it_adj_to = makelexcat [(ToC,Right);(SCt,Cat)]
  (function z -> Lambda (CF (E, CF (S, CF (S, TF))), function p ->
     Lambda (PS, function ss -> Lambda (S, function s -> held_anchor ss s @@
       gen_occ s (fun o ->
         let x = V "x_arb" and w = V "w_arb" and e1 = V "s_arb1" and e2 = V "s_arb2" in
         Ex (x, Conj (T ("Holder", [o; x]), Ex (w, Conj (T ("Acc", [o; w]),
           at_world (Ex (e1, Ex (e2, Conj (naiveapply (naiveapply (naiveapply p x) e1) e2,
             Conj (T ("Wld", [e2; w]), T (z, [e2])))))) w)))))))))
  (List.map (fun a -> (a, String.capitalize_ascii a, [a])) ["easy"; "hard"; "safe"; "wise"; "absurd"])
(* D177: the expletive `it', vacuous as `there_dp' is; EXPL, because `explmg' is not in the English lexicon and nothing live selects EXPL but `it_ex' *)
let it_expl = makelexcat [(EXPL,Cat);(K,Minus)] (function _ -> Vcs ()) [("it","",["it"])]
let it_ex =
  List.concat_map (fun t ->
    makelexcat [(SLvPt,Right);(EXPL,Right);(SLvP,Cat)] (function _ -> Lambda (t, function p -> p)) [("\\emp","",["(it-ex)"])])
    tns_shapes
(* D354: `is it ...', it_ex with the copula raised past the expletive, into D329's tns_auxq_there *)
let it_ex_q =
  List.concat_map (fun t ->
    makelexcat [(SLvPt,CRight);(EXPL,Right);(SLvPq,Cat)] (function _ -> Lambda (t, function p -> p)) [("\\emp","",["(it-q)"])])
    tns_shapes

(* D354: pied-piped `for whom': a null `for xrel' PP in the gap; `whom' checks WHw and `for' WHfor, so the operator is starved unless both words occur *)
let rel_op_for = makelexcat [(PP,Cat);(WHw,Minus);(WHfor,Minus)]
  (function _ -> Lambda (S, function e -> T ("For", [e; V "xrel"]))) [("\\emp","",["(rel-op-for)"])]
let whom_for = List.concat_map (fun ev -> makelexcat [(VP,Right);(WHw,Pos);(WhomC,Cat)]
  (function _ -> Lambda (CF (ev, CF (S,TF)), function p -> p)) [("whom","",["whom"])]) [PS; S]
let rel_body p x = subst_var (V "xrel") x (existential_closure_top p)
let relativizer_for = List.concat_map (fun ev ->
  makelexcat [(WhomC,Right);(WHfor,Pos);(RC,Cat)]
    (function _ -> Lambda (CF (ev, CF (S,TF)), function p -> Lambda (E, function x -> rel_body p x)))
    [("for","",["for"])]) [PS; S]

(* D354: the cleft `it is X that S' (Percus 1997): S(X) at issue; pi existence and Buring & Kriz's homogeneous exhaustivity, S(X) -> only X *)
let cleft_pi p x = let y = V "y_cleft" in
  Conj (Ex (y, rel_body p y), Impl (rel_body p x, Un (y, Impl (rel_body p y, Identity (y, x)))))
(* the focus DP is the relativizer's specifier; CleftL starves these items unless be_cleft or the cleft `not' is in the sentence *)
let cleft_rel =
  List.concat_map (fun ev -> List.concat_map (fun (sel, words) ->
    let ty = CF (ev, CF (S,TF)) in
    let pi = function _ -> Lambda (ty, function p -> Lambda (E, function x -> cleft_pi p x)) in
    makelexcat ~presup:pi (sel @ [(DP,Right);(K,Pos);(SCt,Cat);(CleftL,SMinus)])
      (function _ -> Lambda (ty, function p -> Lambda (E, function x ->
         Lambda (PS, function ss -> Lambda (S, function s -> held_anchor ss s @@ rel_body p x)))))
      words
    @ makelexcat ~presup:pi (sel @ [(DP,Right);(K,Pos);(SCn,Cat);(CleftL,SMinus)])
      (function _ -> Lambda (ty, function p -> Lambda (E, function x -> rel_body p x)))
      words)
    [([(VP,Right);(WH,Pos)], [("who","",["who";"that";"whom";"which"])]);
     ([(WhomC,Right);(WHfor,Pos)], [("for","",["for"])])]) [PS; S]
(* be_it checking a cleft's CleftL, so the cleft twins are starved in a sentence without is/was/be *)
let be_cleft = List.map (fun (e : Lxcn.t) -> let (w, fs) = e.Lxcn.syntactic_cat in
  { e with Lxcn.syntactic_cat = (w, List.concat_map (fun f -> if f = (SCt,Right) then [f; (CleftL,SPos)] else [f]) fs) }) be_it
let cleft_not = makelexcat [(SCn,Right);(CleftL,SPos);(SCt,Cat)]
  (function _ -> Lambda (TF, function q -> Lambda (PS, function ss -> Lambda (S, function s -> held_anchor ss s @@ Neg q))))
  [("not","",["not"])]

(* D421: pied-piped `P which/whom': the PP composes in place as P(e, xrel); its WHpp moves its string to the null relativizer's specifier *)
let which_rw = makelexcat [(DPrw,Cat);(K,Minus)] (function _ -> V "xrel") [("which","",["which";"whom"])]
let prep_rw = makelexcat [(DPrw,Right);(K,Pos);(Prw,Cat)]
  (function z -> Lambda (E, function y -> Lambda (S, function e -> T (z,[e;y])))) prep_rows
let pp_raise_rw = makelexcat [(Prw,CRight);(PP,Cat);(WHpp,Minus)] (function _ -> Vcs ()) [("\\emp","",["(pp-raise-rw)"])]
let relativizer_pp = List.concat_map (fun ev -> makelexcat [(VP,Right);(WHpp,Pos);(RC,Cat)]
  (function _ -> Lambda (CF (ev, CF (S,TF)), function p -> Lambda (E, function x -> rel_body p x)))
  [("\\emp","",["(relativizer-pp)"])]) [PS; S]
(* D483: the question twin, `to whom', `in what lake': the PP composes in place as P(e, xwh) and owes the WHQO every fronted wh owes *)
let wh_pp =
  makelexcat [(DPqw,Cat);(K,Minus)] (function _ -> V "xwh") [("what","",["what";"whom"])]
  @ List.concat_map (fun (n, f) -> makelexcat [(n,Right);(DPqw,Cat);(K,Minus)] (function _ -> Lambda (CF (E,TF), function p -> f p)) [("which","",["which";"what"])])
      [(N, wh_n); (Nmass, wh_n); (Npl, wh_npl false)]
  @ List.concat_map (fun ty -> makelexcat [(DPqw,Right);(K,Pos);(Pqw,Cat)]
        (function z -> Lambda (ty, function y -> Lambda (S, function e -> T (z,[e;y])))) prep_rows
      (* `of what' under an adjective or verb taking of_inq's `of' *)
      @ makelexcat [(DPqw,Right);(KObj,Pos);(OfInq,Cat);(WHQO,Minus)] (function _ -> Lambda (ty, function y -> y)) [("of","",["of"])]) [E; PE]
  @ List.concat_map (fun c -> makelexcat [(Pqw,CRight);(c,Cat);(WHQO,Minus)] (function _ -> Vcs ()) [("\\emp","",["(pp-raise-qw)"])]) [PP; APred]
(* D483: `for what reason' is wh_adv's `why' *)
let for_reason =
  makelexcat [(RsnW,Cat)] (function z -> Name z) [("reason","reason",["reason"]); ("cause","cause",["cause"])]
  @ makelexcat [(RsnW,Right);(WhRsn,Cat)] (function _ -> Lambda (E, function n -> n)) [("what","",["what";"which"])]
  @ List.concat_map (fun adv -> makelexcat [(WhRsn,Right);(adv,Cat);(WHQO,Minus)]
      (function _ -> Lambda (E, function _ -> Lambda (S, function e -> T ("Reason", [e; V "xwh"])))) [("for","",["for"])]) [AdvP; AdvSt]
(* D423: relative `where' is `at which', a pro-PP owing the same WHpp *)
let where_rel = makelexcat [(PP,Cat);(WHpp,Minus)]
  (function _ -> Lambda (S, function e -> T ("At", [e; V "xrel"]))) [("where","",["where"])]
(* D422: the contact relative's operator has object case only, so no subject or P licensor checks it *)
let rel_op_contact = makelexcat [(DP,Cat);(KObj,Minus);(WHc,Minus)] (function _ -> V "xrel") [("\\emp","",["(rel-op-contact)"])]
let relativizer_contact = List.concat_map (fun ev -> makelexcat [(VP,Right);(WHc,Pos);(RC,Cat)]
  (function _ -> Lambda (CF (ev, CF (S,TF)), function p -> Lambda (E, function x -> rel_body p x)))
  [("\\emp","",["(relativizer-contact)"])]) [PS; S]

(* The pivot slot rejects every definite by selection: only bare_pl and the mass determiners project DPsl *)
let there_ex =
  List.concat_map (fun t ->
    makelexcat
      [(SLvPw,Right);(DPexpl,Right);(SLvP,Cat)]
      (function _ -> Lambda (t, function p -> p))
      [("\\emp","",["(there)"])])
    tns_shapes

(* D503: `there are creatures who S': the pivot with the relative predicated of it (of each member); the copula adds no tense, the relative's own locates its eventuality; it checks the pivot's QT, so the clause embeds *)
let there_rel_coda =
  makelexcat [(RC,Right);(DPpivS,Right);(SCr,Cat)]
    (function _ -> Lambda (CF (E,TF), function rc -> Lambda (E, function x -> naiveapply rc x)))
    [("\\emp","",["(sc-rel)"])]
  @ List.concat_map (fun r -> makelexcat [(r,Right);(DPpiv,Right);(SCr,Cat)]
      (function _ -> Lambda (CF (E,TF), function rc -> Lambda (PE, function xx ->
         Un (V "x", Impl (AtPlurPart (V "x", xx), naiveapply rc (V "x"))))))
      [("\\emp","",["(sc-rel-pl)"])]) [RC; RCpl]
  @ List.concat_map (fun ws -> makelexcat [(SCr,Right);(DPexpl,Right);(QT,SPos);(TP,Cat)]
      (function _ -> Lambda (TF, function p -> p)) [("are","",ws)]) [["is"; "are"]; ["was"; "were"]]

(* D329: there_ex with the copula head-moved, so its string heads SLvPq and can invert; SLvPq feeds only the TAuxQ heads *)
let there_ex_q =
  List.concat_map (fun t ->
    makelexcat
      [(SLvPw,CRight);(DPexpl,Right);(SLvPq,Cat)]
      (function _ -> Lambda (t, function p -> p))
      [("\\emp","",["(there-q)"])])
    tns_shapes
let tns_auxq_there =
  tns_entry [(SLvPq,CRight);(TAuxQ,Cat)] ["(tns-there-aux)"] deictic_pres true
  @ tns_entry [(SLvPq,CRight);(PST,SPos);(TAuxQ,Cat)] ["(tns-past-there-aux)"] deictic_past true
(* D484: main-verb `have' inverted, `have you a son': the tense raises it to TAuxQ; recognize.ml admits no other verb *)
let tns_have_q = List.concat_map (fun hvq ->
  tns_entry ~agr:agr_sg3 ([(LvP,CLeftO)] @ hvq @ [(TAuxQ,Cat)]) ["(tns-have-q)"] deictic_pres false
  @ tns_entry ([(LvP,CLeftO)] @ hvq @ [(PST,SPos);(TAuxQ,Cat)]) ["(tns-past-have-q)"] deictic_past false) [[]; [(HVQ,SPos)]]
(* D333: the PPI modals (would, must, should, might) raised for inversion only, so neg_aux cannot scope `not' over them *)
let tns_auxq_ppi = tns_entry [(ModPPI,CRight);(TAuxQ,Cat)] ["(tns-modppi-aux)"] deictic_pres false

(* voice_hm_trn is an agentive subject site too: without its twin a bare mass subject cannot take a plural object *)
let agentive_dpsl =
  to_dpsl (voice_hm @ voice_hm_trn @ vstar_recip @ vstar_recip_obj @ vstar_w_recip
           @ vstar_hm @ vstar_w_hm @ vstar_hm_t @ vstar_w_hm_t)

(* Stage-level stative twins: DP -> DPsl and StatP -> StatPsl together, so only a stage-level predicate gets the existential reading; the _co heads stay out *)
let stative_dpsl =
  List.map (fun (e : Lxcn.t) ->
    let (words, feats) = e.Lxcn.syntactic_cat in
    let feats' = List.map (fun f ->
        if f = (StatP, CRight) then (StatPsl, CRight)
        else if f = (DP, Right) then (DPsl, Right) else f) feats in
    { e with Lxcn.syntactic_cat = (words, feats') })
    (holder_star @ holder_star_w @ holder_sg)

let holder_num =
  let sl es = swap_feat (DP,Right) (DPsl,Right) (swap_feat (StatP,CRight) (StatPsl,CRight) es) in
  swap_feat (StatP,CRight) (StatPs,CRight) holder_sg
  @ swap_feat (StatP,CRight) (StatPpl,CRight) (holder_star @ holder_star_w)
  @ swap_feat (StatPsl,CRight) (StatPsls,CRight) (sl holder_sg)
  @ swap_feat (StatPsl,CRight) (StatPslpl,CRight) (sl (holder_star @ holder_star_w))
  @ swap_feat (StatP,Right) (StatPpl,Right) and_statp_cum

(* D351: present `are' at rel_op_agr's singular operator (`those who are wise'), licensed only by its SG3R at the stative tense *)
let be_pred_rel = List.map (fun (e : Lxcn.t) -> { e with Lxcn.morphology = infl ["are"] }) (swap_feat (StatP,Cat) (StatPr,Cat) be_pred)
let holder_sg_rel = swap_feat (StatP,CRight) (StatPr,CRight) (swap_feat (SLvP,Cat) (SLvPr,Cat) holder_sg)
let tns_pres_stat_rel = tns_entry ~agr:(fun _ -> [(SG3R,SPos)]) [(SLvPr,Right);(TP,Cat)] ["(tns-stat-rel)"] deictic_pres true

(* D291: `full of DP': `of' is a category only `full' selects, KObj keeping its DP on the right as by_agent does; FullOf is uninterpreted *)
let of_full = List.concat_map (fun ty -> makelexcat [(DP,Right);(KObj,Pos);(OfF,Cat)]
  (function _ -> Lambda (ty, function y -> y)) [("of","",["of"])]) [E; PE]
let full_of = List.concat_map (fun ty ->
  makelexcat [(OfF,Right);(P,Cat)]
    (function z -> Lambda (ty, function y -> Lambda (E, function x -> T (z,[x;y])))) [("full","FullOf",["full"])]
  @ makelexcat [(OfF,Right);(PA,Cat)]
    (function z -> Lambda (ty, function y -> Lambda (S, function s -> T (z,[s;y])))) [("full","FullOf",["full"])]) [E; PE]
  @ to_dpsl of_full
(* D496: `full of' over an existential bare plural or bare mass noun, the quantifier taken whole and scoped under FullOf, as idm_catch's `of' takes it *)
let full_of_ex = List.concat_map (fun ty ->
  let qty = CF (CF (ty,TF),TF) in
  makelexcat [(DPsl,Right);(KObj,Pos);(OfF,Cat)] (function _ -> Lambda (qty, function q -> q)) [("of","",["of"])]
  @ List.concat_map (fun (c, te) -> makelexcat [(OfF,Right);(c,Cat)]
      (function z -> Lambda (qty, function q -> Lambda (te, function x -> naiveapply q (Lambda (ty, function y -> T (z,[x;y]))))))
      [("full","FullOf",["full"])]) [(P, E); (PA, S)]) [E; PE]
(* D505: the of-phrase of `deprive x of y' over an existential bare y, its quantifier taken whole *)
let deprive_ex = List.concat_map (fun ty ->
  makelexcat [(DPsl,Right);(KObj,Pos);(OfDep,Cat);(OCT,Minus)] (function _ -> Lambda (CF (CF (ty,TF),TF), function q -> q)) [("of","",["of"])]) [E; PE]
(* D496, D505: an adnominal preposition over an existential bare plural, its quantifier taken whole, since quantify_in_under_property types an adnominal complement to E *)
let prep_n_dpsl_pl = makelexcat [(DPsl,Right);(K,Pos);(P,Cat)]
  (function z -> Lambda (CF (CF (PE,TF),TF), function q -> Lambda (E, function x -> naiveapply q (Lambda (PE, function y -> T (z,[x;y]))))))
  (List.filter (fun (r, _, _) -> r <> "Like") prep_rows @ [("of","poss",["of"])])
(* D505: the existential bare object of a verb with a clause or infinitive after it (`besought death to come', `let boys run'); KObj2 as D309 *)
let oc_dpsl = swap_feat (KObj,Pos) (KObj2,Pos) (to_dpsl (List.filter (fun (e : Lxcn.t) -> match snd e.Lxcn.syntactic_cat with
    | (DP,Right) :: (KObj,Pos) :: ((ToCO | ToCOn | BareCO | InfC | InqC),Right) :: _ -> true | _ -> false)
  (oc_directive @ oc_permission @ oc_cause @ oc_deploy @ oc_theme @ oc_compel @ bare_roots @ inform_root @ ask_q_dp)))

(* D73: complement twins taking DPsl, so a bare mass object or PP complement has its existential reading *)
let object_dpsl = to_dpsl (transvp @ prep_v @ prep_pred @ prep_n)
(* D299: a bare plural PP complement closes inside the PP, leaving no QT mover, so it can sit in an ATB conjunct *)
let object_dpsl_pl = to_dpsl prep_v_pl
(* D309: the existential bare plural as a direct object; the twin keeps (TRN,SMinus), so only transvp_pl_trn's Voice heads take it *)
(* KObj2 lands only in the complement, so a plural noun before the verb builds no shifted object item *)
let object_dpsl_pl_obj = swap_feat (KObj,Pos) (KObj2,Pos) (to_dpsl transvp_pl_trn)
(* D312: the heavy-NP-shift twin's existential bare-plural object; to_dpsl skips the PP selector, which is not a DP *)
let object_dpsl_hnps = to_dpsl transvp_hnps_pl_trn
(* D330: the particle-before-object twin's existential bare-plural object *)
let object_dpsl_prt = to_dpsl (transvp_prt_pl_trn @ transvp_prt)

(* D74: adnominal -ing participle (`a fox seeing him'), its agent bound to the noun; the event gets no Tau, as a reduced relative's time is not modelled *)
let ing_n =
  (* the event stays open until ing_adjoin, so a particle or PP can modify it *)
  let close v = Lambda (E, function x -> Lambda (S, function s -> Conj (naiveapply v s, T ("Agent", [s; x])))) in
  List.filter_map (fun (e : Lxcn.t) ->
    let (w, feats) = e.Lxcn.syntactic_cat in
    let ings = List.filter is_ing_form (Inflection.elements e.Lxcn.morphology) in
    if ings = [] || not (List.mem (VB,Cat) feats) then Stdlib.Option.none
    else Stdlib.Option.some { e with
      Lxcn.morphology = infl ings;
      Lxcn.syntactic_cat = (w, List.filter_map (fun f ->
          if f = (VB,Cat) then Stdlib.Option.some (IngN,Cat)
          else if f = (TRN,SMinus) then Stdlib.Option.none else Stdlib.Option.some f) feats);
      Lxcn.expression =
        (if List.mem (DP,Right) feats || List.mem (DPsl,Right) feats then
           (match e.Lxcn.expression with Lambda (t, g) -> Lambda (t, function y -> close (g y)) | x -> x)
         else close e.Lxcn.expression) })
    (iv1 @ transvp @ transvp_pl_trn @ object_dpsl_pl_obj @ to_dpsl transvp)

(* D374: ing_n over the particle-before-object entries (`yielding up her breath'): Agent under the particle's and the object's lambdas *)
let ing_n_prt =
  let close v = Lambda (E, function x -> Lambda (S, function s -> Conj (naiveapply v s, T ("Agent", [s; x])))) in
  List.filter_map (fun (e : Lxcn.t) ->
    let (w, feats) = e.Lxcn.syntactic_cat in
    let ings = List.filter is_ing_form (Inflection.elements e.Lxcn.morphology) in
    if ings = [] || not (List.mem (VB,Cat) feats) then Stdlib.Option.none
    else Stdlib.Option.some { e with
      Lxcn.morphology = infl ings;
      Lxcn.syntactic_cat = (w, List.filter_map (fun f ->
          if f = (VB,Cat) then Stdlib.Option.some (IngN,Cat)
          else if f = (TRN,SMinus) then Stdlib.Option.none else Stdlib.Option.some f) feats);
      Lxcn.expression = (match e.Lxcn.expression with
        | Lambda (t, g) -> Lambda (t, function p -> match g p with
            | Lambda (t2, g2) -> Lambda (t2, function y -> close (g2 y))
            | x -> x)
        | x -> x) })
    (transvp_prt @ transvp_prt_pl_trn)

(* D328: the that-clause participle (`saying that S'), ing_n's build over attitude_cp: Agent under the clause's lambda, the ATT licensee dropped *)
let ing_of_att es =
  List.filter_map (fun (e : Lxcn.t) ->
    let (w, feats) = e.Lxcn.syntactic_cat in
    let ings = List.filter is_ing_form (Inflection.elements e.Lxcn.morphology) in
    if ings = [] || not (List.mem (VB,Cat) feats) then Stdlib.Option.none
    else Stdlib.Option.some { e with
      Lxcn.morphology = infl ings;
      Lxcn.syntactic_cat = (w, List.filter_map (fun f ->
          if f = (VB,Cat) then Stdlib.Option.some (IngN,Cat)
          else if f = (ATT,SMinus) then Stdlib.Option.none else Stdlib.Option.some f) feats);
      Lxcn.expression = (match e.Lxcn.expression with
        | Lambda (t, g) -> Lambda (t, function q -> let v = g q in
            Lambda (E, function x -> Lambda (S, function s -> Conj (naiveapply v s, T ("Agent", [s; x])))))
        | x -> x) })
    es
let ing_cp = ing_of_att attitude_cp

(* D268: the past participle as an IngN (`persuaded by these words', `the cat wounded by the boys'): the transitive's own meaning, its patient the controller *)
let psv_n =
  List.filter_map (fun (e : Lxcn.t) ->
    let (w, feats) = e.Lxcn.syntactic_cat in
    let parts = List.filter (fun f -> is_participle_form f || List.mem f Open_class.syncretic_pasts || List.mem f base_participles)
                  (Inflection.elements e.Lxcn.morphology) in
    (* `had' is the perfect auxiliary's form too, and a participle twin of `have' reads `who had captured him' as an adjunct *)
    if parts = [] || List.mem "had" parts || not (List.mem (VB,Cat) feats) || not (List.mem (DP,Right) feats) then Stdlib.Option.none
    else Stdlib.Option.some { e with
      Lxcn.morphology = infl parts;
      Lxcn.syntactic_cat = (w, List.filter_map (fun f ->
          if f = (VB,Cat) then Stdlib.Option.some (IngN,Cat)
          else if f = (DP,Right) || f = (KObj,Pos) then Stdlib.Option.none else Stdlib.Option.some f) feats) })
    transvp
(* D389: psv_n for `deprived of y', the of-phrase taken first and the patient left as the controller *)
let deprive_psv = List.concat_map (fun ty -> makelexcat [(OfDep,Right);(OCT,Pos);(IngN,Cat)]
  (function z -> Lambda (ty, function y -> Lambda (E, function x ->
     Lambda (S, function s -> Conj (Conj (T (z,[s]), T ("patient",[s;x])), T ("Of",[s;y]))))))
  [("deprive","deprive",["deprived"])]) [E; PE]

(* D134: `having' + a past participle joins the -ing participle's sites; the perfect's precedence is not modelled, as that participle's time is not *)
let prf_n =
  let close v = Lambda (E, function x -> Lambda (S, function s -> Conj (naiveapply v s, T ("Agent", [s; x])))) in
  List.filter_map (fun (e : Lxcn.t) ->
    let (w, feats) = e.Lxcn.syntactic_cat in
    let parts = List.filter (fun f -> is_participle_form f || List.mem f Open_class.syncretic_pasts)
                  (Inflection.elements e.Lxcn.morphology) in
    if parts = [] || not (List.mem (VB,Cat) feats) then Stdlib.Option.none
    else Stdlib.Option.some { e with
      Lxcn.morphology = infl parts;
      Lxcn.syntactic_cat = (w, List.filter_map (fun f ->
          if f = (VB,Cat) then Stdlib.Option.some (PrfN,Cat)
          else if f = (TRN,SMinus) then Stdlib.Option.none else Stdlib.Option.some f) feats);
      Lxcn.expression =
        (if List.mem (DP,Right) feats || List.mem (DPsl,Right) feats then
           (match e.Lxcn.expression with Lambda (t, g) -> Lambda (t, function y -> close (g y)) | x -> x)
         else close e.Lxcn.expression) })
    (iv1 @ transvp @ transvp_pl_trn @ object_dpsl_pl_obj)
let having_prf = makelexcat [(PrfN,Right);(IngN,Cat)]
  (function _ -> Lambda (CF (E, CF (S,TF)), function p -> p)) [("having","",["having"])]

(* D452: a participle's reflexive object (`perching herself on a branch'): the patient is the participle's own controller, and the reflexive's word is only checked against it *)
let refl_ctl = makelexcat [(RflC,Cat);(K,Minus)] (function z -> V z)
  [("himself","xhe",["himself"]);("herself","xshe",["herself"]);("itself","xit",["itself"]);
   ("myself","xspeaker",["myself"]);("yourself","xaddressee",["yourself"]);("thyself","xaddressee",["thyself"])]
let pro_families = [["xhe";"xhim"]; ["xshe";"xher"]; ["xit"]; ["xspeaker"]; ["xaddressee"]]
(* nouns carry no gender, so a third-person reflexive refuses only another pronoun or a plurality; an indexical refuses any other closed term but agent_of's description *)
let refl_fits y x = match y, x with
  | V q, V p -> (match List.find_opt (List.mem p) pro_families with Some f -> List.mem q f || not (List.exists (List.mem q) pro_families) | None -> true)
  (* a present-tense `you' has only its plural entry *)
  | V "xaddressee", PV "xxaddressees" -> true
  | _, (PV _ | PIota _ | Sing _) -> false
  | V ("xspeaker" | "xaddressee"), Name _ -> false
  | V ("xspeaker" | "xaddressee"), Iota (_, Ex (V "s_ctl", _)) -> true
  | V ("xspeaker" | "xaddressee"), Iota _ -> false
  | _ -> true
let refl_part cat keep =
  makelexcat [(RflC,Right);(KObj,Pos);(cat,Cat)]
    (function z -> Lambda (E, function y -> Lambda (E, function x -> if not (refl_fits y x) then Uncomposed else
       Lambda (S, function s -> Conj (Conj (T (z,[s]), T ("patient",[s;x])), T ("Agent",[s;x]))))))
    (List.filter_map (fun (w, z, forms) -> match List.filter keep forms with [] -> Stdlib.Option.none | fs -> Stdlib.Option.some (w, z, fs)) transitive_words)
let refl_ing = refl_part IngN is_ing_form
  @ refl_part PrfN (fun f -> f <> "had" && (is_participle_form f || List.mem f Open_class.syncretic_pasts))
let pt_refuses pt x = any_node (fun e -> e = Uncomposed) (naiveapply (naiveapply pt x) (V "s_rfchk"))

(* CRight, not Right: head movement puts the participle before its case-moved object, as pp_raise does for P *)
let ing_adjoin_at ncat = makelexcat
[(IngN,CRight);(ncat,Right);(ncat,Cat)]
(function _ -> Lambda (CF (E, CF (S,TF)), function pt -> if ncat = Npl && pt_refuses pt (PV "xx_rfchk") then Uncomposed else Lambda (CF (E,TF), function n ->
   Lambda (E, function x -> let s = V "s_ing" in Conj (naiveapply n x, Ex (s, naiveapply (naiveapply pt x) s))))))
[("\\emp","",["(ing-adjoin)"])];;
let ing_adjoin = ing_adjoin_at N @ ing_adjoin_at Npl

(* D385: a negated participle's own event is vacuous, so no modifier or depictive may land on it *)
let ing_negated pt = match (try naiveapply (naiveapply pt (V "x_ngchk")) (V "s_ngchk") with _ -> Uncomposed) with Neg _ -> true | _ -> false

(* a particle or verbal PP on the participle's own event, `turning about', `sending for a leech' *)
let ing_mod_at cat = makelexcat [(cat,Right);(IngN,Right);(IngN,Cat)]
  (function _ -> Lambda (CF (S,TF), function m -> Lambda (CF (E, CF (S,TF)), function p ->
     if ing_negated p || hard_misfit m (naiveapply p (V "x_hard")) then Uncomposed else
     Lambda (E, function x -> Lambda (S, function s -> Conj (naiveapply (naiveapply p x) s, naiveapply m s))))))
  [("\\emp","",["(ing-mod)"])]
(* an adverb before the participle, `slightly hissing': adv_adjoin_pre's order on the participle's own event *)
let ing_adv_pre = makelexcat [(IngN,Right);(AdvP,Right);(IngN,Cat)]
  (function _ -> Lambda (CF (E, CF (S,TF)), function p -> if ing_negated p then Uncomposed else Lambda (CF (S,TF), function m ->
     Lambda (E, function x -> Lambda (S, function s -> Conj (naiveapply (naiveapply p x) s, naiveapply m s))))))
  [("\\emp","",["(ing-adv-pre)"])]
let ing_mod = ing_mod_at PartP @ ing_mod_at PP @ ing_mod_at AdvP @ ing_adv_pre

(* D8's controller for a root that sees only its own event: the agent of the event's cause, by description (singular) *)
let agent_of s = let x = gensingular 1 in
  Iota (x, Ex (V "s_ctl", Conj (T ("cause", [Sing (V "s_ctl"); s]), T ("Agent", [V "s_ctl"; V x]))))
(* D244: the constitutive Voice's controller, the agent of the institutional event that the causes of s constitute *)
let agent_of_inst s = let x = gensingular 1 in
  Iota (x, Ex (PV "ss_ctl", Ex (V "s_ictl", Conj (T ("cause", [PV "ss_ctl"; s]),
    Conj (T ("Constitutes", [PV "ss_ctl"; V "s_ictl"]), T ("Agent", [V "s_ictl"; V x]))))))

(* D248: acting on y's behalf, the constitutive Voice's conjuncts with y as the agent: the causes of e constitute an institutional event of y's *)
let on_behalf y e = Ex (PV "ss_bhf", Ex (V "s_bhf", Conj (T ("cause", [PV "ss_bhf"; e]),
  Conj (T ("Constitutes", [PV "ss_bhf"; V "s_bhf"]), T ("Agent", [V "s_bhf"; y])))))
(* D248: `on behalf of NP' and `on X's behalf' over vacuous heads (D122's idiom); `on' projects P, so pp_raise and pp_adjoin attach it to the event *)
let behalf =
  makelexcat [(DP,Right);(K,Pos);(BhfOf,Cat)] (function _ -> Lambda (E, function y -> y)) [("of","",["of"])]
  (* as pp_raise: `of' rises back over its case-shifted object *)
  @ makelexcat [(BhfOf,CRight);(BhfOfR,Cat)] (function _ -> Vcs ()) [("\\emp","",["(bhf-raise)"])]
  @ makelexcat [(BhfOfR,Right);(BhfC,Cat)] (function _ -> Lambda (E, function y -> y)) [("behalf","",["behalf"])]
  @ makelexcat [(BhfN,Cat)] (function _ -> Lambda (E, function x -> T ("behalf", [x]))) [("behalf","",["behalf"])]
  @ makelexcat [(BhfN,Right);(BhfC,Cat)] (function z -> Lambda (CF (E,TF), function _ -> V z))
      [("his","xhe",["his"]);("her","xher",["her"]);("its","xit",["its"]);("my","xspeaker",["my"]);("your","xaddressee",["your"])]
  @ makelexcat [(BhfC,Right);(P,Cat)] (function _ -> Lambda (E, function y -> Lambda (S, function e -> on_behalf y e))) [("on","",["on"])]

(* `being' over a predicate (D117): the copula's Holder where a verb's participle has Agent, so D101/D102's adjunct sites take it *)
let being_pred = makelexcat [(APred,Right);(IngN,Cat)]
  (function _ -> Lambda (CF (S,TF), function p -> Lambda (E, function x -> Lambda (S, function s ->
     Conj (naiveapply p s, T ("Holder", [s; x]))))))
  [("being","",["being"])]
let being_nominal = makelexcat [(NPred,Right);(IngN,Cat)]
  (function _ -> Lambda (CF (E,TF), function p -> Lambda (E, function x -> Lambda (S, function s ->
     Conj (T ("Holder", [s; x]), naiveapply p x)))))
  [("being","",["being"])]

(* Free participle after the VP (`interrupted him saying'), subject-controlled; Right, not CRight, or V-to-Caus carries the participle *)
let ing_vadjoin = makelexcat [(IngN,Right);(VB,Right);(VB,Cat)]
  (function _ -> Lambda (CF (E, CF (S,TF)), function pt -> Lambda (CF (S,TF), function q ->
     Lambda (S, function s -> Conj (naiveapply q s, Ex (V "s_ing", naiveapply (naiveapply pt (agent_of s)) (V "s_ing")))))))
  [("\\emp","",["(ing-vadjoin)"])]

(* D264: the free participle before the VP (`and seizing the lamb took it'), ing_vadjoin's meaning on adv_adjoin_pre's order *)
let ing_vadjoin_pre = makelexcat [(VB,Right);(IngN,Right);(VB,Cat)]
  (function _ -> Lambda (CF (S,TF), function q -> Lambda (CF (E, CF (S,TF)), function pt ->
     Lambda (S, function s -> Conj (naiveapply q s, Ex (V "s_ing", naiveapply (naiveapply pt (agent_of s)) (V "s_ing")))))))
  [("\\emp","",["(ing-vadjoin-pre)"])]

(* D364: a free participle after `from time to time', inside the habitual: each instance carries its own saying, its agent the instance's *)
let ftt_ing =
  List.concat_map (fun (t, agr) ->
    makelexcat ([(IngN,Right);(FrqP,Right);(LvP,Right)] @ agr @ [(SLvP,Cat)])
      (function _ -> Lambda (CF (E, CF (S,TF)), function pt -> Lambda (t, function p -> Lambda (PS, function h ->
         let te = (match t with CF (a, _) -> a | _ -> PS) in
         let p' = Lambda (te, function ee -> Lambda (S, function e ->
           let body = naiveapply (naiveapply p ee) e in
           Conj (body, front_ctl ee e body (Ex (V "s_ing", naiveapply (naiveapply pt (agent_of e)) (V "s_ing")))))) in
         ftt_occ h (hab_inst p')))))
      [("\\emp","",["(ftt-ing)"])])
    [ (CF (PS, CF (S,TF)), []); (CF (S, CF (S,TF)), []); (CF (S, CF (S,TF)), [(SG3,SPos)]) ]

(* D266: a depictive adjective after the VP (`fell dead', `found the nest empty'), a state of the subject or the object whose time overlaps the event's *)
let patient_of s = let x = gensingular 1 in Iota (x, T ("patient", [s; V x]))
let mentions sub str = let n = String.length sub and m = String.length str in
  let rec go i = i + n <= m && (String.sub str i n = sub || go (i + 1)) in go 0
(* D336: a patient conjunct on the depictive's own event, so an embedded clause's patient does not count *)
let own_patient s lf = try any_node (function T ("patient", a :: _) -> (try a = s with _ -> false) | _ -> false) lf with _ -> false
(* D371: a PP's relation, or a degree with no standard (a comparative's nctx, so, too); very and quite keep DStnd *)
(* D396: and early/late, which are event adverbs there *)
(* D445: and a differential comparative, whose DStnd is the differences' standard, not the positive's *)
let refused_dep v lf = mentions ("(" ^ v ^ ",") lf || (mentions "Meas(" lf && not (mentions "DStnd(" lf))
  || mentions ("Early(" ^ v ^ ")") lf || mentions ("Late(" ^ v ^ ")") lf || mentions "DDiff(" lf
let overlap s st = let i = V "i_dep" and i1 = V "i_dep1" and i2 = V "i_dep2" in
  Ex (i, Ex (i1, Ex (i2, Conj (Conj (T ("Tau", [s; i1]), T ("Tau", [st; i2])), Conj (T ("SubInt", [i; i1]), T ("SubInt", [i; i2]))))))
let depictive_at needs_patient holder = makelexcat [(APred,Right);(VB,Right);(VB,Cat)]
  (function _ -> Lambda (CF (S,TF), function a -> Lambda (CF (S,TF), function q ->
     Lambda (S, function s -> let st = V "s_dep" in
       (* the object's depictive needs a VP with an object; an intransitive's has no patient to hold the state *)
       if needs_patient && not (own_patient s (naiveapply q s)) then Uncomposed else
       (* adjectives only: a raised PP relates the state to a second argument, and the VP already takes the PP itself *)
       if refused_dep "s_dep" (try readableLF (naiveapply a st) with _ -> "(s_dep,") then Uncomposed else
       Conj (naiveapply q s, Ex (st, Conj (Conj (naiveapply a st, T ("Holder", [st; holder s])), overlap s st)))))))
  [("\\emp","",["(depictive)"])]
let depictive = depictive_at false agent_of @ depictive_at true patient_of
(* D314: a postnominal AP with a PP on its state (`a kite sick unto death'): being_pred, ing_mod and ing_adjoin without `being'; only ApNh, which a PP makes, reaches the noun *)
let ap_null = makelexcat [(APred,Right);(ApN,Cat)]
  (function _ -> Lambda (CF (S,TF), function p ->
     (* adjectives only, as depictive_at: a predicative PP's APred relates its state to a second argument, and a PP already adjoins to the noun *)
     (* D396: nor early/late, whose `early in the morning' after a noun is the verb's adverb *)
     let g = (try readableLF (naiveapply p (V "s_apn")) with _ -> "(s_apn,") in
     if mentions "(s_apn," g || mentions "Early(s_apn)" g || mentions "Late(s_apn)" g then Uncomposed else
     Lambda (E, function x -> Lambda (S, function s -> Conj (naiveapply p s, T ("Holder", [s; x]))))))
  [("\\emp","",["(ap-null)"])]
let ap_mod_at sel = makelexcat [(PP,Right);(sel,Right);(ApNh,Cat)]
  (* a negated AP's own state is vacuous, so a PP on it would modify nothing *)
  (function _ -> Lambda (CF (S,TF), function m -> Lambda (CF (E, CF (S,TF)), function p -> if ing_negated p then Uncomposed else
     Lambda (E, function x -> Lambda (S, function s -> Conj (naiveapply (naiveapply p x) s, naiveapply m s))))))
  [("\\emp","",["(ap-mod)"])]
let ap_adjoin_at ncat = makelexcat [(ApNh,Right);(ncat,Right);(ncat,Cat)]
  (function _ -> Lambda (CF (E, CF (S,TF)), function pt -> Lambda (CF (E,TF), function n ->
     Lambda (E, function x -> let s = V "s_ing" in Conj (naiveapply n x, Ex (s, naiveapply (naiveapply pt x) s))))))
  [("\\emp","",["(ap-adjoin)"])]
let ap_adjoin = ap_null @ ap_mod_at ApN @ ap_mod_at ApNh @ ap_adjoin_at N @ ap_adjoin_at Npl

(* D303: the passive gerund, `being' over psv_n's participle with its implicit agent closed as pass_close closes it; an -ing or `being' + predicate IngN is refused *)
let being_psv = makelexcat [(IngN,Right);(IngN,Cat)]
  (function _ -> Lambda (CF (E, CF (S,TF)), function pt ->
     let g0 = (try readableLF (naiveapply (naiveapply pt (V "x_bchk")) (V "s_bchk")) with _ -> "Agent(") in
     if mentions "Agent(" g0 || mentions "Holder(" g0 || not (mentions "patient(" g0) then Uncomposed else
     Lambda (E, function x -> Lambda (S, function s -> let y = V (gensingular 1) in
       Conj (naiveapply (naiveapply pt x) s, Ex (y, T ("Agent", [s; y])))))))
  [("being","",["being"])]

(* D305: the clause's surface subject, read off its LF: a passive's patient, a copula's holder, else the agent of the cause *)
let rec conj_leaves e = match e with Conj (a, b) -> conj_leaves a @ conj_leaves b | e -> [e]
let lf_mentions v e = let n = (try readableLF v with _ -> "?") in mentions n (try readableLF e with _ -> n)
(* a term is usable outside the clause only if no binder on the path to it binds it *)
let closed_under bound x = not (List.exists (fun b -> lf_mentions b x) bound)
(* a plural subject's maximality clause: its bound variable is a Holder, not an event the Holder relation is over *)
let rec holds_var v e = match e with
  | Conj (a, b) -> holds_var v a || holds_var v b
  | Ex (_, b) -> holds_var v b
  | T ("Holder", [_; x]) -> x = v
  | _ -> false
(* the walk under the clause's binders: Conj, Ex and the restricted quantifiers' scopes *)
let rec subject_walk ee s bound e = match e with
  | Conj (a, b) -> subject_walk ee s bound a @ subject_walk ee s bound b
  | Ex (v, b) ->
      (* pass_close's Ex: its variable is the agent of the outer event and occurs in no other conjunct *)
      let leaves = conj_leaves b in
      let agent_leaf l = l = T ("Agent", [ee; v]) in
      let passive = List.exists agent_leaf leaves
        && List.for_all (fun l -> agent_leaf l || not (lf_mentions v l)) leaves in
      (if passive then [`Passive] else []) @ subject_walk ee s (v :: bound) b
  | D (_, v, _, c) | Num (_, v, _, c) | Com (_, v, _, c) | Rex (v, _, c) | Run (v, _, c) -> subject_walk ee s (v :: bound) c
  | T ("patient", [s'; x]) when s' = s && closed_under bound x -> [`Patient x]
  | T ("Holder", [e'; x]) when e' = ee && closed_under bound x -> [`Holder x]
  | Un (v, (Bicond (AtPlurPart (v', x), b) | Impl (AtPlurPart (v', x), b)))
    when v = v' && closed_under bound x && holds_var v b -> [`Holder x]
  | _ -> []
(* D460: a coordinated passive's conjuncts, each with its own events located as s *)
let rec coloc_conjuncts s e = match e with
  | Conj (a, b) -> coloc_conjuncts s a @ coloc_conjuncts s b
  | Ex (u, Ex (v, b)) when List.mem (T (coloc, [v; s])) (conj_leaves b) -> [(u, v, Ex (u, Ex (v, b)))]
  | _ -> []
let surface_subject ee s body = try
  let fs = subject_walk ee s [] body @ List.concat_map (fun (u, v, b) -> subject_walk u v [] b) (coloc_conjuncts s body) in
  let uniq l = List.sort_uniq compare l in
  let pats = uniq (List.filter_map (function `Patient x -> Some x | _ -> None) fs) in
  let hols = uniq (List.filter_map (function `Holder x -> Some x | _ -> None) fs) in
  if List.mem `Passive fs then (match pats with [x] -> x | _ -> patient_of s)
  else (match hols with [x] -> x | _ -> agent_of s)
  with Invalid_argument _ -> agent_of s

(* D452: the closed agents of the clause's own event, a plural Voice's maximality clause included *)
let rec clause_agents ee bound e = match e with
  | Conj (a, b) -> clause_agents ee bound a @ clause_agents ee bound b
  | Ex (v, b) -> clause_agents ee (v :: bound) b
  | D (_, v, _, c) | Num (_, v, _, c) | Com (_, v, _, c) | Rex (v, _, c) | Run (v, _, c) -> clause_agents ee (v :: bound) c
  | T ("Agent", [e'; x]) when e' = ee && closed_under bound x -> [x]
  | Un (v, (Bicond (AtPlurPart (v', x), Ex (u, Conj (AtPlurPart (u', ee'), T ("Agent", [u''; v'']))))
          | Impl (AtPlurPart (v', x), Ex (u, Conj (AtPlurPart (u', ee'), T ("Agent", [u''; v'']))))))
    when v = v' && v = v'' && u = u' && u = u'' && ee' = ee && closed_under bound x -> [x]
  | _ -> []
(* D452: a reflexive participle is tried on the overt agent, which the controller only describes *)
let front_refused ev psi pt =
  let ee = (match ev with PS -> PV "ss_rfclause" | _ -> V "s_rfclause") and s = V "s_rfres" in
  let body = naiveapply (naiveapply psi ee) s in
  List.exists (pt_refuses pt) (surface_subject ee s body :: (try clause_agents ee [] body with Invalid_argument _ -> []))

(* D268: a fronted free participle, `seeing this the man put a halter on him': pp_front's site; D305: controlled by the surface subject *)
let ing_front =
  List.concat_map (fun ev -> makelexcat [(ST,Right);(IngN,Right);(ST,Cat)]
    (function _ -> Lambda (CF (ev, CF (S,TF)), function psi -> Lambda (CF (E, CF (S,TF)), function pt -> if front_refused ev psi pt then Uncomposed else
       Lambda (ev, function ee -> Lambda (S, function s ->
         let body = naiveapply (naiveapply psi ee) s in
         Conj (body, sot_under body (front_ctl ee s body (Ex (V "s_ing", naiveapply (naiveapply pt (surface_subject ee s body)) (V "s_ing"))))))))))
    [("\\emp","",["(ing-front)"])]) [PS; S]

(* D383: ing_front at VP, which only `that' takes, since that_cp selects VP and ing_front sits at ST *)
let ing_front_vp = List.map (fun (e : Lxcn.t) -> let (w, fs) = e.Lxcn.syntactic_cat in
  { e with Lxcn.syntactic_cat = (w, List.map (fun f -> match f with
      | (ST,Right) -> (VP,Right) | (ST,Cat) -> (VPing,Cat) | f -> f) fs) }) ing_front
let that_cp_ing = List.map (fun (e : Lxcn.t) -> let (w, fs) = e.Lxcn.syntactic_cat in
  { e with Lxcn.syntactic_cat = (w, List.map (fun f -> if f = (VP,RightB) then (VPing,RightB) else f) fs) })
  (that_cp_at PS @ that_cp_at S)

(* D375: `while' + participle: the three free-participle sites, the main event's runtime inside the participle's, when's containment *)
let while_w = makelexcat [(IngN,Right);(IngW,Cat)] (function _ -> Lambda (CF (E, CF (S,TF)), function p -> p)) [("while","",["while"])]
let while_rel s =
  let si = V "s_ing" and i1 = V "i_wh1" and i2 = V "i_wh2" in
  Ex (i1, Ex (i2, Conj (Conj (T ("Tau", [s; i1]), T ("Tau", [si; i2])), T ("SubInt", [i1; i2]))))
let ing_while pt x s = Ex (V "s_ing", Conj (naiveapply (naiveapply pt x) (V "s_ing"), while_rel s))
let ing_front_w =
  List.concat_map (fun ev -> makelexcat [(ST,Right);(IngW,Right);(ST,Cat)]
    (function _ -> Lambda (CF (ev, CF (S,TF)), function psi -> Lambda (CF (E, CF (S,TF)), function pt -> if front_refused ev psi pt then Uncomposed else
       Lambda (ev, function ee -> Lambda (S, function s ->
         let body = naiveapply (naiveapply psi ee) s in
         Conj (body, sot_under body (front_ctl ee s body (ing_while pt (surface_subject ee s body) s))))))))
    [("\\emp","",["(ing-front-while)"])]) [PS; S]
let ing_vadjoin_w = makelexcat [(IngW,Right);(VB,Right);(VB,Cat)]
  (function _ -> Lambda (CF (E, CF (S,TF)), function pt -> Lambda (CF (S,TF), function q ->
     Lambda (S, function s -> Conj (naiveapply q s, ing_while pt (agent_of s) s)))))
  [("\\emp","",["(ing-vadjoin-while)"])]
  @ makelexcat [(VB,Right);(IngW,Right);(VB,Cat)]
  (function _ -> Lambda (CF (S,TF), function q -> Lambda (CF (E, CF (S,TF)), function pt ->
     Lambda (S, function s -> Conj (naiveapply q s, ing_while pt (agent_of s) s)))))
  [("\\emp","",["(ing-vadjoin-pre-while)"])]

(* D297: a bare singular noun in a listed P+N idiom (`for sale', `on guard'); only its own preposition selects the noun's category *)
let idm_rows = [
  (IdmFor, ("for","For"), ["sale"]); (IdmBy, ("by","By"), ["chance"; "sea"]); (IdmAt, ("at","At"), ["night"; "home"]);
  (IdmOn, ("on","On"), ["purpose"; "foot"; "guard"]);
  (IdmIn, ("in","In"), ["size"; "peril"; "sacrifice"; "company"; "turn"; "pain"]);
  (IdmTo, ("to","To"), ["bed"; "dinner"; "flight"; "town"; "heaven"]); (IdmInto, ("into","Into"), ["partnership"]);
  (IdmWith, ("with","With"), ["difficulty"; "pain"])]
(* relational nouns of the idiom take their PP as a complement, `in search of food', `on account of the ornaments' *)
let idm_rel_rows = [(IdmIn, ["search"; "quest"; "token"; "answer"; "return"; "want"]); (IdmOn, ["account"])]
let idm_noun = List.concat_map (fun (cat, _, ns) -> makelexcat [(cat,Cat)]
    (function z -> Lambda (E, function x -> T (z,[x]))) (List.map (fun n -> (n, n, [n])) ns)) idm_rows
  @ List.concat_map (fun (cat, ns) -> makelexcat [(PP,Right);(cat,Cat)]
    (function z -> Lambda (CF (E,TF), function pp -> Lambda (E, function x -> Conj (T (z,[x]), naiveapply pp x))))
    (List.map (fun n -> (n, n, [n])) ns)) idm_rel_rows
(* the preposition's twin: bare_mass's existential over the noun, as a VP adjunct (P) and as a predicate (PA) *)
let idm_prep = List.concat_map (fun (cat, (w, pred), _) -> List.concat_map (fun pc -> makelexcat [(cat,Right);(pc,Cat)]
    (function z -> Lambda (CF (E,TF), function n -> Lambda (S, function e ->
       let y = gensingular 1 in Ex (V y, Conj (naiveapply n (V y), T (z,[e; V y]))))))
    [(w, pred, [w])]) [P; PA]) idm_rows

(* D359: listed bare nouns under adnominal `of' and under `make', with idm_prep's existential under the head *)
let idm_of_rows = ["escape"; "alliance"; "government"; "payment"; "wind"]
let idm_of = makelexcat [(IdmOf,Cat)] (function z -> Lambda (E, function x -> T (z,[x])))
    (List.map (fun n -> (n, n, [n])) idm_of_rows)
  (* an adnominal P of type E->TF, as prep_n's genitive `of', so pp_adjoin_n conjoins it with the noun *)
  @ makelexcat [(IdmOf,Right);(P,Cat)]
    (function _ -> Lambda (CF (E,TF), function n -> Lambda (E, function x ->
       let y = gensingular 1 in Ex (V y, Conj (naiveapply n (V y), T ("poss",[x; V y]))))))
    [("of","",["of"])]
let idm_make = makelexcat [(IdmMake,Cat)] (function z -> Lambda (E, function x -> T (z,[x]))) [("answer","answer",["answer"])]
  @ makelexcat [(IdmMake,Right);(VB,Cat)]
    (function _ -> Lambda (CF (E,TF), function n -> Lambda (S, function s ->
       let y = gensingular 1 in Conj (T ("make",[s]), Ex (V y, Conj (naiveapply n (V y), T ("patient",[s; V y])))))))
    [("make","",["make";"makes";"made";"making"])]

(* D342: verb-noun idioms, one entry per idiom: the noun projects a category only its verb selects *)
let take_forms = ["take";"takes";"took";"taken";"taking"]
let catch_forms = ["catch";"catches";"caught";"catching"]
let idm_take = makelexcat [(IdmTake,Cat)] (function _ -> Vcs ()) [("wing","",["wing"]); ("flight","",["flight"])]
  @ makelexcat [(IdmTake,Right);(VB,Cat)] (function _ -> Lambda (S, function s -> Conj (T ("fly",[s]), T ("away",[s]))))
    [("take","",take_forms)]
let idm_catch = List.concat_map (fun ty ->
    makelexcat [(OfInq,Right);(IdmCatch,Cat)] (function _ -> Lambda (ty, function y -> y)) [("hold","",["hold"])]
    @ makelexcat [(IdmCatch,Right);(VB,Cat)]
      (function _ -> Lambda (ty, function y -> Lambda (S, function s -> Conj (T ("seize",[s]), T ("patient",[s;y])))))
      [("catch","",catch_forms)]) [E; PE]
  (* a quantified object composes where it merges and scopes under the event, as by_agent_q's does *)
  @ makelexcat [(DP,Right);(KObj,Pos);(OfInq,Cat)] (function _ -> Lambda (CF (CF (E,TF),TF), function q -> q)) [("of","",["of"])]
  @ makelexcat [(OfInq,Right);(IdmCatch,Cat)] (function _ -> Lambda (CF (CF (E,TF),TF), function q -> q)) [("hold","",["hold"])]
  @ makelexcat [(IdmCatch,Right);(VB,Cat)]
    (function _ -> Lambda (CF (CF (E,TF),TF), function q -> Lambda (S, function s ->
       naiveapply q (Lambda (E, function y -> Conj (T ("seize",[s]), T ("patient",[s;y])))))))
    [("catch","",catch_forms)]
(* D343: `become of DP' = `happen to DP', happen's event with its to-PP's relation fixed on the verb *)
let become_of = List.concat_map (fun ty -> makelexcat [(OfInq,Right);(VB,Cat)]
    (function _ -> Lambda (ty, function y -> Lambda (S, function s -> Conj (T ("happen",[s]), T ("To",[s;y])))))
    [("become","",["become";"becomes";"became";"becoming"])]) [E; PE]

(* D369: `keep guard' = guard objectless, take wing's device *)
let idm_keep = makelexcat [(IdmKeep,Cat)] (function _ -> Vcs ()) [("guard","",["guard"])]
  @ makelexcat [(IdmKeep,Right);(VB,Cat)] (function _ -> Lambda (S, function s -> T ("guard",[s])))
    [("keep","",["keep";"keeps";"kept";"keeping"])]
(* D369: `wage war', D359's incorporation: the truth conditions of `wage a war' with an existential for the article *)
let idm_wage = makelexcat [(IdmWage,Cat)] (function z -> Lambda (E, function x -> T (z,[x]))) [("war","war",["war"])]
  @ makelexcat [(IdmWage,Right);(VB,Cat)]
    (function z -> Lambda (CF (E,TF), function n -> Lambda (S, function s ->
       let y = gensingular 1 in Conj (T (z,[s]), Ex (V y, Conj (naiveapply n (V y), T ("patient",[s; V y])))))))
    [("wage","wage",["wage";"wages";"waged";"waging"])]
(* D369: `let go of DP' = release DP, catch hold's device over of_inq's `of'; the quantified `of' is idm_catch's *)
let let_forms = ["let";"lets";"letting"]
let idm_let = List.concat_map (fun ty ->
    makelexcat [(OfInq,Right);(IdmLet,Cat)] (function _ -> Lambda (ty, function y -> y)) [("go","",["go"])]
    @ makelexcat [(IdmLet,Right);(VB,Cat)]
      (function _ -> Lambda (ty, function y -> Lambda (S, function s -> Conj (T ("release",[s]), T ("patient",[s;y])))))
      [("let","",let_forms)]) [E; PE]
  @ makelexcat [(OfInq,Right);(IdmLet,Cat)] (function _ -> Lambda (CF (CF (E,TF),TF), function q -> q)) [("go","",["go"])]
  @ makelexcat [(IdmLet,Right);(VB,Cat)]
    (function _ -> Lambda (CF (CF (E,TF),TF), function q -> Lambda (S, function s ->
       naiveapply q (Lambda (E, function y -> Conj (T ("release",[s]), T ("patient",[s;y])))))))
    [("let","",let_forms)]
(* D370: `because of DP', an uninterpreted placeholder relation as the other prepositions have; `of' is a category only `because' selects *)
let of_bc = List.concat_map (fun ty -> makelexcat [(DP,Right);(KObj,Pos);(OfBc,Cat)]
  (function _ -> Lambda (ty, function y -> y)) [("of","",["of"])]) [E; PE]
let because_of = List.concat_map (fun ty -> List.concat_map (fun pc -> makelexcat [(OfBc,Right);(pc,Cat)]
    (function z -> Lambda (ty, function y -> Lambda (S, function e -> T (z,[e;y])))) [("because","Because",["because"])]) [P; PA]) [E; PE]

(* D323: `by' as adv_particle's event predicate (`passed by'), at part_adjoin's site and on an -ing participle only, so `angered by the wound' and `passed by the tree' get no particle reading *)
(* D374: `in' (`came in') shares by's intransitive-only sites, so `ate in the house' gets no particle-object reading *)
let by_particle = makelexcat [(PartPby,Cat)] (function z -> Lambda (S, function e -> T (z,[e]))) [("by","by",["by"]); ("in","in",["in"])]
let part_adjoin_by = makelexcat [(PartPby,Right);(VB,Right);(VB,Cat)]
  (function _ -> Lambda (CF (S,TF), function adv -> Lambda (CF (S,TF), function q ->
     Lambda (S, function e -> Conj (naiveapply q e, naiveapply adv e)))))
  [("\\emp","",["(part-adjoin-by)"])]
let ing_mod_by = makelexcat [(PartPby,Right);(IngN,Right);(IngN,Cat)]
  (function _ -> Lambda (CF (S,TF), function m -> Lambda (CF (E, CF (S,TF)), function p ->
     let g0 = naiveapply (naiveapply p (V "x_gchk")) (V "s_gchk") in
     if not (mentions "Agent(" (try readableLF g0 with _ -> "")) then Uncomposed else
     Lambda (E, function x -> Lambda (S, function s -> Conj (naiveapply (naiveapply p x) s, naiveapply m s))))))
  [("\\emp","",["(ing-mod-by)"])]

(* D297: P + gerund as a VP adjunct (`by touching them', `in singing'), ing_vadjoin's control by the event's agent; `without' negates, as without_npi does *)
let ger_prep = makelexcat [(IngN,Right);(P,Cat)]
  (function z -> Lambda (CF (E, CF (S,TF)), function pt -> Lambda (S, function e ->
     let g = naiveapply (naiveapply pt (agent_of e)) (V "s_ger") in
     (* -ing participles only: psv_n's past participle has no Agent, and `after persuaded' is not a gerund *)
     let g0 = naiveapply (naiveapply pt (V "x_gchk")) (V "s_ger") in
     if not (mentions "Agent(" (try readableLF g0 with _ -> "")) then Uncomposed else
     let body = Ex (V "s_ger", Conj (g, T ((if z = "Without" then "With" else z), [e; V "s_ger"]))) in
     if z = "Without" then Neg body else body)))
  [("by","By",["by"]); ("in","In",["in"]); ("on","On",["on"]); ("upon","Upon",["upon"]);
   ("after","After",["after"]); ("before","Before",["before"]); ("without","Without",["without"])]

(* D301: `of' over an -ing gerund, a category only the listed heads below select; psv_n's past participles carry no Agent (nor, D454, a Holder) and are refused *)
let of_ger = makelexcat [(IngN,Right);(OfG,Cat)] (function _ -> Lambda (CF (E, CF (S,TF)), function pt ->
    let g0 = naiveapply (naiveapply pt (V "x_gchk")) (V "s_ofg") in
    let g0 = (try readableLF g0 with _ -> "") in
    if mentions "Agent(" g0 || mentions "Holder(" g0 then pt else Uncomposed)) [("of","",["of"])]
(* the gerund's event in some world, so `the hope of stealing' asserts no stealing; Of is uninterpreted *)
let ger_of pt ctl r = let w = V "w_ofg" and s = V "s_ofg" in
  Ex (w, Ex (s, Conj (Conj (naiveapply (naiveapply pt ctl) s, T ("Wld", [s; w])), T ("Of", [r; s]))))
(* D301: listed nouns over of + gerund (`means of injuring you', `in danger of sinking'); no controller is reachable inside the noun, so the agent is PRO_arb *)
let of_ger_n = List.concat_map (fun (cat, rows) -> makelexcat [(OfG,Right);(cat,Cat)]
    (function z -> Lambda (CF (E, CF (S,TF)), function pt -> Lambda (E, function x ->
       let y = V "x_arb" in Conj (T (z, [x]), Ex (y, ger_of pt y x)))))
    (List.map (fun n -> (n, n, [n])) rows))
  [(N, ["means"; "habit"; "act"; "chance"; "opportunity"; "intention"; "point"; "sake"; "cost"; "pretense"]);
   (Npl, ["means"]); (Nmass, ["danger"; "fear"])]
(* D301: listed predicative adjectives over of + gerund (`fond of cleaning'), the gerund's agent the state's holder *)
let holder_of s = let x = gensingular 1 in Iota (x, T ("Holder", [s; V x]))
let of_ger_a = makelexcat [(OfG,Right);(APred,Cat)]
  (function z -> Lambda (CF (E, CF (S,TF)), function pt -> Lambda (S, function s ->
     Conj (T (z, [s]), ger_of pt (holder_of s) s))))
  [("fond","Fond",["fond"]); ("afraid","Afraid",["afraid"]); ("guilty","Guilty",["guilty"]); ("sure","Sure",["sure"])]

(* D371: D266's depictive on an -ing participle's own event (`turning pale', `keeping them warm'); the object's needs the participle's own patient *)
let ing_dep_at needs_patient = makelexcat [(APred,Right);(IngN,Right);(IngN,Cat)]
  (function _ -> Lambda (CF (S,TF), function a -> Lambda (CF (E, CF (S,TF)), function pt ->
     let g0 = (try naiveapply (naiveapply pt (V "x_idchk")) (V "s_idchk") with _ -> Uncomposed) in
     if ing_negated pt || (needs_patient && not (own_patient (V "s_idchk") g0)) then Uncomposed else
     if refused_dep "s_idep" (try readableLF (naiveapply a (V "s_idep")) with _ -> "(s_idep,") then Uncomposed else
     Lambda (E, function x -> Lambda (S, function s ->
       let st = V "s_idep" and i = V "i_idep" and i1 = V "i_idep1" and i2 = V "i_idep2" in
       let holder = if needs_patient then patient_of s else x in
       Conj (naiveapply (naiveapply pt x) s, Ex (st, Conj (Conj (naiveapply a st, T ("Holder", [st; holder])),
         Ex (i, Ex (i1, Ex (i2, Conj (Conj (T ("Tau", [s; i1]), T ("Tau", [st; i2])),
           Conj (T ("SubInt", [i; i1]), T ("SubInt", [i; i2]))))))))))))))
  [("\\emp","",["(ing-dep)"])]
let ing_dep = ing_dep_at false @ ing_dep_at true

(* D371: `having been V-en', being_psv's closed passive participle under `been', which only having_prf selects *)
let been_prf = makelexcat [(IngN,Right);(PrfN,Cat)]
  (function _ -> Lambda (CF (E, CF (S,TF)), function pt ->
     let g0 = (try readableLF (naiveapply (naiveapply pt (V "x_bchk")) (V "s_bchk")) with _ -> "Agent(") in
     if mentions "Agent(" g0 || mentions "Holder(" g0 || not (mentions "patient(" g0) then Uncomposed else
     Lambda (E, function x -> Lambda (S, function s -> let y = V (gensingular 1) in
       Conj (naiveapply (naiveapply pt x) s, Ex (y, T ("Agent", [s; y])))))))
  [("been","",["been"])]

(* D371: `beginning to V', D277's begin_to with the participle's own agent as the controller *)
let begin_ing = makelexcat [(ToC,Right);(IngN,Cat)]
  (function z -> Lambda (CF (E, CF (S, CF (S, TF))), function p -> Lambda (E, function x -> Lambda (S, function s ->
     let ee2 = V (genevent 1) and e2 = V (genevent 1) in
     Conj (Conj (T (z, [s]), T ("Agent", [s; x])),
       Ex (ee2, Ex (e2, Conj (naiveapply (naiveapply (naiveapply p x) ee2) e2, T ("Onset", [s; e2])))))))))
  [("beginning", "begin", ["beginning"])]
(* D371: `wishing to V', want's conditions de se on a state the participle's controller holds, as being_pred's Holder *)
let want_ing = makelexcat [(ToC,Right);(IngN,Cat)]
  (function z -> Lambda (CF (E, CF (S, CF (S, TF))), function p -> Lambda (E, function x -> Lambda (S, function s ->
     Conj (Conj (T (z, [s]), want_conditions s (want_de_se p s)), T ("Holder", [s; x]))))))
  [("wishing","wish",["wishing"]); ("wanting","want",["wanting"]); ("desiring","want",["desiring"]); ("hoping","hope",["hoping"])]
(* D371: `causing DP to V', D234's oc_cause as an -ing participle, its agent the controller *)
let cause_ing =
  let close v = Lambda (E, function x -> Lambda (S, function s -> Conj (naiveapply v s, T ("Agent", [s; x])))) in
  List.map (fun (e : Lxcn.t) ->
    let (w, feats) = e.Lxcn.syntactic_cat in
    { e with Lxcn.morphology = infl ["causing"];
      Lxcn.syntactic_cat = (w, List.map (fun f -> if f = (VB,Cat) then (IngN,Cat) else f) feats);
      Lxcn.expression = (match e.Lxcn.expression with
        | Lambda (t1, g1) -> Lambda (t1, function y -> match g1 y with
            | Lambda (t2, g2) -> Lambda (t2, function p -> close (g2 p)) | _ -> Uncomposed)
        | x -> x) })
    oc_cause

(* D486: a fronted `(not) long' measures the time (`not long afterwards'), so it is no state of the subject *)
let rec of_long = function T ("Long", _) | T ("Meas", Name "Long" :: _) -> true | Conj (a, b) -> of_long a || of_long b
  | Ex (_, a) | Neg a -> of_long a | _ -> false
(* D371: a fronted AP with a PP as a free adjunct (`sick with thirst the goat came'), D314's ApNh at ing_front's site *)
let ap_front =
  List.concat_map (fun (ev, ac) -> makelexcat [(ST,Right);(ac,Right);(ST,Cat)]
    (function _ -> Lambda (CF (ev, CF (S,TF)), function psi -> Lambda (CF (E, CF (S,TF)), function pt ->
       if of_long (try naiveapply (naiveapply pt (V "x_ngchk")) (V "s_ngchk") with _ -> Uncomposed) then Uncomposed else
       Lambda (ev, function ee -> Lambda (S, function s ->
         let body = naiveapply (naiveapply psi ee) s in
         Conj (body, front_ctl ee s body (Ex (V "s_apf", naiveapply (naiveapply pt (surface_subject ee s body)) (V "s_apf")))))))))
    [("\\emp","",["(ap-front)"])]) [(PS, ApNh); (S, ApNh)]

(* D385: `not' over a participle, its event closed inside the negation; the site's own event is vacuous, as D378's outer agent event *)
let not_ing = makelexcat [(IngN,Right);(IngN,Cat)]
  (function _ -> Lambda (CF (E, CF (S,TF)), function pt -> if ing_negated pt then Uncomposed else
     Lambda (E, function x -> Lambda (S, function _ ->
       let s2 = V (genevent 1) in Neg (Ex (s2, naiveapply (naiveapply pt x) s2))))))
  [("not","",["not"])]
(* D495: `see y V-ing', D276's `see y V' with the participle for the bare infinitive: the perceived event is y's and actual *)
let ing_oc = makelexcat [(IngN,Right);(IngCO,Cat);(OCT,Minus)]
  (function _ -> Lambda (CF (E, CF (S,TF)), function pt -> if ing_negated pt then Uncomposed else pt)) [("\\emp","",["(ing-oc)"])]
(* D165, White & Rawlins 2018 (29): the result's runtime begins where the setting's ends, in each world the setting lies in; vacuous for an untensed setting *)
let result_located s r =
  let i = V "i_res" and j = V "i_res2" and w = V "w_res" in
  Conj (Un (i, Impl (T ("Tau", [s; i]), Ex (j, Conj (T ("Tau", [r; j]), T ("Meets", [i; j]))))),
        Un (w, Impl (T ("Wld", [s; w]), T ("Wld", [r; w]))))
(* D508: a past participle's event e has y as its patient and no bound agent, which only `being' adds *)
let past_passive y e lf = any_node (fun l -> l = T ("patient", [e; y])) lf
  && not (any_node (function Ex (a, T ("Agent", [e'; a'])) -> e' = e && a' = a | T ("Agent", [e'; y']) -> e' = e && y' = y | _ -> false) lf)
let see_ing =
  let words = [("see","see",["see";"sees";"saw";"seen";"seeing"]); ("hear","hear",["hear";"hears";"heard";"hearing"]);
    ("watch","watch",["watch";"watches";"watched";"watching"]); ("feel","feel",["feel";"feels";"felt";"feeling"]);
    ("observe","observe",["observe";"observes";"observed";"observing"]);
    ("find","find",["find";"finds";"found";"finding"])] in
  let body pl z y pt s =
    if pt_refuses pt y then Uncomposed else
    let c = if pl then V "x_pcv" else y and e2 = V (genevent 1) in
    let part = naiveapply (naiveapply pt c) e2 in
    (* D508: `found y V-ed', the depictive's shape: y is found while in the state a V-ing of y left *)
    if z = "find" && past_passive c e2 part then
      let r = V (genevent 1) in
      let left = Ex (e2, Conj (Conj (part, in_world e2), Conj (T ("Res", [e2; r]), result_located e2 r))) in
      let held = Ex (r, Conj (Conj (left, T ("Holder", [r; c])), overlap s r)) in
      Conj (Conj (T (z,[s]), T ("patient",[s;y])), if pl then spread (fun l -> l = c) (fun () -> y) held else held)
    else
    let perceived = Ex (e2, Conj (part, Conj (T ("Percept",[s;e2]), in_world e2))) in
    Conj (T (z,[s]), if pl then spread (fun l -> l = c) (fun () -> y) perceived else perceived) in
  List.concat_map (fun pl -> let ty = if pl then PE else E in
    (* the participle merges first, so a quantified object composes as a simple verb's does *)
    makelexcat [(IngCO,Right);(DP,Right);(KObj,Pos);(OCT,Pos);(VB,Cat)]
      (function z -> Lambda (CF (E, CF (S,TF)), function pt -> Lambda (ty, function y -> Lambda (S, function s -> body pl z y pt s)))) words
    (* the verb's own participle, `the ass seeing him drawing a cart' *)
    @ makelexcat [(IngCO,Right);(DP,Right);(KObj,Pos);(OCT,Pos);(IngN,Cat)]
      (function z -> Lambda (CF (E, CF (S,TF)), function pt -> Lambda (ty, function y -> Lambda (E, function x -> Lambda (S, function s ->
         Conj (body pl z y pt s, T ("Agent",[s;x])))))))
      (List.map (fun (w, z, forms) -> (w, z, List.filter is_ing_form forms)) words)) [false; true]

(* D385: `able to V' with its controller open, able_body's possibility at the participle's state over to_ctrl's infinitive *)
let able_poss p x s =
  let w = V "w" and ee2 = V (genevent 1) and e2 = V (genevent 1) in
  Ex (w, Conj (T ("Acc", [s; w]), Ex (ee2, Ex (e2, Conj (naiveapply (naiveapply (naiveapply p x) ee2) e2, T ("Wld", [e2; w]))))))
let able_c = makelexcat [(ToC,Right);(AblC,Cat)]
  (function _ -> Lambda (CF (E, CF (S, CF (S, TF))), function p -> Lambda (E, function x -> Lambda (S, function s -> able_poss p x s))))
  [("able","",["able"])]
(* D385: `being able to V', being_pred's Holder on the ability state *)
let being_able = makelexcat [(AblC,Right);(IngN,Cat)]
  (function _ -> Lambda (CF (E, CF (S,TF)), function q -> Lambda (E, function x -> Lambda (S, function s ->
     Conj (naiveapply (naiveapply q x) s, T ("Holder", [s; x]))))))
  [("being","",["being"])]

(* D387: `unable to V', able_poss negated with the agent's event closed inside, so a non-agent event cannot verify it *)
let unable_to_at cat = makelexcat [(ToC,Right);(cat,Cat)]
  (function _ -> Lambda (CF (E, CF (S, CF (S, TF))), function p -> Lambda (S, function s -> Neg (able_poss p (holder_of s) s))))
  [("unable","",["unable"])]
(* D387: `afraid to V', of_ger_a's `afraid of V-ing' over the infinitive: the feared event in some world, Of the state *)
let afraid_to_at cat = makelexcat [(ToC,Right);(cat,Cat)]
  (function z -> Lambda (CF (E, CF (S, CF (S, TF))), function p -> Lambda (S, function s ->
     let w = V "w_ofg" and ee2 = V (genevent 1) and e2 = V "s_ofg" in
     Conj (T (z, [s]), Ex (w, Ex (ee2, Ex (e2, Conj (Conj (naiveapply (naiveapply (naiveapply p (holder_of s)) ee2) e2,
       T ("Wld", [e2; w])), T ("Of", [s; e2])))))))))
  [("afraid","Afraid",["afraid"])]
(* D387: the same adjectives as ApNh, so the postnominal (D314) and fronted (D371) AP sites take them without a PP *)
let ap_to_h = makelexcat [(ApTo,Right);(ApNh,Cat)]
  (function _ -> Lambda (CF (S,TF), function p -> Lambda (E, function x -> Lambda (S, function s -> Conj (naiveapply p s, T ("Holder", [s; x]))))))
  [("\\emp","",["(ap-to)"])]
(* D400: concessive `though AP' at the postnominal and fronted AP sites; the contrast is not modelled, as in though_clause *)
let though_ap = makelexcat [(ApNh,Right);(ApNh,Cat)]
  (function _ -> Lambda (CF (E, CF (S,TF)), function p -> p)) [("though","",["though";"although"])]
(* D395: `unwilling to V' is not willing to V, the negation over willing_to's whole state, as unable_to_at negates able_poss *)
let unwilling_to_at cat = makelexcat [(ToC,Right);(cat,Cat)]
  (function _ -> Lambda (CF (E, CF (S, CF (S, TF))), function p -> Lambda (S, function s ->
     Neg (Conj (T ("Willing", [s]), want_conditions s (want_de_se p s))))))
  [("unwilling","",["unwilling"])]
let adj_to = unable_to_at APred @ afraid_to_at APred @ unable_to_at ApTo @ afraid_to_at ApTo @ ap_to_h
  @ unwilling_to_at APred @ unwilling_to_at ApTo
  (* D400: willing at the postnominal and fronted AP sites, as D395 puts unwilling there *)
  @ swap_feat (APred,Cat) (ApTo,Cat) willing_to

(* D388: an absolute (`this agreement being made'), the DP the participle's controller, its event closed as D264's free participles close theirs *)
(* only a holder (`being AP') or a passive patient with its agent closed (`being V-en'): an active participle would read `the hare lying down by' + clause *)
let abs_dp = List.concat_map (fun k -> makelexcat [(IngN,Right);(DP,Right);(k,Pos);(AbsP,Cat)]
  (function _ -> Lambda (CF (E, CF (S,TF)), function pt ->
     let g0 = (try readableLF (naiveapply (naiveapply pt (V "x_abchk")) (V "s_abchk")) with _ -> "") in
     let passive = mentions "patient(s_abchk,x_abchk)" g0 && mentions "Agent(s_abchk," g0 && not (mentions "Agent(s_abchk,x_abchk)" g0) in
     if not (mentions "Holder(s_abchk,x_abchk)" g0 || passive) then Uncomposed else
     Lambda (E, function x ->
     Ex (V "s_abs", naiveapply (naiveapply pt x) (V "s_abs")))))
  [("\\emp","",["(abs)"])]) [K; KNom]
(* D388: the absolute before the clause, at ing_front's site; no temporal relation to the main event, as the free participles have none *)
let abs_front = List.concat_map (fun ev -> makelexcat [(ST,Right);(AbsP,Right);(ST,Cat)]
  (function _ -> Lambda (CF (ev, CF (S,TF)), function psi -> Lambda (TF, function q ->
     Lambda (ev, function ee -> Lambda (S, function s -> Conj (naiveapply (naiveapply psi ee) s, q))))))
  [("\\emp","",["(abs-front)"])]) [PS; S]

(* D372: a possessive pronoun over an -ing gerund (`his reaching the river'): the gerund's event, its agent the possessor *)
let poss_ger = makelexcat [(IngN,Right);(PossGer,Cat)]
  (function z -> Lambda (CF (E, CF (S,TF)), function pt ->
     let g0 = (try readableLF (naiveapply (naiveapply pt (V "x_pgchk")) (V "s_pgchk")) with _ -> "") in
     if not (mentions "Agent(" g0) then Uncomposed else
     let poss = if String.length z > 1 && String.sub z 0 2 = "xx" then PV z else V z in
     if pt_refuses pt poss then Uncomposed else
     Lambda (S, function s -> naiveapply (naiveapply pt poss) s)))
  [("his","xhe",["his"]);("her","xher",["her"]);("its","xit",["its"]);("my","xspeaker",["my"]);
   ("your","xaddressee",["your"]);("their","xxthey",["their"]);("our","xxspeakers",["our"])]
(* D372: D297's P + gerund over the possessive gerund *)
let ger_prep_poss = makelexcat [(PossGer,Right);(P,Cat)]
  (function z -> Lambda (CF (S,TF), function g -> Lambda (S, function e ->
     let body = Ex (V "s_ger", Conj (naiveapply g (V "s_ger"), T ((if z = "Without" then "With" else z), [e; V "s_ger"]))) in
     if z = "Without" then Neg body else body)))
  [("by","By",["by"]); ("in","In",["in"]); ("on","On",["on"]); ("upon","Upon",["upon"]);
   ("after","After",["after"]); ("before","Before",["before"]); ("without","Without",["without"])]
(* D372: `of' over the possessive gerund, under D301's listed nouns; the gerund's event in some world, as ger_of has it *)
let of_gerp = makelexcat [(PossGer,Right);(OfGp,Cat)] (function _ -> Lambda (CF (S,TF), function g -> g)) [("of","",["of"])]
let of_gerp_rows = [(N, ["means"; "habit"; "act"; "chance"; "opportunity"; "intention"; "point"; "sake"; "cost"; "noise"]);
   (Npl, ["means"]); (Nmass, ["danger"; "fear"])]
let of_gerp_n = List.concat_map (fun (cat, rows) -> makelexcat [(OfGp,Right);(cat,Cat)]
    (function z -> Lambda (CF (S,TF), function g -> Lambda (E, function x ->
       let w = V "w_ofg" and s = V "s_ofg" in
       Conj (T (z, [x]), Ex (w, Ex (s, Conj (Conj (naiveapply g s, T ("Wld", [s; w])), T ("Of", [x; s]))))))))
    (List.map (fun n -> (n, n, [n])) rows)) of_gerp_rows

(* D372: `at' over a gerund under listed emotion nouns (`grief at being confined'), D301's shape with At for Of *)
let at_ger = makelexcat [(IngN,Right);(AtG,Cat)] (function _ -> Lambda (CF (E, CF (S,TF)), function pt ->
    let g0 = naiveapply (naiveapply pt (V "x_gchk")) (V "s_atg") in
    if mentions "Agent(" (try readableLF g0 with _ -> "") then pt else Uncomposed)) [("at","",["at"])]
let at_ger_n = makelexcat [(AtG,Right);(Nmass,Cat)]
  (function z -> Lambda (CF (E, CF (S,TF)), function pt -> Lambda (E, function x ->
     let y = V "x_arb" and w = V "w_atg" and s = V "s_atg" in
     Conj (T (z, [x]), Ex (y, Ex (w, Ex (s, Conj (Conj (naiveapply (naiveapply pt y) s, T ("Wld", [s; w])), T ("At", [x; s])))))))))
  (List.map (fun n -> (n, n, [n])) ["grief"; "sorrow"; "joy"; "delight"; "surprise"])

(* D511: an infinitive whose verb, a predicate of s_obchk, leaves out an object that is understood (`to drink') *)
let understood_object p = let b = (try naiveapply (naiveapply (naiveapply p (V "x_obchk")) (V "se_obchk")) (V "s_obchk") with _ -> Uncomposed) in
  any_node (function T (("drink" | "eat" | "enjoy"), [V "s_obchk"]) -> true | _ -> false) b
  && not (any_node (function T ("patient", [V "s_obchk"; _]) -> true | _ -> false) b)
(* D511: a verb phrase whose verb would supply the infinitive's missing object *)
let gap_verb_phrase q = let b = (try naiveapply q (V "s_gvchk") with _ -> Uncomposed) in
  let has l = any_node (function T (n, V "s_gvchk" :: _) -> List.mem n l | _ -> false) b in
  has ["patient"] && (has ["have"; "find"]
    (* a giver never drinks what is given; `brought the boy to drink' keeps its subject purpose unless it has a goal *)
    || has ["give"] || (has ["bring"; "send"] && any_node (function T ("To", _) -> true | _ -> false) b))
(* a purpose infinitive, `came to break into a house': the controlled property holds in the event's goal worlds (Pur) *)
let purp_adjoin_at sel =
  (* D232: Defer holds the infinitive's abstracted presupposition past the VB, so the subject, the controller, saturates it *)
  List.concat_map (fun ev -> makelexcat ~herit:Defer [(sel,Right);(VB,Right);(VB,Cat)]
    (function _ -> Lambda (CF (E, CF (ev, CF (S,TF))), function inf -> let understood = sel = ToC && understood_object inf in
     Lambda (CF (S,TF), function q -> if understood && gap_verb_phrase q then Uncomposed else
       Lambda (S, function s ->
         let w = V "w" and e1 = (if ev = PS then PV "ss_pur" else V "s_pur1") and e2 = V "s_pur2" in
         Conj (naiveapply q s, Un (w, Impl (T ("Pur", [s; w]),
           Ex (e1, Ex (e2, Conj (naiveapply (naiveapply (naiveapply inf (agent_of s)) e1) e2, T ("Wld", [e2; w])))))))))))
    [("\\emp","",["(purpose)"])]) [S]
let purp_adjoin = purp_adjoin_at ToC

(* D122: `in order to V', two vacuous heads over the to-infinitive, projecting ToCIO so only the purpose twin takes it *)
let in_order_to =
  makelexcat [(ToC,Right);(OrdC,Cat)] (function _ -> Lambda (CF (E, CF (S, CF (S,TF))), function p -> p)) [("order","",["order"])]
  @ makelexcat [(OrdC,Right);(ToCIO,Cat)] (function _ -> Lambda (CF (E, CF (S, CF (S,TF))), function p -> p)) [("in","",["in"])]
  @ purp_adjoin_at ToCIO

(* D84: the passive. The participle selects its object without checking case, so the object rises to the subject position *)
let pass_part =
  List.filter_map (fun (e : Lxcn.t) ->
    let (w, feats) = e.Lxcn.syntactic_cat in
    let parts = List.filter (fun w -> is_participle_form w || List.mem w Open_class.syncretic_pasts || List.mem w base_participles)
                  (Inflection.elements e.Lxcn.morphology) in
    if parts = [] then Stdlib.Option.none
    else Stdlib.Option.some { e with Lxcn.morphology = infl parts;
      Lxcn.syntactic_cat = (w, List.map (fun f -> if f = (VB,Cat) then (VBpass,Cat) else f)
                                 (List.filter (fun f -> f <> (KObj,Pos)) feats) @ [(PSV,SMinus)]) })
    (transvp @ transvp_pl)

(* D389: `was deprived of y'; the of-phrase is taken first, so a quantified patient leaves the outermost slot open, as pass_part's does *)
let deprive_pass = List.concat_map (fun (tx, ty) -> makelexcat [(OfDep,Right);(OCT,Pos);(DP,Right);(VBpass,Cat);(PSV,SMinus)]
  (function z -> Lambda (ty, function y -> Lambda (tx, function x ->
     Lambda (S, function s -> Conj (Conj (T (z,[s]), T ("patient",[s;x])), T ("Of",[s;y]))))))
  [("deprive","deprive",["deprived"])]) [(E,E); (E,PE); (PE,E); (PE,PE)]

(* D291: the stranded preposition takes its DP without case, so it rises as a passive patient does; prep_v's relation plus a patient (reanalysis) *)
let pstr_rows = [("Through","Through",["through"]);("Upon","Upon",["upon"]);("On","On",["on"]);("At","At",["at"]);("For","For",["for"])]
let pstr = List.concat_map (fun ty -> makelexcat [(DP,Right);(PStr,Cat)]
  (function z -> Lambda (ty, function y -> Lambda (S, function e -> Conj (T (z,[e;y]), T ("patient",[e;y])))))
  pstr_rows) [E; PE]

(* D291: the prepositional passive participle, `seen through', `set upon': the verb's event carries the stranded P's relation and patient *)
let pass_prep_rows = [("see","seen",["Through"]);("set","set",["Upon";"On"]);("pounce","pounced",["Upon";"On"])]
(* the stranded P's relation is the conjunct pstr puts first; a verb takes only the prepositions it is listed with *)
let pstr_is r f = match f with Conj (T (r', _), _) -> List.mem r' r | _ -> false
let pass_prep = List.concat_map (fun (v, form, r) ->
  makelexcat [(PStr,Right);(VBpass,Cat);(PSV,SMinus)]
    (function z -> Lambda (CF (S,TF), function pp -> Lambda (S, function s ->
       let b = naiveapply pp s in if pstr_is r b then Conj (T (z,[s]), b) else Uncomposed)))
    [(v, v, [form])]
  (* a quantified patient leaves the stranded P's slot open, as the transitive participle's is in caus_pass_open *)
  @ List.concat_map (fun pt -> makelexcat [(PStr,Right);(VBpass,Cat);(PSV,SMinus)]
    (function z -> Lambda (CF (pt, CF (S,TF)), function pp -> Lambda (pt, function y -> Lambda (S, function s ->
       let b = naiveapply (naiveapply pp y) s in if pstr_is r b then Conj (T (z,[s]), b) else Uncomposed))))
    [(v, v, [form])]) [E; PE]) pass_prep_rows

(* the passive keeps its own path, VBpass to CausPpass, so neither Voice builds items from the other's verbs *)
let caus_pass =
  List.map (fun (e : Lxcn.t) -> let (w, fs) = e.Lxcn.syntactic_cat in
    { e with Lxcn.syntactic_cat = (w, List.map (fun f ->
        if f = (VB,CRight) then (VBpass,CRight) else if f = (CausP,Cat) then (CausPpass,Cat) else f) fs) }) caus

(* the passive Voice: the active head without its subject, so the agent stays open *)
let voice_pass = makelexcat
[(CausPpass,CRight);(VBpass,MinusJoin);(VBpass,Join);(PassV,Cat)]
(function z -> Lambda (E, function x -> Lambda (S, function s -> T (z,[s;x]))))
[("\\emp","Agent",["(voice-pass)"])];;

(* close an open first argument existentially, under the arguments that follow it *)
let rec close_first ty p = match ty with
  | CF (a, rest) -> Lambda (a, function v -> close_first rest (Lambda (E, function x -> naiveapply (naiveapply p x) v)))
  | _ -> let x = V (gensingular 1) in Ex (x, naiveapply p x)

(* the last two carry a quantified patient's open slot to the clause top *)
let pass_shapes = [CF (S, CF (S,TF)); CF (E, CF (S, CF (S,TF))); CF (PE, CF (S, CF (S,TF)))]

(* a quantified patient is placed only at the clause top, so these twins carry its open slot through Caus and Voice *)
let caus_pass_open = List.concat_map (fun pt -> makelexcat [(VBpass,CRight);(CausPpass,Cat)]
  (function _ -> Lambda (CF (pt, CF (S,TF)), function p -> Lambda (pt, function y ->
     Lambda (PS, function ee -> Lambda (S, function e' ->
       Conj (naiveapply (naiveapply p y) e', T ("cause", [ee; e'])))))))
  [("\\emp","cause",["(caus-open)"])]) [E; PE]

let voice_pass_open = List.concat_map (fun pt -> makelexcat
  [(CausPpass,CRight);(VBpass,MinusJoin);(VBpass,Join);(PassV,Cat)]
  (function z -> Lambda (CF (pt, CF (PS, CF (S,TF))), function q -> Lambda (E, function x -> Lambda (pt, function y ->
     Lambda (S, function e -> Lambda (S, function e' ->
       Conj (T (z,[e;x]), naiveapply (naiveapply (naiveapply q y) (Sing e)) e')))))))
  [("\\emp","Agent",["(voice-pass-open)"])]) [E; PE]

(* a verbal PP on the passive participle; the open twins keep a quantified patient's slot outermost *)
let pp_adjoin_pass = makelexcat [(PP,Right);(VBpass,Right);(VBpass,Cat)]
  (function _ -> Lambda (CF (S,TF), function pp -> Lambda (CF (S,TF), function q ->
     Lambda (S, function e -> Conj (naiveapply q e, naiveapply pp e)))))
  [("\\emp","",["(adjoin-pass)"])]
  @ List.concat_map (fun pt -> makelexcat [(PP,Right);(VBpass,Right);(VBpass,Cat)]
  (function _ -> Lambda (CF (S,TF), function pp -> Lambda (CF (pt, CF (S,TF)), function q ->
     Lambda (pt, function y -> Lambda (S, function e -> Conj (naiveapply (naiveapply q y) e, naiveapply pp e))))))
  [("\\emp","",["(adjoin-pass-open)"])]) [E; PE]

(* D262: a particle on the passive participle (`was shut up'), as pp_adjoin_pass *)
let part_adjoin_pass = makelexcat [(PartP,Right);(VBpass,Right);(VBpass,Cat)]
  (function _ -> Lambda (CF (S,TF), function pt -> Lambda (CF (S,TF), function q -> if hard_misfit pt q then Uncomposed else
     Lambda (S, function e -> Conj (naiveapply q e, naiveapply pt e)))))
  [("\\emp","",["(part-adjoin-pass)"])]
  @ List.concat_map (fun ty -> makelexcat [(PartP,Right);(VBpass,Right);(VBpass,Cat)]
  (function _ -> Lambda (CF (S,TF), function pt -> Lambda (CF (ty, CF (S,TF)), function q ->
     if hard_misfit pt (naiveapply q (V "x_hard")) then Uncomposed else
     Lambda (ty, function y -> Lambda (S, function e -> Conj (naiveapply (naiveapply q y) e, naiveapply pt e))))))
  [("\\emp","",["(part-adjoin-pass-open)"])]) [E; PE]

(* no by-phrase: the agent is existentially bound *)
let pass_close = List.concat_map (fun t -> makelexcat [(PassV,Right);(LvP,Cat)]
  (function _ -> Lambda (CF (E, t), function p -> close_first t p)) [("\\emp","",["(pass-close)"])]) pass_shapes

(* `by' + DP names the agent; KObj keeps its DP on the right *)
let by_agent = makelexcat [(DP,Right);(KObj,Pos);(ByP,Cat)] (function _ -> Lambda (E, function x -> x)) [("by","",["by"])];;
(* a quantified `by' agent composes where it merges and scopes under the events, as an active object does *)
let rec scope_first ty q p = match ty with
  | CF (a, rest) -> Lambda (a, function v -> scope_first rest q (Lambda (E, function x -> naiveapply (naiveapply p x) v)))
  | _ -> naiveapply q (Lambda (E, function x -> naiveapply p x))
let by_agent_q = List.concat_map (fun t -> makelexcat [(DP,Right);(KObj,Pos);(ByP,Cat)]
  (function _ -> Lambda (CF (CF (E,TF),TF), function q -> Lambda (CF (E, t), function p -> scope_first t q p)))
  [("by","",["by"])]) pass_shapes
let pass_by_q = List.concat_map (fun t -> makelexcat [(ByP,Right);(PassV,Right);(LvP,Cat)]
  (function _ -> Lambda (CF (CF (E, t), t), function b -> Lambda (CF (E, t), function p -> naiveapply b p)))
  [("\\emp","",["(pass-by-q)"])]) pass_shapes
let pass_by = List.concat_map (fun t -> makelexcat [(ByP,Right);(PassV,Right);(LvP,Cat)]
  (function _ -> Lambda (E, function b -> Lambda (CF (E, t), function p -> naiveapply p b)))
  [("\\emp","",["(pass-by)"])]) pass_shapes

(* the passive auxiliary: prog_are's shape; the shape carries the agent's number, not the patient's, so all four forms (the copula agreement gap) *)
let pass_be = List.concat_map (fun t -> makelexcat [(LvP,Right);(PSV,SPos);(PassP,Cat)]
  (function _ -> Lambda (t, function p -> p)) [("are","",["am";"is";"was";"are";"were"])]) tns_shapes

(* the perfect passive's `been': pass_be over the same LvP, owing PRF for perf_have; registered outside the splits, which would mint a second PRF *)
let pass_been = List.concat_map (fun t -> makelexcat [(LvP,Right);(PSV,SPos);(LvP,Cat);(PRF,SMinus)]
  (function _ -> Lambda (t, function p -> p)) [("are","",["been"])]) tns_shapes
(* D303: the progressive passive's `being', pass_been's shape owing PRG for prog_are *)
let pass_being = List.concat_map (fun t -> makelexcat [(LvP,Right);(PSV,SPos);(LvP,Cat);(PRG,SMinus)]
  (function _ -> Lambda (t, function p -> p)) [("are","",["being"])]) tns_shapes
(* the infinitival passive's `be', owing INF for the modals and `to' *)
let pass_be_inf = List.concat_map (fun t -> makelexcat [(LvP,Right);(PSV,SPos);(LvP,Cat);(INF,SMinus)]
  (function _ -> Lambda (t, function p -> p)) [("are","",["be"])]) tns_shapes

let tns_pres_pass = tns_entry [(PassP,Right);(TP,Cat)] ["(tns-pass)"] deictic_pres false
let tns_past_pass = tns_entry [(PassP,Right);(PST,SPos);(TP,Cat)] ["(tns-past-pass)"] deictic_past false
(* D338: the passive `be' raised into T past `not', as tns_aux's ProgP pair *)
let tns_aux_pass = tns_entry [(PassP,CRight);(TAux,Cat)] ["(tns-pass-aux)"] deictic_pres false
  @ tns_entry [(PassP,CRight);(PST,SPos);(TAux,Cat)] ["(tns-past-pass-aux)"] deictic_past false

(* D296: participles coordinated under one auxiliary; the left conjunct is a passive TP, re-projected as TPp so no active clause is one *)
let tns_pres_pass_p = tns_entry ~shapes:pass_shapes [(PassP,Right);(TPp,Cat)] ["(tns-pass-p)"] deictic_pres false
let tns_past_pass_p = tns_entry ~shapes:pass_shapes [(PassP,Right);(PST,SPos);(TPp,Cat)] ["(tns-past-pass-p)"] deictic_past false
(* D296, D460: a conjunct: the agent closed or named as pass_close, pass_by and pass_by_q have it, PSV checked as pass_be does *)
let pass_e = List.concat_map (fun t ->
  let ct = CF (E, t) in
  makelexcat [(PassV,Right);(PSV,SPos);(LvPe,Cat)] (function _ -> Lambda (ct, function p -> close_first t p)) [("\\emp","",["(pass-e)"])]
  @ makelexcat [(ByP,Right);(PassV,Right);(PSV,SPos);(LvPe,Cat)]
    (function _ -> Lambda (E, function b -> Lambda (ct, function p -> naiveapply p b))) [("\\emp","",["(pass-e-by)"])]
  @ makelexcat [(ByP,Right);(PassV,Right);(PSV,SPos);(LvPe,Cat)]
    (function _ -> Lambda (CF (ct, t), function b -> Lambda (ct, function p -> naiveapply b p))) [("\\emp","",["(pass-e-by-q)"])]) pass_shapes
(* the topic time of a closed clause: its tense relation sits on the right branch of the outermost conjunctions *)
let rec topic_time_of e = match e with
  | T ("Prec", [tt; Now]) -> tt
  | T ("SubInt", [Now; tt]) -> tt
  | Conj (a, b) -> (match topic_time_of b with Uncomposed -> topic_time_of a | r -> r)
  | Ex (_, b) | Un (_, b) -> topic_time_of b
  | _ -> Uncomposed
(* D144's ATB coordinator over (LvPe, TPp): one patient, two closed events, both in the left conjunct's topic time *)
let and_tp_pass_at out =
  let c q = close_in_world world_actual q in
  (* a left conjunct with no tense relation is only read_type's dummy, which needs a well-typed result *)
  let join l phi = let tt = (match topic_time_of l with Uncomposed -> V "i" | tt -> tt) in
    Conj (l, c (Lambda (S, function ee -> Lambda (S, function e ->
      Conj (naiveapply (naiveapply phi ee) e, Conj (aspect_rel false tt e, in_world e)))))) in
  (* a passive clause has singular events whatever its patient, so one shape per subject prefix *)
  let ev = CF (S, CF (S,TF)) in
  makelexcat [(LvPe,RightO);(TPp,RightATB);(out,Cat)]
    (function _ -> Lambda (ev, function phi -> Lambda (ev, function psi -> join (c psi) phi)))
    [("and","",["and";"but"])]
  @ List.concat_map (fun sg -> makelexcat [(LvPe,RightO);(TPp,RightATB);(out,Cat)]
    (function _ -> Lambda (CF (sg, ev), function phi -> Lambda (CF (sg, ev), function psi ->
       Lambda (sg, function x -> join (c (naiveapply psi x)) (naiveapply phi x)))))
    [("and","",["and";"but"])]) [E; PE]
let and_tp_pass = and_tp_pass_at TPco

(* D460: participles coordinated below the auxiliary, so a modal's worlds or the perfect's precedence take both events; each conjunct closes its own Voice event *)
let and_lvp_pass =
  let ev = CF (S, CF (S,TF)) in
  let co p e = let u = V (genevent 1) and v = V (genevent 1) in
    Ex (u, Ex (v, Conj (naiveapply (naiveapply p u) v, T (coloc, [v; e])))) in
  let both p q = Lambda (S, function _ -> Lambda (S, function e -> Conj (co p e, co q e))) in
  let mk sem = makelexcat [(LvPe,RightO);(LvPe,RightATB);(LvPc,Cat)] sem [("and","",["and";"but"])] in
  mk (function _ -> Lambda (ev, function q -> Lambda (ev, function p -> both p q)))
  @ List.concat_map (fun sg -> mk (function _ -> Lambda (CF (sg, ev), function q -> Lambda (CF (sg, ev), function p ->
       Lambda (sg, function x -> both (naiveapply p x) (naiveapply q x)))))) [E; PE]
(* D460: been, being and be over that coordination; finite be stays with and_tp_pass, so `was seized and killed' has one derivation *)
let pass_co = List.concat_map (fun (w, lic) -> List.concat_map (fun t ->
    makelexcat [(LvPc,Right);(LvP,Cat);(lic,SMinus)] (function _ -> Lambda (t, function p -> p)) [("are","",[w])]) pass_shapes)
  [("been",PRF); ("being",PRG); ("be",INF)]
(* D460: `leaped upon him and was caught and squeezed': and_tp_atb with and_tp_pass's coordination, already closed, on the right *)
let and_tp_atb_pass =
  let c q = close_in_world world_actual q in
  let mk tr tl sem = makelexcat [(TPpc,RightO);(TP,RightATB);(TPco,Cat)] (function _ -> Lambda (tr, function phi -> Lambda (tl, function psi -> sem psi phi)))
      [("and","",["and";"but"])] in
  and_tp_pass_at TPpc
  @ List.concat_map (fun t -> mk TF t (fun psi phi -> Conj (c psi, phi))
      @ List.concat_map (fun sg -> mk (CF (sg, TF)) (CF (sg, t)) (fun psi phi ->
          Lambda (sg, function x -> Conj (c (naiveapply psi x), naiveapply phi x)))) [E; PE]) clause_shapes_headable

(* D304: also/still/even/yet after the copula: the particle head takes the copula's string by head movement; pi of the closed SLvP, as prt_pre's *)
let rec saturate e = match e with Lambda (ty, _) -> saturate (naiveapply e (make_dummy ty)) | e -> e
(* copular SLvP only: the rule-entry and habit heads also project SLvP, and they name an Entry or an Occ *)
let copular_slvp q = match saturate q with
  | Vcs () -> true
  | b -> let s = (try readableLF b with _ -> "") in
    mentions "Holder(" s && not (mentions "Entry(" s) && not (mentions "Occ(" s)
let prt_cop = List.concat_map (fun t -> makelexcat
  ~presup:(function z -> Lambda (t, function q -> T (z, [close_all_prt q])))
  [(SLvP,CRight);(SLvP,Cat)]
  (function _ -> Lambda (t, function q -> if copular_slvp q then q else Uncomposed))
  [("also","Also",["also"]); ("still","Still",["still"]); ("even","Even",["even"]); ("yet","Yet",["yet"])]) tns_shapes

(* D304: a fronted free participle over and_tp_pass's closed clause, controlled by the patient its two conjuncts share *)
let rec top_patients e = match e with
  | T ("patient", [_; x]) -> [x]
  | Conj (a, b) -> top_patients a @ top_patients b
  | Ex (_, b) -> top_patients b
  | _ -> []
(* and_tp_pass's shape: the left conjunct has a tense relation and the right one none, since it takes the left's topic time *)
let shared_patient psi = match psi with
  | Conj (l, r) when topic_time_of l <> Uncomposed && topic_time_of r = Uncomposed ->
      (match top_patients l with [x] when List.mem x (top_patients r) -> [x] | _ -> [])
  | _ -> []
(* D405: the closed participants (Agent, patient, Holder) of a conjunct, collected under subject_walk's binders *)
let rec participants bound e = match e with
  | Conj (a, b) -> participants bound a @ participants bound b
  | Ex (v, b) -> participants (v :: bound) b
  | Neg b -> participants bound b
  | D (_, v, _, c) | Num (_, v, _, c) | Com (_, v, _, c) | Rex (v, _, c) | Run (v, _, c) -> participants (v :: bound) c
  | T (("Agent" | "patient" | "Holder"), [_; x]) when closed_under bound x -> [x]
  | _ -> []
(* D405: and_tp_atb's and and_tp_neg's shapes, both conjuncts tensed or negated: the controller is the one participant both share *)
let tensed_or_neg x = topic_time_of x <> Uncomposed || (match x with Neg _ -> true | _ -> false)
let shared_atb_subject psi = match psi with
  | Conj (l, r) when tensed_or_neg l && tensed_or_neg r ->
      let uniq x = List.sort_uniq compare x in
      (try let pr = uniq (participants [] r) in
         (match List.filter (fun x -> List.mem x pr) (uniq (participants [] l)) with [x] -> [x] | _ -> [])
       with Invalid_argument _ -> [])
  | _ -> []
let ing_front_co = makelexcat [(ST,Right);(IngN,Right);(ST,Cat)]
  (function _ -> Lambda (TF, function psi -> Lambda (CF (E, CF (S,TF)), function pt ->
     match (match shared_patient psi with [] -> shared_atb_subject psi | l -> l) with
     | [x] -> if pt_refuses pt x then Uncomposed else Conj (psi, Ex (V "s_ing", naiveapply (naiveapply pt x) (V "s_ing")))
     | _ -> if psi = Vcs () then Conj (psi, Top) else Uncomposed)))
  [("\\emp","",["(ing-front-co)"])]

(* Pronoun variables carry an x prefix: read_type types a variable by its first character (s event, i interval), so an unprefixed `she' would be an event *)

(* A free pronoun is a free variable; the evaluator rejects it unless the assignment supplies it, as a deictic requires *)
let pro_sg = makelexcat
[(DP,Cat);(K,Minus)]
(function z -> V z)
[("it","xit",["it"]);
 ("him","xhim",["him"]);("her","xher",["her"]);
 (* `I'/`me' share xspeaker and `you'/`thee' xaddressee: case is a feature, not a difference in meaning *)
 ("me","xspeaker",["me"]);
 ("you","xaddressee",["you"]); ("thee","xaddressee",["thee"]);
 (* `this' as a pronoun is deictic like `it'; as a determiner it spells the definite, with its proximity not modelled *)
 ("this","xthis",["this"])]
(* D348: nominative KNom, which subject heads check and object and preposition heads do not *)
@ makelexcat
[(DP,Cat);(KNom,Minus)]
(function z -> V z)
[("he","xhe",["he"]);("she","xshe",["she"]);("I","xspeaker",["i";"I"])];;

(* `I' takes the bare present form, so the subject discharges the present head's check, not a person claim *)
let pro_sg_agr = makelexcat
[(DP,Cat);(SG3,SMinus);(KNom,Minus)]
(function z -> V z)
[("I","xspeaker",["i";"I"])];;

(* D121: `I' owing NSG3, which only the singular `don't'/`do' checks; D66's full person split is not built *)
let pro_nsg3 = makelexcat
[(DP,Cat);(NSG3,SMinus);(KNom,Minus)]
(function z -> V z)
[("I","xspeaker",["i";"I"])];;

(* Only nominative is enforced: `him relaxed' parses, since subject heads check K as well as KNom *)
let pro_pl = makelexcat
[(DP,Cat);(K,Minus)]
(function z -> PV z)
[("them","xxthem",["them"]);
 ("us","xxspeakers",["us"]);
 (* `you' is number-ambiguous and has both the singular entry and this plural one *)
 ("you","xxaddressees",["you"])]
@ makelexcat
[(DP,Cat);(KNom,Minus)]
(function z -> PV z)
[("they","xxthey",["they"]);("we","xxspeakers",["we"])];;

(* Reflexives have their own category RFL, which only object positions select, so Voice cannot bind its own external argument (`himself admired the lion') *)
let refl_sg = makelexcat
[(RFL,Cat);(K,Minus);(RFLX,SMinus)]
(function z -> V "xrefl")
[("himself","",["himself"]);("herself","",["herself"]);("itself","",["itself"])];;

(* D282: first- and second-person reflexives denote the speaker or addressee directly, with no binding head; `the lion admired myself' overgenerates *)
let refl_indexical = makelexcat
[(RFL,Cat);(K,Minus)]
(function z -> V z)
[("myself","xspeaker",["myself"]); ("yourself","xaddressee",["yourself"]); ("thyself","xaddressee",["thyself"])]
@ makelexcat
[(RFL,Cat);(K,Minus)]
(function z -> PV z)
[("ourselves","xxspeakers",["ourselves"]); ("yourselves","xxaddressees",["yourselves"])];;
let refl_pl = makelexcat
[(RFL,Cat);(K,Minus);(RFLXP,SMinus)]
(function z -> PV "xxrefl")
[("themselves","",["themselves"]);];;

(* transvp/transvp_pl with (RFL,Right) for (DP,Right); semantics unchanged, the binding head does the work *)
let transvp_refl = makelexcat
[(RFL,Right);(KObj,Pos);(VB,Cat)]
(function z -> Lambda (E, function x ->
   Lambda (S, function s -> Conj (T (z,[s]), T ("patient",[s;x])))))
transitive_words;;

let transvp_refl_pl = makelexcat
[(RFL,Right);(KObj,Pos);(VB,Cat)]
(function z -> Lambda (PE, function xx ->
   Lambda (S, function s -> Conj (T (z,[s]), T ("patient",[s;xx])))))
transitive_words;;

(* DP coordination, `the boy and the cat': the plurality whose atoms are exactly the conjuncts' atoms; `and' checks both conjuncts' case, as the double object does *)
let atom_in (t : expression) x = match read_type t with PE -> AtPlurPart (x, t) | _ -> Identity (x, t)
let sum_term a b =
  let xx = genplural 1 in
  PIota (xx, Un (V "x", Bicond (AtPlurPart (V "x", PV xx), Disj (atom_in a (V "x"), atom_in b (V "x")))))
let and_dp_at case_b case_a case_out =
  List.concat_map (fun (ta, tb) -> makelexcat [(DP,RightO);(case_b,Pos);(DP,RightO);(case_a,Pos);(DP,Cat);(case_out,Minus)]
    (function _ -> Lambda (tb, function b -> Lambda (ta, function a -> sum_term a b)))
    [("and","",["and"])]) [(E,E); (E,PE); (PE,E); (PE,PE)]
(* D348: a coordination with a nominative conjunct is nominative; the three entries split the four case pairs, so no pair gets two *)
let and_dp = and_dp_at KObj2 KObj K @ and_dp_at KNom2 K KNom @ and_dp_at KObj2 KNom KNom
(* D265: nouns coordinated under one determiner (`the field and forest'), a plural noun true of either noun's atoms, so the plural determiner gives the conjuncts' sum *)
let and_n = List.concat_map (fun (ca, cb) -> makelexcat [(cb,Right);(ca,Right);(Npl,Cat)]
  (function _ -> Lambda (CF (E,TF), function q -> Lambda (CF (E,TF), function p ->
     Lambda (E, function x -> Disj (naiveapply p x, naiveapply q x)))))
  [("and","",["and"])]) [(N,N); (N,Npl); (Npl,N); (Npl,Npl)]
(* two singular quantifiers, `a man and a lion': a plural quantifier over the pair *)
let and_gq = makelexcat [(DP,RightO);(KObj2,Pos);(DP,RightO);(KObj,Pos);(DP,Cat);(K,Minus)]
  (function _ -> Lambda (CF (CF (E,TF),TF), function q2 -> Lambda (CF (CF (E,TF),TF), function q1 ->
     Lambda (CF (PE,TF), function pr ->
       naiveapply q1 (Lambda (E, function x -> naiveapply q2 (Lambda (E, function y -> naiveapply pr (sum_term x y)))))))))
  [("and","",["and"])]

(* D365: an unpunctuated list `A B and C', and_dp with a second specifier landing left of the first *)
let sum_list ts =
  let xx = genplural 1 in
  PIota (xx, Un (V "x", Bicond (AtPlurPart (V "x", PV xx),
    List.fold_left (fun acc t -> Disj (acc, atom_in t (V "x"))) (atom_in (List.hd ts) (V "x")) (List.tl ts))))
let rec type_tuples n = if n = 0 then [[]] else List.concat_map (fun r -> [E :: r; PE :: r]) (type_tuples (n - 1))
(* cases lists the licensor of each conjunct, rightmost first; the semantics takes them in that order *)
let and_dp_list cases case_out =
  let n = List.length cases in
  List.concat_map (fun tys ->
    let rec lam acc = function
      | [] -> sum_list acc
      | t :: rest -> Lambda (t, function x -> lam (x :: acc) rest) in
    makelexcat (List.concat_map (fun c -> [(DP,RightO);(c,Pos)]) cases @ [(DP,Cat);(case_out,Minus)])
      (function _ -> lam [] tys) [("and","",["and"])]) (type_tuples n)
(* a list is nominative, so only a subject head checks it: as an object it would read `gave him the meat and the bread' as one theme *)
let and_dp3 = and_dp_list [KObj2; K; K] KNom @ and_dp_list [KNom2; K; K] KNom

(* Double object (`gave him this advice'): the recipient lands first and precedes the theme; one entry per number of recipient and theme (D114) *)
let ditrans_at theme pairs = List.concat_map (fun (tr, tx) -> makelexcat
[(DP,Right);(KObj,Pos);(theme,Right);(KObj2,Pos);(VB,Cat)]
(function z -> Lambda (tr, function r -> Lambda (tx, function x ->
   Lambda (S, function s -> Conj (Conj (T (z,[s]), T ("patient",[s;x])), T ("To",[s;r]))))))
[("give","give",["give";"gives";"gave";"given";"giving"]); ("send","send",["send";"sends";"sent";"sending"]);
 ("bring","bring",["bring";"brings";"brought";"bringing"]); ("show","show",["show";"shows";"showed";"shown";"showing"]);
 ("tell","tell",["tell";"tells";"told";"telling"]); ("teach","teach",["teach";"teaches";"taught";"teaching"]);
 ("promise","promise",["promise";"promises";"promised";"promising"]); ("sell","sell",["sell";"sells";"sold";"selling"]);
 ("spare","spare",["spare";"spares";"spared";"sparing"]);
 (* D269: `provide him a handle' *)
 ("provide","provide",["provide";"provides";"provided";"providing"]);
 (* D401: `repay him the favour' *)
 ("repay","repay",["repay";"repays";"repaid";"repaying"])]) pairs
let ditrans = ditrans_at DP [(E,E); (E,PE); (PE,E); (PE,PE)]
(* D312: the existential bare-plural theme; its case (KObj2,Pos) already lands only in the complement *)
let ditrans_ex = ditrans_at DPsl [(E,PE); (PE,PE)]
  (* D505: the existential bare-plural recipient *)
  @ to_dpsl (ditrans_at DP [(PE,E); (PE,PE)] @ ditrans_at DPsl [(PE,PE)]);;

(* Binding heads: voice_hm/vstar_hm/vstar_w_hm plus (RFLX,SPos) and an identity conjunct; subject orientation follows from Voice seeing only the external argument *)
let voice_refl = makelexcat
[(CausP,CRight);(VB,MinusJoin);(VB,Join);(DP,Right);(RFLX,SPos);(LvP,Cat)]
(function z -> Lambda (E, function x ->
   Lambda (S, function s -> Conj (Identity (V "xrefl", x), T (z,[s;x])))))
[("\\emp","Agent",["(voice-refl)";"(v-refl)"])];;

let vstar_refl = makelexcat
[(CausP,CRight);(VB,MinusJoin);(VB,Join);(DP,Right);(RFLXP,SPos);(LvP,Cat)]
(function z ->
  Lambda (PE, function xx ->
    Lambda (PS, function ee ->
      Conj (
        Identity (PV "xxrefl", xx),
        Un (V "x",
          Bicond (AtPlurPart (V "x", xx),
            Ex (V "se", Conj (AtPlurPart (V "se", ee), T (z, [V "se"; V "x"])))))))))
[("\\emp","Agent",["(voice*-refl)";"(vstar-refl)"])];;

(* Participation counterpart, so a reflexive clause keeps both Voice* readings, as vstar_w_recip does *)
let vstar_w_refl = makelexcat
[(CausP,CRight);(VB,MinusJoin);(VB,Join);(DP,Right);(RFLXP,SPos);(LvP,Cat)]
(function z ->
  Lambda (PE, function xx ->
    Lambda (PS, function ee ->
      Conj (
        Identity (PV "xxrefl", xx),
        Un (V "x",
          Impl (AtPlurPart (V "x", xx),
            Ex (V "se", Conj (AtPlurPart (V "se", ee), T (z, [V "se"; V "x"])))))))))
[("\\emp","Agent",["(voice*w-refl)";"(vstarw-refl)"])];;

(* D315: binding heads over a coordinated complement, voice_refl/vstar_refl/vstar_w_refl selecting CausPco phrasally as voice_co_sg does *)
let refl_co = List.map (fun (e : Lxcn.t) -> let (w, ftrs) = e.Lxcn.syntactic_cat in
    { e with Lxcn.syntactic_cat = (w, List.map (fun f -> if f = (CausP,CRight) then (CausPco,Right) else f) ftrs) })
  (voice_refl @ vstar_refl @ vstar_w_refl)

(* D463: `forgot himself and began to relax': refl_co also checking the infinitive-taking verb's ATT, as voice_co_att does *)
let refl_co_att = List.map (fun (e : Lxcn.t) -> let (w, fs) = e.Lxcn.syntactic_cat in
    let lic = if List.mem (RFLXP,SPos) fs then ATTP else ATT in
    { e with Lxcn.syntactic_cat = (w, List.concat_map (fun f -> if f = (DP,Right) then [f; (lic,SPos)] else [f]) fs) }) refl_co

(* D463: `himself and his hens': and_dp's sum with a reflexive first conjunct; the sum keeps the reflexive's category and its binder's licensee *)
let and_refl = List.concat_map (fun (ta, lic) -> List.concat_map (fun tb ->
    makelexcat [(DP,RightO);(KObj2,Pos);(RFL,RightO);(KObj,Pos);(lic,SPos);(RFL,Cat);(K,Minus);(lic,SMinus)]
      (function _ -> Lambda (tb, function b -> Lambda (ta, function a -> sum_term a b))) [("and","",["and"])]) [E; PE])
  [(E, RFLX); (PE, RFLXP)]

(* D315: coordinated free participles, co_sem's pattern on IngN: each participle its own event, CoLoc'd to the event the adjunct head binds *)
let and_ing = makelexcat [(IngN,Right);(IngN,Right);(IngN,Cat)]
  (function _ -> Lambda (CF (E, CF (S,TF)), function q -> Lambda (CF (E, CF (S,TF)), function p ->
     Lambda (E, function x -> Lambda (S, function s -> Conj (co_close p x s, co_close q x s))))))
  [("and","",["and";"but"])]

(* D461: `a wolf seized and bitten by dogs': two passive participles of one noun, the patient of each; ing_adjoin's head movement would carry `and' *)
let and_psv_n = makelexcat [(IngN,RightO);(IngN,Right);(IngNc,Cat)]
  (function _ -> Lambda (CF (E, CF (S,TF)), function q -> Lambda (CF (E, CF (S,TF)), function p ->
     let passive g = let b = (try naiveapply (naiveapply g (V "x_pchk")) (V "s_pchk") with _ -> Uncomposed) in
       match b with Vcs () -> true
       | _ -> any_node (fun l -> l = T ("patient", [V "s_pchk"; V "x_pchk"])) b && not (any_node (fun l -> l = T ("Agent", [V "s_pchk"; V "x_pchk"])) b) in
     if not (passive p && passive q) then Uncomposed else
     let own g x = let v = V (genevent 1) in Ex (v, naiveapply (naiveapply g x) v) in
     Lambda (E, function x -> Conj (own p x, own q x)))))
  [("and","",["and";"but"])]
let ing_adjoin_co = List.concat_map (fun ncat -> makelexcat [(IngNc,Right);(ncat,Right);(ncat,Cat)]
  (function _ -> Lambda (CF (E,TF), function pt -> Lambda (CF (E,TF), function n -> Lambda (E, function x ->
     Conj (naiveapply n x, naiveapply pt x)))))
  [("\\emp","",["(ing-adjoin-co)"])]) [N; Npl]

(* D315: attributive `A and A N', and_apred's conjunction over adj's predicates; the right conjunct is adj projecting NA, which only and_attr selects *)
let adj_a = List.map (fun (e : Lxcn.t) -> let (w, _) = e.Lxcn.syntactic_cat in { e with Lxcn.syntactic_cat = (w, [(AdjA,Cat)]) }) adj
let adj_na = swap_feat (N,Cat) (NA,Cat) adj @ swap_feat (Npl,Cat) (NplA,Cat) adj_pl @ swap_feat (Nmass,Cat) (NmassA,Cat) adj_mass
let and_attr = List.concat_map (fun (na, n) -> makelexcat [(na,Right);(AdjA,Right);(n,Cat)]
    (function _ -> Lambda (CF (E,TF), function nq -> Lambda (CF (E,TF), function a ->
       Lambda (E, function x -> Conj (naiveapply a x, naiveapply nq x)))))
    [("and","",["and";"but"])])
  [(NA, N); (NplA, Npl); (NmassA, Nmass)]

(* Possessive determiners: `his N' is the x such that N(x) & poss(x, xhe); poss is an uninterpreted primitive *)
let poss_sg = makelexcat
[(N,Right);(DP,Cat);(K,Minus)]
(function z -> Lambda (CF (E,TF), function p ->
   let x = gensingular 1 in Iota (x, Conj (apply p (V x), T ("poss", [V x; V z])))))
[("his","xhe",["his"]);("her","xher",["her"]);("its","xit",["its"]);
 ("my","xspeaker",["my"]);("your","xaddressee",["your"]);("thy","xaddressee",["thy"]);];;

let poss_pl = makelexcat
[(Npl,Right);(DP,Cat);(K,Minus)]
(function z -> Lambda (CF (E,TF), function p ->
   let xx = genplural 1 in
   PIota (xx, Un (V "x", Bicond (AtPlurPart (V "x", PV xx),
     Conj (apply p (V "x"), T ("poss", [V "x"; V z])))))))
[("his","xhe",["his"]);("her","xher",["her"]);("its","xit",["its"]);
 ("my","xspeaker",["my"]);("your","xaddressee",["your"]);("thy","xaddressee",["thy"]);];;

(* Plural possessor `their': its variable must be a PV to reach type PE (the xx prefix rule) *)
let poss_their_sg = makelexcat
[(N,Right);(DP,Cat);(K,Minus)]
(function z -> Lambda (CF (E,TF), function p ->
   let x = gensingular 1 in Iota (x, Conj (apply p (V x), T ("poss", [V x; PV z])))))
[("their","xxthey",["their"]);("our","xxspeakers",["our"]);];;

let poss_their_pl = makelexcat
[(Npl,Right);(DP,Cat);(K,Minus)]
(function z -> Lambda (CF (E,TF), function p ->
   let xx = genplural 1 in
   PIota (xx, Un (V "x", Bicond (AtPlurPart (V "x", PV xx),
     Conj (apply p (V "x"), T ("poss", [V "x"; PV z])))))))
[("their","xxthey",["their"]);("our","xxspeakers",["our"]);];;

(* the possessives over a mass noun (`your pity'), derived by the selector alone: the same description as the_ref_mass, with the possessor *)
let poss_mass =
  List.map (fun (e : Lxcn.t) -> let (w, fs) = e.Lxcn.syntactic_cat in
    { e with Lxcn.syntactic_cat = (w, List.map (fun f -> if f = (N,Right) then (Nmass,Right) else f) fs) })
    (poss_sg @ poss_their_sg)

(* D245: the possessive 's on a one-token name, `workday's software': poss_sg and poss_pl with the name as possessor *)
let name_poss_rows = List.map (fun (n, f) -> (n, n, [f ^ "'s"])) Open_class.names
let name_poss_at ?presup rows =
  makelexcat ?presup [(N,Right);(DP,Cat);(K,Minus)]
    (function z -> Lambda (CF (E,TF), function p ->
       let x = gensingular 1 in Iota (x, Conj (apply p (V x), T ("poss", [V x; Name z]))))) rows
  @ makelexcat ?presup [(Npl,Right);(DP,Cat);(K,Minus)]
    (function z -> Lambda (CF (E,TF), function p ->
       let xx = genplural 1 in
       PIota (xx, Un (V "x", Bicond (AtPlurPart (V "x", PV xx), Conj (apply p (V "x"), T ("poss", [V "x"; Name z]))))))) rows
let corp_presup name = function _ ->
  let named v = Conj (T ("CorpKind", [v]), T ("Named", [v; Name (name ^ " Corp")])) in
  Ex (V "x", Conj (named (V "x"), Un (V "y", Impl (named (V "y"), Identity (V "y", V "x")))))
(* `acme's': the possessor is the group atom, with group_atom_name's presupposition *)
let name_poss = name_poss_at name_poss_rows @ name_poss_at ~presup:(corp_presup "Acme") [("Acme*","Acme*",["acme's"])]

(* D245: `Air Canada', one group-atom name over two heads (D122's `in order to' idiom): `canada' projects NmT, which only `air' selects *)
let air_canada =
  makelexcat [(NmT,Cat)] (function _ -> Name "AirCanada*") [("canada","",["canada"])]
  @ List.concat_map (fun dp -> makelexcat ~presup:(corp_presup "AirCanada") ~no_accom:true [(NmT,Right);(dp,Cat);(K,Minus)]
      (function _ -> Lambda (E, function n -> n)) [("air","AirCanada",["air"])]) [DP; DPg]
  (* `air canada's website': `canada's N' is the possessive description, and `air' closes it *)
  @ makelexcat [(N,Right);(PossT,Cat)]
      (function _ -> Lambda (CF (E,TF), function p ->
         let x = gensingular 1 in Iota (x, Conj (apply p (V x), T ("poss", [V x; Name "AirCanada*"]))))) [("canada","",["canada's"])]
  @ makelexcat ~presup:(corp_presup "AirCanada") [(PossT,Right);(DP,Cat);(K,Minus)]
      (function _ -> Lambda (E, function d -> d)) [("air","AirCanada",["air"])]

(* D133: `his own N' is `his N'; own's emphasis is not modelled, and only a possessive takes the phrase *)
let own_classes = [(N, OwnN); (Npl, OwnNpl); (Nmass, OwnNm)]
let own_mod = List.concat_map (fun (n, own) ->
  makelexcat [(n,Right);(own,Cat)] (function _ -> Lambda (CF (E,TF), function p -> p)) [("own","",["own"])]) own_classes
let poss_own =
  List.map (fun (e : Lxcn.t) -> let (w, fs) = e.Lxcn.syntactic_cat in
    { e with Lxcn.syntactic_cat = (w, List.map (fun f -> match f with
        | (n, Right) when List.mem_assoc n own_classes -> (List.assoc n own_classes, Right) | _ -> f) fs) })
    (poss_sg @ poss_pl @ poss_their_sg @ poss_their_pl @ poss_mass)
(* D389: `his own' with no noun: the elided noun is a sort fixed by a free antecedent xown, as D286 leaves xother free *)
let own_bare = List.concat_map (fun own ->
  makelexcat [(own,Cat)] (function _ -> Lambda (E, function x -> T ("Sort", [x; V "xown"]))) [("own","",["own"])]) [OwnN; OwnNpl]

(* Mass noun: a predicate of quantities, like n_sg; mass/count lives in the category, and so in which determiners reach it (Link 1983) *)
let n_mass = makelexcat
[(Nmass,Cat)]
(function z -> (Lambda (E , function  x -> T (z,[x]))))
([("beer","beer",["beer"]);("water","water",["water"]);("wine","wine",["wine"]);
 ("gold","gold",["gold"]);("mud","mud",["mud"]);("rice","rice",["rice"]);
 ("gunk","gunk",["gunk"]);("furniture","furniture",["furniture"]);
 (* D339: `food' is mass, as every Aesop use is *)
 ("food","food",["food"]);] @ Open_class.n_mass_rows);;

(* Packaged plural `beers': a count noun of portions, sharing Portion with packager; not a form of the mass noun, or `beers is in the fridge' would parse *)
let n_mass_pl = makelexcat
[(Npl,Cat)]
(function z -> Lambda (E, function x ->
   (* a fixed bound name, not a gensym: a fresh one per application stops identical items merging *)
   let ym = V "y_pkgpl" in
   Ex (ym, Conj (T (z, [ym]), T ("Portion", [x; ym])))))
[("beer","beer",["beers"]);("water","water",["waters"]);("wine","wine",["wines"]);
 ("mud","mud",["muds"]);("rice","rice",["rices"])];;

(* Indefinite pivot, `there is a beer in the fridge': a weak DP needs the pivot's own category, since the pivot slot refuses DP *)
let a_piv = makelexcat
[(N,Right);(DPpivS,Cat);(QT,SMinus)]
(function z -> Lambda (CF (E,TF), function p ->
   let x = V (gensingular 1) in
   Lambda (CF (E,TF), function q -> D (Some, x, apply p x, apply q x))))
[("a","",["a";"an";]);];;

(* D329: `no' and `such a' pivots, no_obj's, no_pl's and such_a's meanings at a_piv's pivot categories *)
let no_piv =
  List.concat_map (fun n -> makelexcat
    [(n,Right);(DPpivS,Cat);(QT,SMinus)]
    (function _ -> Lambda (CF (E,TF), function p ->
       let x = V (gensingular 1) in
       Lambda (CF (E,TF), function q -> Neg (D (Some, x, apply p x, existential_closure_top (apply q x))))))
    [("no","",["no"])]) [N; Nmass]
  @ makelexcat
    [(Npl,Right);(DPpiv,Cat);(QT,SMinus)]
    (function _ -> Lambda (CF (E,TF), function p ->
       let xx = genplural 1 in
       Lambda (CF (PE,TF), function q ->
         Neg (Ex (PV xx, Conj (Un (V "x", Impl (AtPlurPart (V "x", PV xx), apply p (V "x"))),
                               existential_closure_top (apply q (PV xx))))))))
    [("no","",["no"])]
let such_piv = makelexcat
[(SuchN,Right);(DPpivS,Cat);(QT,SMinus)]
(function _ -> Lambda (CF (E,TF), function p ->
   let x = V (gensingular 1) in
   Lambda (CF (E,TF), function q -> D (Some, x, Conj (apply p x, T ("Such", [x])), apply q x))))
[("such","",["such"])];;

(* Universal packager (Bach 1986): a null head turning a mass noun into a count noun of its conventional portions, Portion(x,y); what fixes the portion is not modelled *)
(* D497: not over a noun with a count entry of its own, or `an example' has a second reading as a portion of example *)
let rec counted = function
  | T (n, [V "y_pkg"]) -> List.mem n Open_class.count_mass
  | Conj (a, b) -> counted a || counted b
  | _ -> false
let packager = makelexcat
[(Nmass,Right);(N,Cat)]
(function _ -> Lambda (CF (E,TF), function p ->
   Lambda (E, function x ->
     (* a fixed bound name, not a gensym: a fresh variable per application stops identical chart items merging *)
     let ym = V "y_pkg" in
     let body = apply p ym in
     if counted body then Uncomposed else Ex (ym, Conj (body, T ("Portion", [x; ym]))))))
[("\\emp","",["(packager)"])];;

(* Bare mass determiner: lam p lam q. Ex x (p(x) & q(x)), mentioning no atoms; DPsl, as stage-level only (Diesing (14)); bare_mass_gen keeps DP *)
let bare_mass = makelexcat
[(Nmass,Right);(DPsl,Cat);(K,Minus)]
(function _ -> Lambda (CF (E,TF), function p ->
   Lambda (CF (E,TF), function q ->
     let x = gensingular 1 in
     Ex (V x, Conj (apply p (V x), apply q (V x))))))
[("\\emp","",["(bare-mass)"])];;

(* Generic bare mass: the singular twin of bare_pl_gen, D (Gen, ...) with the (QT,SMinus) that q_top checks; Gen does not evaluate *)
let bare_mass_gen = makelexcat
[(Nmass,Right);(DP,Cat);(K,Minus);(QT,SMinus)]
(function _ -> Lambda (CF (E,TF), function p ->
   let x = gensingular 1 in
   Lambda (CF (E,TF), function q ->
     D (Gen, V x, apply p (V x), apply q (V x)))))
[("\\emp","",["(bare-mass-gen)"])];;

(* `the beer': the_ref's Iota over Nmass; no numeral, every, each or plural determiner selects Nmass, so `three beer' has no derivation *)
let the_ref_mass = makelexcat
[(Nmass,Right);(DP,Cat);(K,Minus)]
(function z -> Lambda (CF (E,TF), function p ->
   let x = gensingular 1 in Iota (x, apply p (V x))))
[("the","",["the";"the-sg";"thesg";"this";"that"]);];;

(* D270: `all' outside the subject: caseless twins of the possessive and mass definites, which only the `all' entries below select *)
let to_bare_dp es = List.map (fun (e : Lxcn.t) -> let (w, fs) = e.Lxcn.syntactic_cat in
  { e with Lxcn.syntactic_cat = (w, List.filter_map (fun f ->
      if f = (K,Minus) then Stdlib.Option.none else if f = (DP,Cat) then Stdlib.Option.some (DPbare,Cat) else Stdlib.Option.some f) fs) }) es
let bare_defs = to_bare_dp (poss_pl @ poss_mass @ the_ref_mass)
(* plural: every atom of the definite, a quantifier as `every' is; object case only (KObj, KObj2), so the subject keeps max_all's reading alone *)
let all_pl = List.concat_map (fun kc -> makelexcat [(DPbare,Right);(DP,Cat);(kc,Minus);(QT,SMinus)]
  (function _ -> Lambda (PE, function xx -> let x = V (gensingular 1) in
     Lambda (CF (E,TF), function q -> D (All, x, AtPlurPart (x, xx), apply q x))))
  [("all","",["all"])]) [KObj; KObj2]
(* D361: `all' floated after an object, max_all's vacuous content typed to plurals; (K,Pos) lands the DP to its left *)
let all_float = List.concat_map (fun kc -> makelexcat [(DP,Right);(K,Pos);(DP,Cat);(kc,Minus)]
  (function _ -> Lambda (PE, function xx -> xx))
  [("all","",["all"])]) [KObj; KObj2]
(* mass: the definite already denotes the maximal quantity, so `all his warmth' is `his warmth' *)
let all_mass = makelexcat [(DPbare,Right);(DP,Cat);(K,Minus)]
  (function _ -> Lambda (E, function x -> x))
  [("all","",["all"])]



(* Claim-register quantities and proportions; target strings follow the register's render.py (D13) *)

let register_units = ["usd"; "count"; "bps"; "pct_points"; "pct_of_base"; "fraction"; "years"; "days"]

let unit_n = makelexcat
[(UnitP,Cat)]
(function z -> Name z)
(List.map (fun u -> (u, u, [u])) register_units);;

(* `least'/`most' carry the direction; `at' is the identity that closes the two-token operator *)
let bound_lm = makelexcat
[(QtyP,Right);(BoundP,Cat)]
(function z -> Lambda (CF (Deg,TF), function q ->
   Lambda (Deg, function n ->
     let n1 = V (gendegree 1) in
     Ex (n1, Conj (naiveapply q n1,
                   if z = "least" then T ("DLeq", [n1; n]) else T ("DLeq", [n; n1]))))))
[("least","least",["least"]); ("most","most",["most"])];;

let bound_at = makelexcat
[(BoundP,Right);(QtyP,Cat)]
(function _ -> Lambda (CF (Deg,TF), function q -> q))
[("at","",["at"])];;

(* proportion chain, right-branching: the > share > of > X > in > Y, > quantity *)
let share_n = makelexcat
[(OfP,Right);(ShareP,Cat)]
(function _ -> Lambda (CF (Deg,TF), function q -> q))
[("share","share",["share"])];;

let share_of = makelexcat
[(IdentX,Right);(OfP,Cat)]
(function _ -> Lambda (CF (Deg,TF), function q -> q))
[("of","",["of"])];;

let share_in = makelexcat
[(DenP,Right);(InP,Cat)]
(function _ -> Lambda (CF (Deg,TF), function q -> q))
[("in","",["in"])];;

(* only `share_n' projects ShareP, so this `the' cannot reach any other phrase *)
let share_the = makelexcat
[(ShareP,Right);(QtyP,Cat)]
(function _ -> Lambda (CF (Deg,TF), function q -> q))
[("the","",["the"])]
@ makelexcat
[(ShareP,Right);(QtyPt,Cat)]
(function _ -> Lambda (CF (Deg,TF), function q -> q))
[("the","",["the"])];;

(* A range is inclusive on both sides; the low bound states no unit, the high one carries it *)
let range_span lo hi_pred =
  Lambda (Deg, function n ->
    let n1 = V (gendegree 1) and n2 = V (gendegree 1) in
    Conj (Ex (n1, Conj (T ("QtyVal", [Name lo; n1]), T ("DLeq", [n1; n]))),
          Ex (n2, Conj (naiveapply hi_pred n2, T ("DLeq", [n; n2])))))

let ident_qty cat = makelexcat
[(cat,Right);(cat,Cat)]
(function _ -> Lambda (CF (Deg,TF), function q -> q))

let range_between = makelexcat
[(RangeLo,Right);(QtyP,Cat)]
(function _ -> Lambda (CF (Deg,TF), function q -> q))
[("between","",["between"])];;

let range_and = makelexcat
[(QtyPt,Right);(AndP,Cat)]
(function _ -> Lambda (CF (Deg,TF), function q -> q))
[("and","",["and"])]
@ makelexcat
[(NoHi,Right);(AndHi,Cat)]
(function _ -> Lambda (CF (Deg,TF), function q -> q))
[("and","",["and"])];;

(* `no less than X and no more than Y u': one head per token, all identities but the numeral *)
let range_nolm =
  makelexcat [(LessLo,Right);(QtyP,Cat)]
    (function _ -> Lambda (CF (Deg,TF), function q -> q)) [("no","",["no"])]
  @ makelexcat [(MoreP,Right);(NoHi,Cat)]
      (function _ -> Lambda (CF (Deg,TF), function q -> q)) [("no","",["no"])]
  @ makelexcat [(ThanLo,Right);(LessLo,Cat)]
      (function _ -> Lambda (CF (Deg,TF), function q -> q)) [("less","",["less"])]
  @ makelexcat [(ThanHi,Right);(MoreP,Cat)]
      (function _ -> Lambda (CF (Deg,TF), function q -> q)) [("more","",["more"])]
  @ makelexcat [(NumBareLo,Right);(ThanLo,Cat)]
      (function _ -> Lambda (CF (Deg,TF), function q -> q)) [("than","",["than"])]
  @ makelexcat [(QtyPt,Right);(ThanHi,Cat)]
      (function _ -> Lambda (CF (Deg,TF), function q -> q)) [("than","",["than"])];;

(* Register MOMENT_PHRASE: a mean or median point renders `the mean 40 usd'; single_value renders bare *)
let mom_word = makelexcat
[(QtyPt,Right);(MomP,Cat)]
(function z -> Lambda (CF (Deg,TF), function q ->
   Lambda (Deg, function n -> Conj (naiveapply q n, T ("Moment", [Name z; n])))))
[("mean","mean",["mean"]); ("median","median",["median"])];;

let mom_the =
  List.concat_map (fun cat ->
    makelexcat
      [(MomP,Right);(cat,Cat)]
      (function _ -> Lambda (CF (Deg,TF), function q -> q))
      [("the","",["the"])])
    [QtyP; QtyPt];;

(* the five remaining OP_PHRASE values; `equals' below is the sixth *)
let cmp_dir strict = makelexcat
[(QtyPt,Right);((if strict then CmpRel else CmpWeak),Cat)]
(function z -> Lambda (CF (Deg,TF), function q ->
   Lambda (Deg, function n ->
     let n1 = V (gendegree 1) in
     Ex (n1, Conj (naiveapply q n1,
                   let lo, hi = if z = "below" then n, n1 else n1, n in
                   T ((if strict then "DLess" else "DLeq"), [lo; hi]))))))
[("below","below",["below"]); ("above","above",["above"])];;

(* `at or above' weakens to DLeq; the particle carries no disjunction and reaches nothing else *)
let cmp_or = makelexcat
[(CmpWeak,Right);(CmpOr,Cat)]
(function _ -> Lambda (CF (Deg,TF), function r -> r))
[("or","",["or"])];;

let cmp_at = makelexcat
[(CmpOr,Right);(CmpRel,Cat)]
(function _ -> Lambda (CF (Deg,TF), function r -> r))
[("at","",["at"])];;

(* a verb frame like `equals', not a CmpRel: the string carries no copula *)
let cmp_differs = makelexcat
[(FromP,Right);(IdentP,Right);(ST,Cat)]
(function _ -> Lambda (CF (Deg,TF), function q ->
   Lambda (E, function sc ->
     let n = V (gendegree 1) and n1 = V (gendegree 1) in
     Ex (n, Conj (T ("ScaleVal", [sc; n]),
                  Ex (n1, Conj (naiveapply q n1, NonIdentity (n, n1))))))))
[("differs","",["differs"])];;

let cmp_from = makelexcat
[(QtyPt,Right);(FromP,Cat)]
(function _ -> Lambda (CF (Deg,TF), function q -> q))
[("from","",["from"])];;

(* the copula frame: only CmpRel reaches it, and no English phrase projects CmpRel *)
let cmp_is = makelexcat
[(CmpRel,Right);(IdentP,Right);(ST,Cat)]
(function _ -> Lambda (CF (Deg,TF), function r ->
   Lambda (E, function sc ->
     let n = V (gendegree 1) in
     Ex (n, Conj (T ("ScaleVal", [sc; n]), naiveapply r n)))))
[("is","",["is"])];;

let cmp_equals = makelexcat
[(QtyP,Right);(IdentP,Right);(ST,Cat)]
(function _ -> Lambda (CF (Deg,TF), function q ->
   Lambda (E, function sc ->
     let n = V (gendegree 1) in
     Ex (n, Conj (T ("ScaleVal", [sc; n]), naiveapply q n)))))
[("equals","",["equals"])];;

(* The register's CATEGORY_DOMAIN values that are not snake_case, declared as entries; is_ident must not accept bare words, and the parser does not enforce the domain *)
let category_values = makelexcat
[(IdentP,Cat)]
(function z -> Name z)
(List.map (fun w -> (w, w, [w]))
  ["excluded"; "included"; "nested"; "parallel"; "t2"; "t3"]);;

(* Categorical operand `X equals the category Y': only equals and differs-from select CatQ, so an ordering operator on a category has no derivation; CatVal is an atom, not a degree *)
let cat_n = makelexcat
[(IdentP,Right);(CatP,Cat)]
(function _ -> Lambda (E, function v -> v))
[("category","",["category"])];;

(* only `cat_n' projects CatP, so this `the' reaches nothing else *)
let cat_the = makelexcat
[(CatP,Right);(CatQ,Cat)]
(function _ -> Lambda (E, function v -> v))
[("the","",["the"])];;

let cat_equals = makelexcat
[(CatQ,Right);(IdentP,Right);(ST,Cat)]
(function _ -> Lambda (E, function v -> Lambda (E, function f -> T ("CatVal", [f; v]))))
[("equals","",["equals"])];;

let cat_from = makelexcat
[(CatQ,Right);(FromCatP,Cat)]
(function _ -> Lambda (E, function v -> v))
[("from","",["from"])];;

let cat_differs = makelexcat
[(FromCatP,Right);(IdentP,Right);(ST,Cat)]
(function _ -> Lambda (E, function v -> Lambda (E, function f -> Neg (T ("CatVal", [f; v])))))
[("differs","",["differs"])];;

(* Open classes: arbitrary numerals and snake_case identifiers *)
let is_digits w =
  let ok = ref (String.length w > 0) and seen = ref false in
  String.iter (fun c ->
    if c >= '0' && c <= '9' then seen := true
    else if c <> '.' then ok := false) w;
  !ok && !seen

(* an identifier must carry an underscore, or every unknown English word would gain an entry *)
let is_ident w =
  let n = String.length w in
  let core = if n > 0 && w.[n-1] = ',' then String.sub w 0 (n-1) else w in
  let ok = ref (String.length core > 0) and under = ref false in
  String.iteri (fun i c ->
    if c = '_' then (under := true; if i = 0 then ok := false)
    else if not ((c >= 'a' && c <= 'z') || (c >= '0' && c <= '9')) then ok := false) core;
  !ok && !under

let register_open_class w =
  let n = String.length w in
  let comma = n > 0 && w.[n-1] = ',' in
  let core = if comma then String.sub w 0 (n-1) else w in
  if is_digits w then
    List.concat_map (fun (sel, cat) ->
      makelexcat
        [(sel,Right);(cat,Cat)]
        (function z -> Lambda (CF (Deg,TF), function hi -> range_span z hi))
        [(w, w, [w])])
      [(AndP, RangeLo); (AndHi, NumBareLo)]
    @ List.concat_map (fun cat ->
      makelexcat
        [(UnitP,Right);(cat,Cat)]
        (function z -> Lambda (E, function u ->
           Lambda (Deg, function d -> T ("Qty", [u; Name z; d]))))
        [(w, w, [w])])
      [QtyP; QtyPt]
  else if is_ident w && comma then
    makelexcat
      [(QtyP,Right);(DenP,Cat)]
      (function _ -> Lambda (CF (Deg,TF), function q ->
         Lambda (Deg, function d -> Conj (naiveapply q d, T ("Den", [Name core; d])))))
      [(w, core, [w])]
  else if is_ident w then
    makelexcat [(IdentP,Cat)] (function z -> Name z) [(w, w, [w])]
    @ makelexcat
        [(InP,Right);(IdentX,Cat)]
        (function z -> Lambda (CF (Deg,TF), function q ->
           Lambda (Deg, function d -> Conj (naiveapply q d, T ("Num", [Name z; d])))))
        [(w, w, [w])]
  else []

(* Grano 2017 (4) with Condoravdi & Lauer's realism: every Int world self-ascribes P, some Int world is doxastic; D168: the intention CAUSE*s its event (Grano 2024 (79b)) *)
let intention_content ?(opaque = false) pl p r =
  let w = V "w" in
  let content w =
    let c = if pl then PV (genplural 1) else V (gensingular 1) in
    let ee2 = if pl then PV (genevent 1) else V (genevent 1) and e2 = V (genevent 1) in
    let body = Ex (ee2, Ex (e2, Conj (naiveapply (naiveapply (naiveapply p c) ee2) e2,
        Conj (T ("Wld", [e2; w]), T ("CauseStar", [r; e2]))))) in
    Un (c, Impl (T ("Cpt", [r; w; c]), if opaque then acq_opaque r w body else body)) in
  Conj (Un (w, Impl (T ("Int", [r; w]), content w)),
        Ex (w, Conj (T ("Int", [r; w]), T ("Dox", [r; w]))))

(* the copula's shape (`be_pred'), so Holder and Holder* supply the holder and the stative tense heads locate the state *)
let intend_stat ?(opaque = false) forms feats = makelexcat ([(ToC,Right);(StatPv,Cat)] @ feats)
  (function z -> Lambda (CF (E, CF (S, CF (S, TF))), function p ->
     Lambda (PS, function ss -> Lambda (S, function s -> held_anchor ss s @@
       Un (V "se", Impl (AtPlurPart (V "se", ss),
         Conj (T (z, [V "se"]), intention_content ~opaque false p (V "se"))))))))
  [("intend", "intend", forms)]
(* split_past and split_infinitive key on (VB,Cat), so the stative root spells its tenses by hand as the copula's words do *)
let intend_at_o opaque = intend_stat ~opaque ["intend"] [] @ intend_stat ~opaque ["intends"] [(SG3,SMinus)] @ intend_stat ~opaque ["intended"] [(PST,SMinus)]
                @ intend_stat ~opaque ["intend"] [(INF,SMinus)] @ intend_stat ~opaque ["intended"] [(PRF,SMinus)]
let intend_at = intend_at_o false @ intend_at_o true
(* `intend not to V', as D122's `want not to V': every Int world's centre falls under the negated property there *)
let intend_stat_neg forms feats = makelexcat ([(ToCn,Right);(StatPv,Cat)] @ feats)
  (function z -> Lambda (CF (E, TF), function pn ->
     Lambda (PS, function ss -> Lambda (S, function s -> held_anchor ss s @@
       Un (V "se", Impl (AtPlurPart (V "se", ss),
         let r = V "se" and w = V "w" and c = V (gensingular 1) in
         Conj (T (z, [r]),
           Conj (Un (w, Impl (T ("Int", [r; w]), Un (c, Impl (T ("Cpt", [r; w; c]), at_world (naiveapply pn c) w)))),
                 Ex (w, Conj (T ("Int", [r; w]), T ("Dox", [r; w])))))))))))
  [("intend", "intend", forms)]
(* D167, E-j: a plural subject's intention as a body (Gilbert's joint commitment): one holder, the plurality, and a plural centre; KS keeps D162's distributive definite off it, as off a set predicate *)
let intend_coll forms feats = makelexcat ([(ToC,Right);(StatPj,Cat);(KS,SMinus)] @ feats)
  (function z -> Lambda (CF (PE, CF (PS, CF (S, TF))), function p ->
     Lambda (PS, function ss -> Lambda (S, function s -> held_anchor ss s @@
       Un (V "se", Impl (AtPlurPart (V "se", ss),
         Conj (T (z, [V "se"]), intention_content true p (V "se"))))))))
  [("intend", "intend", forms)]
let intend_at_coll = intend_coll ["intend"] [] @ intend_coll ["intended"] [(PST,SMinus)]
                     @ intend_coll ["intend"] [(INF,SMinus)] @ intend_coll ["intended"] [(PRF,SMinus)]
(* the collective holder: every part of the held state is held by the plurality itself, not by its members *)
let holder_coll = makelexcat
[(StatPj,CRight);(DP,Right);(KS,SPos);(SLvPv,Cat)]
(function z ->
  Lambda (PE, function xx ->
    Lambda (PS, function ee ->
      Conj (Ex (V "se", AtPlurPart (V "se", ee)),
            Un (V "se", Impl (AtPlurPart (V "se", ee), T (z, [V "se"; xx])))))))
[("\\emp","Holder",["(holder-coll-hm)"])];;
let intend_at_neg = intend_stat_neg ["intend"] [] @ intend_stat_neg ["intends"] [(SG3,SMinus)]
                    @ intend_stat_neg ["intended"] [(PST,SMinus)] @ intend_stat_neg ["intend"] [(INF,SMinus)]
                    @ intend_stat_neg ["intended"] [(PRF,SMinus)]

(* D171, Bratman's analysans: finite "intend that S", a held state whose Int worlds verify the clause; no event to bind, so no CAUSE*, Grano 2024 §4.3 *)
let intend_that_stat ?(opaque = false) forms feats = makelexcat ([(ThatP,Right);(StatPv,Cat)] @ feats)
  (function z -> Lambda (CF (W, TF), function q ->
     Lambda (PS, function ss -> Lambda (S, function s -> held_anchor ss s @@
       Un (V "se", Impl (AtPlurPart (V "se", ss),
         let r = V "se" and w = V "w" in
         Conj (T (z, [r]), Conj (Un (w, Impl (T ("Int", [r; w]), if opaque then acq_opaque r w (naiveapply q w) else naiveapply q w)), Ex (w, Conj (T ("Int", [r; w]), T ("Dox", [r; w])))))))))))
  [("intend", "intend", forms)]
let intend_that_o opaque = intend_that_stat ~opaque ["intend"] [] @ intend_that_stat ~opaque ["intends"] [(SG3,SMinus)] @ intend_that_stat ~opaque ["intended"] [(PST,SMinus)]
                  @ intend_that_stat ~opaque ["intend"] [(INF,SMinus)] @ intend_that_stat ~opaque ["intended"] [(PRF,SMinus)]
let intend_that = intend_that_o false @ intend_that_o true
(* D171/D183: done intentionally under the verb phrase's description: each agent of the cause that can intend holds an intention that CAUSE*s the event and whose worlds contain an event so described *)
let adv_intentionally_o opaque = makelexcat [(AdvPi,Cat)]
  (function _ -> Lambda (CF (S,TF), function q -> Lambda (S, function e ->
     (* the cause may be a participation sum, so a PV: a V ranges over atoms only (D172) *)
     let x = V "x_int" and cs = PV "ss_cs" and ag = V "s_ag" and r = V "s_int" and w = V "w_int" and e2 = V "s_ie" in
     let agent_of_e = Conj (Ex (cs, Conj (T ("cause", [cs; e]), Ex (ag, Conj (AtPlurPart (ag, cs), T ("Agent", [ag; x]))))), T ("Intender", [x])) in
     let described = Ex (e2, Conj (naiveapply q e2, T ("Wld", [e2; w]))) in
     let content = Un (w, Impl (T ("Int", [r; w]), if opaque then acq_opaque r w described else described)) in
     Conj (Ex (x, agent_of_e),
           Un (x, Impl (agent_of_e, Ex (r, Conj (T ("intend", [r]), Conj (T ("Holder", [r; x]), Conj (T ("CauseStar", [r; e]), content))))))))))
  [("intentionally", "intentionally", ["intentionally"]);
   (* D240: `deliberately' takes intentionally's entry, its nearest; TESS gives the two one LF *)
   ("deliberately", "deliberately", ["deliberately"])]
let adv_intentionally = adv_intentionally_o false @ adv_intentionally_o true
let int_adjoin = makelexcat [(AdvPi,Right);(VB,Right);(VB,Cat)]
  (function _ -> Lambda (CF (CF (S,TF), CF (S,TF)), function adv -> Lambda (CF (S,TF), function q ->
     Lambda (S, function e -> Conj (naiveapply q e, naiveapply (naiveapply adv q) e)))))
  [("\\emp","",["(int-adjoin)"])]

(* D165, White & Rawlins (15a): over an interval meeting the setting, r's holder held no [kind] state with r's [rel] worlds, in the setting's world *)
let no_prior_state kind rel s r =
  let i = V "i_pre" and k = V "i_pre2" and j = V "i_pre3" and w = V "w_pre" and w2 = V "w_pre2"
  and x = V "x_pre" and r0 = V (genevent 1) in
  Un (i, Impl (T ("Tau", [s; i]), Ex (k, Conj (T ("Meets", [k; i]),
    Neg (Ex (r0, Conj (Conj (T (kind, [r0]), Ex (x, Conj (T ("Holder", [r; x]), T ("Holder", [r0; x])))),
      Conj (Ex (j, Conj (T ("Tau", [r0; j]), T ("SubInt", [k; j]))),
        Conj (Ex (w, Conj (T ("Wld", [s; w]), T ("Wld", [r0; w]))),
              Un (w2, Bicond (T (rel, [r0; w2]), T (rel, [r; w2]))))))))))))
let no_prior_intention = no_prior_state "intend" "Int"

let setting_root pl lic holder words = makelexcat [(ToC,Right);(VB,Cat);(lic,SMinus)]
  (function z -> Lambda ((if pl then CF (PE, CF (PS, CF (S, TF))) else CF (E, CF (S, CF (S, TF)))), function p ->
     Lambda (S, function s ->
       let r = V (genevent 1) in
       let timed = Conj (Conj (T ("Res", [s; r]), result_located s r), no_prior_intention s r) in
       let held = Conj (Conj (T ("intend", [r]), T ("Holder", [r; holder s])), intention_content pl p r) in
       Conj (T (z, [s]), Ex (r, Conj (timed, held))))))
  words
let setting_words = [("decide", "decide", ["decide"; "decides"; "decided"; "deciding"]);
                     ("choose", "choose", ["choose"; "chooses"; "chose"; "choosing"])]
let setting_at = setting_root false ATT agent_of setting_words
let setting_at_pl = setting_root true ATTP agents_of_pl setting_words
(* D219: `decide/choose not to V': D116's negated property inside the intention's content, under the centre, as `intend_stat_neg' has it; no CAUSE*, there being no event to cause *)
let setting_root_neg pl lic holder words = makelexcat [(ToCn,Right);(VB,Cat);(lic,SMinus)]
  (function z -> Lambda (CF ((if pl then PE else E), TF), function pn ->
     Lambda (S, function s ->
       let r = V (genevent 1) and w = V "w" in
       let c = if pl then PV (genplural 1) else V (gensingular 1) in
       let timed = Conj (Conj (T ("Res", [s; r]), result_located s r), no_prior_intention s r) in
       let content = Conj (Un (w, Impl (T ("Int", [r; w]), Un (c, Impl (T ("Cpt", [r; w; c]), at_world (naiveapply pn c) w)))),
                           Ex (w, Conj (T ("Int", [r; w]), T ("Dox", [r; w])))) in
       let held = Conj (Conj (T ("intend", [r]), T ("Holder", [r; holder s])), content) in
       Conj (T (z, [s]), Ex (r, Conj (timed, held))))))
  words
let setting_at_neg = setting_root_neg false ATT agent_of setting_words @ setting_root_neg true ATTP agents_of_pl setting_words

(* D169, Grano 2024 p. 301's second option: one persuade, "cause y to come into the state its complement describes"; the complement fixes intention or belief *)
let res_ty pl = CF ((if pl then PE else E), CF (S, CF (S, TF)))
let persuade_root pl = makelexcat ~herit:(oc_controller_presup pl) [(DP,Right);(KObj,Pos);(ResC,Right);(OCT,Pos);(VB,Cat)]
  (function z -> Lambda ((if pl then PE else E), function y ->
     Lambda (res_ty pl, function q ->
       Lambda (S, function s ->
         let r = V (genevent 1) in
         Conj (Conj (T (z, [s]), T ("patient", [s; y])),
               Ex (r, Conj (Conj (T ("Res", [s; r]), T ("Holder", [r; y])), naiveapply (naiveapply (naiveapply q y) s) r)))))))
  [("persuade", "persuade", ["persuade"; "persuades"; "persuaded"; "persuading"])]
let persuade_at = persuade_root false @ persuade_root true
(* the infinitive: D166's intention, de se, timed by D165 *)
let res_intend pl = makelexcat [(ToCO,Right);(ResC,Cat)]
  (function _ -> Lambda ((if pl then oc_property_pl else oc_property), function p ->
     Lambda ((if pl then PE else E), function _y -> Lambda (S, function s -> Lambda (S, function r ->
       Conj (Conj (result_located s r, no_prior_intention s r), Conj (T ("intend", [r]), intention_content pl p r)))))))
  [("\\emp", "", ["(res-intend)"])]
(* the finite clause: a belief whose doxastic worlds verify it, timed alike; OCT lands it after the object as the infinitive's does *)
let res_believe pl = makelexcat [(ThatP,Right);(ResC,Cat);(OCT,Minus)]
  (function _ -> Lambda (CF (W, TF), function q ->
     Lambda ((if pl then PE else E), function _y -> Lambda (S, function s -> Lambda (S, function r ->
       let w = V "w" in
       Conj (Conj (result_located s r, no_prior_state "believe" "Dox" s r),
             Conj (T ("believe", [r]), Un (w, Impl (T ("Dox", [r; w]), naiveapply q w)))))))))
  [("\\emp", "", ["(res-believe)"])]
let res_comp = res_intend false @ res_intend true @ res_believe false @ res_believe true
(* D169: decide that S, a belief formed by the decider (Grano 2024 (97b)); the infinitive stays setting_root's *)
let decide_that = makelexcat [(ThatP,Right);(VB,Cat);(ATT,SMinus)]
  (function z -> Lambda (CF (W, TF), function q ->
     Lambda (S, function s ->
       let r = V (genevent 1) and w = V "w" in
       Conj (T (z, [s]), Ex (r, Conj (Conj (Conj (T ("Res", [s; r]), result_located s r), no_prior_state "believe" "Dox" s r),
         Conj (Conj (T ("believe", [r]), T ("Holder", [r; agent_of s])), Un (w, Impl (T ("Dox", [r; w]), naiveapply q w)))))))))
  [("decide", "decide", ["decide"; "decides"; "decided"; "deciding"])]

(* D180: `x sees to it that S', deliberative stit at the evaluation history and the seeing's run time: S throughout x's choice cell, not throughout the moment *)
let stit_it = makelexcat [(ThatP,Right);(ItThat,Cat)] (function _ -> Lambda (CF (W,TF), function q -> q)) [("it","",["it"])]
let stit_to = makelexcat [(ItThat,Right);(ToIt,Cat)] (function _ -> Lambda (CF (W,TF), function q -> q)) [("to","",["to"])]
let stit_see = makelexcat [(ToIt,Right);(VB,Cat);(ATT,SMinus)]
  (function z -> Lambda (CF (W,TF), function q -> Lambda (S, function s ->
     let w = world_actual and i = V "i_st" and h = V "w_h" in
     Conj (T ("stit", [s]), Ex (i, Conj (T ("Tau", [s; i]),
       Conj (Un (h, Impl (T ("Choice", [agent_of s; w; h; i]), naiveapply q h)),
             Ex (h, Conj (T ("Agree", [w; h; i]), Neg (naiveapply q h))))))))))
  [("see", "stit", ["see"; "sees"; "saw"; "seeing"])]

(* D237: the event-property object of `prevent': no referent is presupposed, since a prevented event need not occur *)
let the_evp = makelexcat [(Nev,Right);(DPevP,Cat);(K,Minus)]
  (function _ -> Lambda (CF (S,TF), function p -> p)) [("the","",["the";"a";"an"])]

(* D237: `x prevented N', the dual of D180's deliberative stit: no N-event on any history of x's choice cell, and one on some history through the moment *)
let prevent_ev = makelexcat [(DPevP,Right);(KObj,Pos);(VB,Cat);(ATT,SMinus)]
  (function z -> Lambda (CF (S,TF), function p -> Lambda (S, function s ->
     let w = world_actual and i = V "i_st" and h = V "w_h" and e = V "s_prev" in
     let occurs h = Ex (e, Conj (naiveapply p e, T ("Wld", [e; h]))) in
     Conj (T (z, [s]), Ex (i, Conj (T ("Tau", [s; i]),
       Conj (Un (h, Impl (T ("Choice", [agent_of s; w; h; i]), Neg (occurs h))),
             Ex (h, Conj (T ("Agree", [w; h; i]), occurs h)))))))))
  [("prevent", "prevent", ["prevent"; "prevents"; "prevented"; "preventing"])]

(* D238: `promise that S', a commitment whose fulfilment worlds verify S; Ful as the directives have it, keyed to the promiser's act *)
let promise_that = makelexcat [(ThatP,Right);(VB,Cat);(ATT,SMinus)]
  (function z -> Lambda (CF (W,TF), function q -> Lambda (S, function s ->
     let w = V "w" in Conj (T (z, [s]), Un (w, Impl (T ("Ful", [s; w]), naiveapply q w))))))
  [("promise", "promise", ["promise"; "promises"; "promised"; "promising"])]

(* D368: `order that S', promise_that's shape: every world in which the order is fulfilled verifies S *)
let order_that = makelexcat [(ThatP,Right);(VB,Cat);(ATT,SMinus)]
  (function z -> Lambda (CF (W,TF), function q -> Lambda (S, function s ->
     let w = V "w" in Conj (T (z, [s]), Un (w, Impl (T ("Ful", [s; w]), naiveapply q w))))))
  [("order", "order", ["order"; "orders"; "ordered"; "ordering"]); ("command", "command", ["command"; "commands"; "commanded"; "commanding"])]

(* D238: `promise to V', subject control: the promiser, by D8's holder description, does V in every fulfilment world *)
let promise_to = makelexcat [(ToC,Right);(VB,Cat);(ATT,SMinus)]
  (function z -> Lambda (CF (E, CF (S, CF (S, TF))), function p -> Lambda (S, function s ->
     let w = V "w" and ee2 = V (genevent 1) and e2 = V (genevent 1) in
     Conj (T (z, [s]), Un (w, Impl (T ("Ful", [s; w]),
       Ex (ee2, Ex (e2, Conj (naiveapply (naiveapply (naiveapply p (agent_of s)) ee2) e2, T ("Wld", [e2; w]))))))))))
  (* D249: the commissive `agree to V' on promise's entry *)
  [("promise", "promise", ["promise"; "promises"; "promised"; "promising"]); ("agree", "agree", ["agree"; "agrees"; "agreed"; "agreeing"])]

(* D327: `pretend to V', promise_to's shape over Pret, the worlds the pretence presents; no condition puts the actual world among them *)
let pretend_words = [("pretend","pretend",["pretend";"pretends";"pretended";"pretending"])]
let pretend_to = makelexcat [(ToC,Right);(VB,Cat);(ATT,SMinus)]
  (function z -> Lambda (CF (E, CF (S, CF (S, TF))), function p -> Lambda (S, function s ->
     let w = V "w" and ee2 = V (genevent 1) and e2 = V (genevent 1) in
     Conj (T (z, [s]), Un (w, Impl (T ("Pret", [s; w]),
       Ex (ee2, Ex (e2, Conj (naiveapply (naiveapply (naiveapply p (agent_of s)) ee2) e2, T ("Wld", [e2; w]))))))))))
  pretend_words
(* D327: `pretend to be AP': to_ctrl's stative twin in its own category, so no other ToC selector meets a copular infinitive *)
let to_ctrl_st = swap_feat (ToC,Cat) (ToCst,Cat) (stative_twin_overt to_ctrl)
let pretend_to_st = List.concat_map (fun t -> makelexcat [(ToCst,Right);(VB,Cat);(ATT,SMinus)]
  (function z -> Lambda (CF (E, t), function p -> Lambda (S, function s ->
     let w = V "w" and q = naiveapply p (agent_of s) in
     let ev_of = function PS -> PV (genevent 1) | _ -> V (genevent 1) in
     let described = match t with
       | CF (te, CF (S,TF)) -> let ee = ev_of te and e = V (genevent 1) in
           Ex (ee, Ex (e, Conj (naiveapply (naiveapply q ee) e, T ("Wld", [e; w]))))
       | CF (te, TF) -> let ss = ev_of te in Ex (ss, Conj (naiveapply q ss, T ("Wld", [ss; w])))
       | _ -> Uncomposed in
     Conj (T (z, [s]), Un (w, Impl (T ("Pret", [s; w]), described))))))
  pretend_words) clause_shapes_headable

(* D277: `begin to V', subject control; Onset relates the beginning to an event of V, which need not be completed or actual *)
let begin_to = makelexcat [(ToC,Right);(VB,Cat);(ATT,SMinus)]
  (function z -> Lambda (CF (E, CF (S, CF (S, TF))), function p -> Lambda (S, function s ->
     let ee2 = V (genevent 1) and e2 = V (genevent 1) in
     Conj (T (z, [s]), Ex (ee2, Ex (e2, Conj (naiveapply (naiveapply (naiveapply p (agent_of s)) ee2) e2, T ("Onset", [s; e2]))))))))
  [("begin", "begin", ["begin"; "begins"; "began"; "beginning"])]
  (* the plural controller, as setting_at_pl has it *)
  @ makelexcat [(ToC,Right);(VB,Cat);(ATTP,SMinus)]
  (function z -> Lambda (CF (PE, CF (PS, CF (S, TF))), function p -> Lambda (S, function s ->
     let ee2 = PV (genevent 1) and e2 = V (genevent 1) in
     Conj (T (z, [s]), Ex (ee2, Ex (e2, Conj (naiveapply (naiveapply (naiveapply p (agents_of_pl s)) ee2) e2, T ("Onset", [s; e2]))))))))
  [("begin", "begin", ["begin"; "begins"; "began"; "beginning"])]

(* D453: `begin V-ing' at begin_to's meaning: the gerund's Agent is moved off its event onto the event that causes it, as the infinitive's Voice has it *)
let begin_gerund =
  let words = [("begin", "begin", ["begin"; "begins"; "began"; "begun"])] in
  (* an object's quantifier scopes over the whole gerund, so the Agent conjunct may sit inside it *)
  let own_agent e c = any_node (fun l -> l = T ("Agent", [e; c])) in
  let strip e c = let ag = T ("Agent", [e; c]) in map_bottom_up (function Conj (a, b) when b = ag -> a | Conj (a, b) when a = ag -> b | x -> x) in
  let root lic ctl chk cause_arg agent_rel ev =
    makelexcat [(IngN,Right);(VB,Cat);(lic,SMinus)]
      (function z -> Lambda (CF (E, CF (S,TF)), function pt ->
         let sc = V "s_bgchk" in
         let probe = naiveapply (naiveapply pt chk) sc in
         (* a predicate's Holder, a passive's patient and a negated gerund are not begun by their agent; a dummy gerund composes, or the two plural entries key alike *)
         if probe <> Vcs () && (pt_refuses pt chk || ing_negated pt || not (own_agent sc chk probe)) then Uncomposed else
         Lambda (S, function s ->
           let c = ctl s and ee2 = ev (genevent 1) and e2 = V (genevent 1) in
           let verb = strip e2 c (naiveapply (naiveapply pt c) e2) in
           Conj (T (z, [s]), Ex (ee2, Ex (e2, Conj (Conj (agent_rel ee2 c, Conj (verb, T ("cause", [cause_arg ee2; e2]))), T ("Onset", [s; e2]))))))))
      words in
  let star exh ee c = Un (V "x", (if exh then (fun a b -> Bicond (a, b)) else (fun a b -> Impl (a, b)))
    (AtPlurPart (V "x", c)) (Ex (V "se", Conj (AtPlurPart (V "se", ee), T ("Agent", [V "se"; V "x"]))))) in
  root ATT agent_of (V "x_bgchk") (fun e -> Sing e) (fun e c -> T ("Agent", [e; c])) (fun v -> V v)
  @ root ATTP agents_of_pl (PV "xx_bgchk") (fun e -> e) (star true) (fun v -> PV v)
  @ root ATTP agents_of_pl (PV "xx_bgchk") (fun e -> e) (star false) (fun v -> PV v)

(* D405: `to V and to V', co_sem over two to-infinitives sharing their controller; each conjunct gets its own event *)
let and_toc =
  List.concat_map (fun (c, ev) ->
    let t = CF (c, CF (ev, CF (S,TF))) in
    makelexcat [(ToC,Right);(ToC,Right);(ToC,Cat)]
      (function _ -> Lambda (t, function q -> Lambda (t, function p ->
         Lambda (c, function x -> Lambda (ev, function ee -> Lambda (S, function e ->
           Conj (co_close (naiveapply p x) ee e, co_close (naiveapply q x) ee e)))))))
      [("and","",["and"])])
    [(E, S); (E, PS); (PE, PS); (PE, S)]

(* D386: `begin/want/wish to be AP', begin_to's and want's twins over D327's ToCst, the copular clause's events closed as pretend_to_st closes them *)
let ctrl_st_closed t q close =
  let ev_of = function PS -> PV (genevent 1) | _ -> V (genevent 1) in
  match t with
  | CF (te, CF (S,TF)) -> let ee = ev_of te and e = V (genevent 1) in Ex (ee, Ex (e, close (naiveapply (naiveapply q ee) e) e))
  | CF (te, TF) -> let ss = ev_of te in Ex (ss, close (naiveapply q ss) ss)
  | _ -> Uncomposed
let begin_to_st = List.concat_map (fun t -> makelexcat [(ToCst,Right);(VB,Cat);(ATT,SMinus)]
  (function z -> Lambda (CF (E, t), function p -> Lambda (S, function s ->
     Conj (T (z, [s]), ctrl_st_closed t (naiveapply p (agent_of s)) (fun b e -> Conj (b, T ("Onset", [s; e])))))))
  [("begin", "begin", ["begin"; "begins"; "began"; "beginning"])]) clause_shapes_headable
let want_de_se_st t p se w = let xc = V (gensingular 1) in
  Un (xc, Impl (T ("Cpt", [se; w; xc]), ctrl_st_closed t (naiveapply p xc) (fun b e -> Conj (b, T ("Wld", [e; w])))))
let want_st = List.concat_map (fun t -> want_stat ToCst (CF (E, t)) (want_de_se_st t)) clause_shapes_headable
let begin_ing_st = List.concat_map (fun t -> makelexcat [(ToCst,Right);(IngN,Cat)]
  (function z -> Lambda (CF (E, t), function p -> Lambda (E, function x -> Lambda (S, function s ->
     Conj (Conj (T (z, [s]), T ("Agent", [s; x])), ctrl_st_closed t (naiveapply p x) (fun b e -> Conj (b, T ("Onset", [s; e]))))))))
  [("beginning", "begin", ["beginning"])]) clause_shapes_headable
let want_ing_st = List.concat_map (fun t -> makelexcat [(ToCst,Right);(IngN,Cat)]
  (function z -> Lambda (CF (E, t), function p -> Lambda (E, function x -> Lambda (S, function s ->
     Conj (Conj (T (z, [s]), want_conditions s (want_de_se_st t p s)), T ("Holder", [s; x]))))))
  [("wishing","wish",["wishing"]); ("wanting","want",["wanting"]); ("desiring","want",["desiring"])]) clause_shapes_headable

(* D239: the settling `decide to V', decide_inst's shape with an infinitive: the decision's content worlds hold the subject's doing V, and a basic output of the committed procedure counts as it *)
let decide_inst_to_base =
  let prop = CF (E, CF (S, CF (S, TF))) in
  makelexcat
  (* the verb's pi joins the infinitive's pending controller pi (D232), saturated by the subject this entry takes *)
  ~herit:(Filter (fun aa api -> match (try read_type aa with _ -> TF) with
     | t when t = prop -> Lambda (E, function x ->
         let own = T ("Committed", [x]) and inner = (match api with Lambda _ -> naiveapply api x | _ -> api) in
         if inner = own then own else andp own inner)
     | _ -> api))
  ~no_accom:true
  [(ToC,Right);(DP,Right);(LvP,Cat)]
  (function z -> Lambda (prop, function p -> Lambda (E, function x ->
     Lambda (S, function _caus -> Lambda (S, function e ->
       let w = V "w" and ee2 = V (genevent 1) and e2 = V (genevent 1) in
       let content = Un (w, Impl (T ("Dcn", [e; w]), Ex (ee2, Ex (e2, Conj (naiveapply (naiveapply (naiveapply p x) ee2) e2, T ("Wld", [e2; w])))))) in
       let matrix = Conj (Conj (T ("deciding", [e]), T ("Agent", [e; x])), content) in
       let pi_event = Ex (V "s_out", Ex (V "y_case", Conj (Conj (T ("Output", [V "s_out"; V "y_case"]), T ("InD", [V "y_case"])),
                                                           T ("Counts-as-decision", [V "s_out"; e; x])))) in
       Conj (matrix, pi_event))))))
  [("decide","decide",["decide";"decides";"deciding"]);]

let decide_inst_to =
  decide_inst_to_base
  @ List.map (fun (e : Lxcn.t) ->
      { e with Lxcn.morphology = Inflection.of_list ["decide"];
               Lxcn.syntactic_cat = (fst e.Lxcn.syntactic_cat, snd e.Lxcn.syntactic_cat @ [(INF,SMinus)]) })
      decide_inst_to_base
  @ List.map (fun (e : Lxcn.t) ->
      { e with Lxcn.morphology = Inflection.of_list ["decided"];
               Lxcn.syntactic_cat = (fst e.Lxcn.syntactic_cat, snd e.Lxcn.syntactic_cat @ [(PST,SMinus)]) })
      decide_inst_to_base

(* D401: `hope to V', want's state and conditions de se (D159, D8) at hope's forms; no ECM twin, so no `hope NP to V' *)
let hope_to = let entry = want_entry ToC (CF (E, CF (S, CF (S, TF)))) want_de_se ("hope", "hope") in
  entry ["hope"] [] @ entry ["hopes"] [(SG3,SMinus)] @ entry ["hoped"] [(PST,SMinus)] @ entry ["hope"] [(INF,SMinus)] @ entry ["hoped"] [(PRF,SMinus)]
(* D401: `fail to V', begin_to's control shape: the failing, and no event of the infinitive by the controller at the actual world *)
let fail_words = [("fail", "fail", ["fail"; "fails"; "failed"; "failing"])]
let fail_to = makelexcat [(ToC,Right);(VB,Cat);(ATT,SMinus)]
  (function z -> Lambda (CF (E, CF (S, CF (S, TF))), function p -> Lambda (S, function s ->
     let ee2 = V (genevent 1) and e2 = V (genevent 1) in
     Conj (T (z, [s]), Neg (Ex (ee2, Ex (e2, Conj (naiveapply (naiveapply (naiveapply p (agent_of s)) ee2) e2, T ("Wld", [e2; world_actual])))))))))
  fail_words
  @ makelexcat [(ToC,Right);(VB,Cat);(ATTP,SMinus)]
  (function z -> Lambda (CF (PE, CF (PS, CF (S, TF))), function p -> Lambda (S, function s ->
     let ee2 = PV (genevent 1) and e2 = V (genevent 1) in
     Conj (T (z, [s]), Neg (Ex (ee2, Ex (e2, Conj (naiveapply (naiveapply (naiveapply p (agents_of_pl s)) ee2) e2, T ("Wld", [e2; world_actual])))))))))
  fail_words
(* D401: promise_to's plural controller, as begin_to has one *)
let promise_to_pl = makelexcat [(ToC,Right);(VB,Cat);(ATTP,SMinus)]
  (function z -> Lambda (CF (PE, CF (PS, CF (S, TF))), function p -> Lambda (S, function s ->
     let w = V "w" and ee2 = PV (genevent 1) and e2 = V (genevent 1) in
     Conj (T (z, [s]), Un (w, Impl (T ("Ful", [s; w]),
       Ex (ee2, Ex (e2, Conj (naiveapply (naiveapply (naiveapply p (agents_of_pl s)) ee2) e2, T ("Wld", [e2; w]))))))))))
  [("promise", "promise", ["promise"; "promises"; "promised"; "promising"]); ("agree", "agree", ["agree"; "agrees"; "agreed"; "agreeing"])]
(* D401: the -ing participles, the controller the Agent as ing_cp has it *)
let fail_ing = ing_of_att (List.filter (fun (e : Lxcn.t) -> List.mem (ATT,SMinus) (snd e.Lxcn.syntactic_cat)) fail_to)
(* D401: a verb with a P only it selects, prep_at's PP in a category of its own, raised as pp_raise raises it; the relation is uninterpreted *)
let pverb_at (prep, rel, pc, pr) words =
  List.concat_map (fun ty ->
    let p = makelexcat [(DP,Right);(K,Pos);(pc,Cat)] (function _ -> Lambda (ty, function y -> Lambda (S, function e -> T (rel,[e;y])))) [(prep,"",[prep])] in
    p @ to_dpsl p) [E; PE]
  @ makelexcat [(pr,Right);(VB,Cat)]
      (function z -> Lambda (CF (S,TF), function pp -> Lambda (S, function s -> Conj (T (z,[s]), naiveapply pp s)))) words
  @ makelexcat [(pc,CRight);(pr,Cat)] (function _ -> Vcs ()) [("\\emp","",["(" ^ prep ^ "-raise)"])]
let pverbs = pverb_at ("for", "For", PvFor, PvForR) [("ask","ask",["ask";"asks";"asked";"asking"])]
  @ pverb_at ("of", "Of", PvOf, PvOfR) [("drink","drink",["drink";"drinks";"drank";"drinking"])]

(* D402: ECM `suppose/consider/think DP to be XP', predict_ecm's shape over Dox: the for_ecm clause is the belief's content *)
let dox_ecm_words = [("suppose","suppose",["suppose";"supposes";"supposed";"supposing"]);
  ("consider","consider",["consider";"considers";"considered";"considering"]); ("think","think",["think";"thinks";"thought";"thinking"])]
let dox_ecm_at lic = makelexcat [(ForP,Right);(VB,Cat);(lic,SMinus)]
  (function z -> Lambda (CF (W,TF), function q -> Lambda (S, function s ->
     let w = V "w" in Conj (T (z, [s]), Un (w, Impl (T ("Dox", [s; w]), naiveapply q w))))))
  dox_ecm_words
let dox_ecm = dox_ecm_at ATT @ dox_ecm_at ATTP
let dox_ecm_ing = ing_of_att (dox_ecm_at ATT)

(* D403: `used to VP', D251's GEN over occasions as `usually' builds it, past by a hand-carried PST; no cessation entailment *)
let used_to =
  let shapes = [CF (PS, CF (S,TF)); CF (S, CF (S,TF))] in
  let mk ty sem = makelexcat [(UsedTo,Right);(SLvP,Cat);(PST,SMinus)] (function _ -> Lambda (ty, sem)) [("use","",["used"])] in
  List.concat_map (fun t ->
    List.concat_map (fun ty -> makelexcat [(LvP,Right);(INF,SPos);(UsedTo,Cat)] (function _ -> Lambda (ty, function p -> p)) [("to","",["to"])])
      [t; CF (E, t)]
    @ mk t (function p -> Lambda (PS, function h -> gen_occ h (hab_inst p)))
    @ gen_open_twins gen_occ gen_occ_u t mk) shapes
(* D437: `used to V and to V', and_toc's co_sem over two UsedTo conjuncts, their subject shared across the board *)
let and_usedto =
  List.concat_map (fun ev -> let t = CF (ev, CF (S,TF)) in
    makelexcat [(UsedTo,RightO);(UsedTo,RightATB);(UsedTo,Cat)]
      (function _ -> Lambda (t, function q -> Lambda (t, function p ->
         Lambda (ev, function ee -> Lambda (S, function e -> Conj (co_close p ee e, co_close q ee e))))))
      [("and","",["and"])]
    @ makelexcat [(UsedTo,RightO);(UsedTo,RightATB);(UsedTo,Cat)]
      (function _ -> Lambda (CF (E, t), function q -> Lambda (CF (E, t), function p ->
         Lambda (E, function x -> Lambda (ev, function ee -> Lambda (S, function e ->
           Conj (co_close (naiveapply p x) ee e, co_close (naiveapply q x) ee e)))))))
      [("and","",["and"])]) [PS; S]
(* D403: `had better VP', must's root necessity over `better' + a bare VP; its own category, since a ModPPI `had' would be split as a past *)
let better_inf = List.concat_map (fun t ->
  makelexcat [(LvP,Right);(INF,SPos);(BetP,Cat)] (function _ -> Lambda (t, function p -> p)) [("better","",["better"])]) tns_shapes
let had_better = modal_entry ~inf:false ~force:true ~neg:false ~sel:BetP ~cat:HadB [("must","",["had"])]
  @ better_inf @ stative_twin_overt better_inf
  @ tns_entry [(HadB,Right);(TP,Cat)] ["(tns-hadb)"] deictic_pres false
(* D403: `am come', the perfect of come with be: these be forms check PRFB, which only come's participle twins carry (added after the splits) *)
let perf_be =
  List.concat_map (fun t ->
    makelexcat [(LvP,Right);(PRFB,SPos);(PerfP,Cat)] (function _ -> Lambda (t, function p -> p))
      [("bep","", agree t ["is";"was"] ["are";"were"])]) tns_shapes
  @ List.concat_map (fun t ->
    makelexcat [(LvP,Right);(PRFB,SPos);(NSG3,SPos);(PerfP,Cat)] (function _ -> Lambda (t, function p -> p)) [("bep","",["am"])])
    (List.filter (fun t -> not (shape_is_plural t)) tns_shapes)
let d401_d404 = hope_to @ fail_to @ promise_to_pl @ fail_ing @ pverbs @ dox_ecm @ dox_ecm_ing @ used_to @ had_better @ perf_be

(* D454: `become a king', `become his servant': D277's Inch over the copula's predicate nominal and equative *)
let become_forms = ["become"; "becomes"; "became"]
let become_nominal =
  List.concat_map (fun (e : Lxcn.t) ->
    let (_, fs) = e.Lxcn.syntactic_cat in
    if List.mem (KNom2,Pos) fs || List.mem (KNom,Pos) fs then [] else
    [{ e with Lxcn.morphology = infl become_forms; Lxcn.syntactic_cat = (["become"], fs);
       Lxcn.expression = (match e.Lxcn.expression with
         | Lambda (t, g) -> Lambda (t, function y -> Lambda (PS, function ss -> Lambda (S, function s ->
             match naiveapply (naiveapply (g y) ss) s with
             | Conj (a, b) -> Conj (a, Conj (T ("Inch", [s]), b)) | r -> r)))
         | x -> x) }]) (be_nominal_a @ be_nominal_pl @ be_eq)
(* D454: `becoming AP / a king / his servant', being_pred's and being_nominal's participles with Inch on the state *)
let becoming =
  let hold p s x = Conj (Conj (T ("Inch", [s]), T ("Holder", [s; x])), p) in
  let w = [("becoming","",["becoming"])] in
  makelexcat [(APred,Right);(IngN,Cat)]
    (function _ -> Lambda (CF (S,TF), function p -> Lambda (E, function x -> Lambda (S, function s -> hold (naiveapply p s) s x)))) w
  @ makelexcat [(NPred,Right);(IngN,Cat)]
    (function _ -> Lambda (CF (E,TF), function p -> Lambda (E, function x -> Lambda (S, function s -> hold (naiveapply p x) s x)))) w
  (* RightO and KObj2 as be_eq has them; lib/recognize.ml's quantified_equative keys on this shape *)
  @ makelexcat [(DP,RightO);(KObj2,Pos);(IngN,Cat)]
    (function _ -> Lambda (E, function y -> Lambda (E, function x -> Lambda (S, function s -> hold (Identity (x, y)) s x)))) w

(* D455: `agree that S' on promise_that's entry; a that-complement identifies no controller, so the plural twin differs only in its licensee *)
let agree_words = [("agree", "agree", ["agree"; "agrees"; "agreed"; "agreeing"])]
let agree_that = List.concat_map (fun lic ->
  let ful z s q = let w = V "w" in Conj (T (z, [s]), Un (w, Impl (T ("Ful", [s; w]), naiveapply q w))) in
  makelexcat [(ThatP,Right);(VB,Cat);(lic,SMinus)]
    (function z -> Lambda (CF (W,TF), function q -> Lambda (S, function s -> ful z s q))) agree_words
  (* `agree with y that S': inform_root's order, the PP the with-phrase that `agree with y' adjoins *)
  @ makelexcat [(PP,Right);(InfC,Right);(OCT,Pos);(VB,Cat);(lic,SMinus)]
    (function z -> Lambda (CF (S,TF), function pp ->
       if not (mentions "With(s_agchk," (try readableLF (naiveapply pp (V "s_agchk")) with _ -> "")) then Uncomposed else
       Lambda (CF (W,TF), function q -> Lambda (S, function s -> Conj (ful z s q, naiveapply pp s))))) agree_words) [ATT; ATTP]
(* D455: `a hare pounced upon by an eagle': pass_prep's event, the stranded P's object the participle's controller *)
let pstr_n = makelexcat [(PStrN,Cat)]
  (function z -> Lambda (E, function y -> Lambda (S, function e -> Conj (T (z,[e;y]), T ("patient",[e;y])))))
  [("Through","Through",["through"]);("Upon","Upon",["upon"]);("On","On",["on"])]
let pass_prep_n = List.concat_map (fun (v, form, r) -> makelexcat [(PStrN,Right);(IngN,Cat)]
  (function z -> Lambda (CF (E, CF (S,TF)), function pp ->
     if not (pstr_is r (naiveapply (naiveapply pp (V "x_psn")) (V "s_psn"))) then Uncomposed else
     Lambda (E, function x -> Lambda (S, function s -> Conj (T (z,[s]), naiveapply (naiveapply pp x) s)))))
  [(v, v, [form])]) pass_prep_rows
(* D455: `get at DP' *)
let get_at = pverb_at ("at", "At", PvAt, PvAtR) [("get","get",["get";"gets";"got";"gotten";"getting"])]
let by_entries = refl_ctl @ refl_ing @ deprive_refl @ begin_gerund @ become_nominal @ becoming @ agree_that @ pstr_n @ pass_prep_n @ get_at

(* D413: `together' after a predicate (`were in a straw-yard together'), the manner adverb's uninterpreted predicate as D279's AdvSt on each held state *)
let together_st = makelexcat [(AdvSt,Cat)] (function z -> Lambda (S, function e -> T (z,[e]))) [("together","together",["together"])]
(* D413: `proud of DP', D291's full_of shape: ProudOf(s,y) as APred, and with the holder as ApNh for D314's postnominal site *)
let proud_of = List.concat_map (fun ty ->
  makelexcat [(OfF,Right);(APred,Cat)]
    (function z -> Lambda (ty, function y -> Lambda (S, function s -> T (z,[s;y])))) [("proud","ProudOf",["proud"])]
  @ makelexcat [(OfF,Right);(ApNh,Cat)]
    (function z -> Lambda (ty, function y -> Lambda (E, function x -> Lambda (S, function s ->
       Conj (T (z,[s;y]), T ("Holder",[s;x])))))) [("proud","ProudOf",["proud"])]) [E; PE]
let bl_d413 = together_st @ proud_of

(* D414: apposition on an indefinite anchor (`a mole a creature'): appos_a's shape over the anchor's quantifier, the noun conjoined inside its scope, at issue *)
let appos_gq_t = CF (CF (E,TF), TF)
let appos_a_ex = makelexcat
[(N,Right);(DP,RightO);(K,Pos);(DP,Cat);(K,Minus)]
(function _ -> Lambda (CF (E,TF), function n -> Lambda (appos_gq_t, function g ->
   (* an existential anchor only: a universal would make the appositive a restriction on every member *)
   let rec tmp_restr = function T (f, _) -> List.mem f tmp_nouns | Conj (a, b) -> tmp_restr a || tmp_restr b | _ -> false in
   let rec plain_restr = function T (_, [_]) | Ex (_, Conj (T (_, [_]), T ("Compound-rel", _))) -> true | Conj (a, b) -> plain_restr a && plain_restr b | _ -> false in
   (* a time-noun appositive is a duration or a frame (`watched a hare a day') *)
   if tmp_restr (try naiveapply n (V "x_achk") with _ -> Uncomposed) then Uncomposed else
   match naiveapply g (Lambda (E, function x -> T ("appos_chk", [x]))) with
   (* a time-noun anchor (`one winter a farmer') already has D127's frame reading; a modified anchor (`a boy bathing in') strands a particle *)
   | D (Some, _, r, _) when plain_restr r && not (tmp_restr r) -> Lambda (CF (E,TF), function q -> naiveapply g (Lambda (E, function x -> Conj (naiveapply n x, naiveapply q x))))
   (* the chart key's dummy anchor: the appositive must show in the key, or two nouns over one string merge *)
   | Vcs () -> Lambda (CF (E,TF), function _ -> naiveapply n (V "x_akey"))
   | _ -> Uncomposed)))
[("a","",["a";"an"])]
let bl_d414 = appos_a_ex

(* D415: listed prenominal participles in the attributive adjective's shape: passive, psv_n's patient with the event before now; -ing, ing_n's agent *)
let part_attr_body z passive = Lambda (E, function x -> let s = V "s_patt" and i = V "i_patt" in
  if passive then Ex (s, Conj (Conj (T (z,[s]), T ("patient",[s;x])), Ex (i, Conj (T ("Tau",[s;i]), T ("Prec",[i;Now])))))
  else Ex (s, Conj (T (z,[s]), T ("Agent",[s;x]))))
let part_attr = List.concat_map (fun c -> List.concat_map (fun (v, forms, passive) ->
    makelexcat [(c,Right);(NP,MinusJoin);(NP,Join);(c,Cat)] (function z -> part_attr_body z passive) [(v, v, forms)])
    [("hide",["hidden"],true); ("appoint",["appointed"],true); ("promise",["promised"],true); ("buzz",["buzzing"],false)])
  [N; Npl; Nmass]
let bl_d415 = part_attr

(* D416: bare `next P' as D127's `the next P', after the verb and fronted *)
let tmp_det_next p q = tmp_det_def (tmp_next p) q
let next_bare = tmp_adv_frame TmpN tmp_det_next [("next","",["next"])]
  @ List.concat_map (fun clause -> makelexcat [(TmpF,Right);(ST,Cat)]
      (function _ -> Lambda (CF (tmp_detty, clause), function x -> naiveapply x (tmp_det_expr tmp_det_next))) [("next","",["next"])])
    (List.map (fun ev -> CF (ev, CF (S, TF))) [PS; S] @ [TF])
(* D416: `some days', a frame: some interval of several days that the runtime lies inside; Days is uninterpreted *)
let tmp_noun_pl = makelexcat [(TmpNpl,Cat)] (function z -> Lambda (I, function i -> T (z, [i])))
  [("days","Days",["days"]); ("nights","Nights",["nights"]); ("hours","Hours",["hours"]); ("years","Years",["years"]);
   ("mornings","Mornings",["mornings"]); ("evenings","Evenings",["evenings"])]
let some_tmp = tmp_adv_frame TmpNpl tmp_det_ex [("some","",["some"])]
(* D416: `all the N round', D127's extent over a definite interval; AdvSt as well, so a copular predicate takes it, as `all day' *)
let tmp_round = makelexcat [(RoundW,Cat)] (function z -> Name z) [("round","round",["round"])]
  @ makelexcat [(RoundW,Right);(TmpNr,Cat)] (function z -> Lambda (E, function _ -> Lambda (I, function i -> T (z, [i]))))
      (List.map (fun w -> (w, w, [w])) tmp_nouns)
(* TmpNr only: with `the' over a bare TmpN, `relaxed all the year round' also read `round' as the particle *)
let tmp_the_d = makelexcat [(TmpNr,Right);(TmpD,Cat)] (function _ -> Lambda (CF (I,TF), function p -> p)) [("the","",["the"])]
let tmp_adv_st shape det rel rows = makelexcat [(shape,Right);(AdvSt,Cat)]
  (function _ -> Lambda (CF (I,TF), function p -> Lambda (S, function e -> det p (Lambda (I, function i -> rel e i))))) rows
let all_the_tmp = tmp_adv TmpD tmp_det_def tmp_rel_extent [("all","",["all"])]
  @ tmp_adv_st TmpD tmp_det_def tmp_rel_extent [("all","",["all"])]
  @ tmp_adv_st TmpN tmp_det_ex tmp_rel_extent [("all","",["all"])]
let bl_d416 = next_bare @ tmp_noun_pl @ some_tmp @ tmp_round @ tmp_the_d @ all_the_tmp

(* D439: particle idioms, one entry per idiom: the particle projects a category only its verb selects, as D342's nouns do *)
let get_forms = ["get";"gets";"got";"gotten";"getting"]
(* intransitive `get out/up/off' is `go' with the particle, the LF of `went out' *)
let idm_get = makelexcat [(IdmGet,Cat)] (function z -> Lambda (S, function e -> T (z,[e])))
    [("out","out",["out"]); ("up","up",["up"]); ("off","off",["off"])]
  @ makelexcat [(IdmGet,Right);(VB,Cat)]
    (function _ -> Lambda (CF (S,TF), function prt -> Lambda (S, function s -> Conj (T ("go",[s]), naiveapply prt s))))
    [("get","",get_forms)]
(* `get out of DP', let go of's device over of_inq's `of', the DP the source *)
let get_out_of s y = Conj (Conj (T ("go",[s]), T ("out",[s])), T ("From",[s; y]))
let idm_get_of = List.concat_map (fun ty ->
    makelexcat [(OfInq,Right);(IdmGetOf,Cat)] (function _ -> Lambda (ty, function y -> y)) [("out","",["out"])]
    @ makelexcat [(IdmGetOf,Right);(VB,Cat)]
      (function _ -> Lambda (ty, function y -> Lambda (S, function s -> get_out_of s y))) [("get","",get_forms)]) [E; PE]
  @ makelexcat [(OfInq,Right);(IdmGetOf,Cat)] (function _ -> Lambda (CF (CF (E,TF),TF), function q -> q)) [("out","",["out"])]
  @ makelexcat [(IdmGetOf,Right);(VB,Cat)]
    (function _ -> Lambda (CF (CF (E,TF),TF), function q -> Lambda (S, function s ->
       naiveapply q (Lambda (E, function y -> get_out_of s y))))) [("get","",get_forms)]
(* a transitive particle idiom in transvp_prt's and transvp_prt_pl_trn's shapes, the particle vacuous and the meaning the verb's *)
let idm_prt_tr cat prt pred verbs =
  makelexcat [(cat,Cat)] (function _ -> Vcs ()) [(prt,"",[prt])]
  @ makelexcat [(cat,Right);(DP,Right);(KObj,Pos);(VB,Cat)]
      (function _ -> Lambda (E, function x -> Lambda (S, function s -> pred s x))) verbs
  @ (let pl = makelexcat [(cat,Right);(DP,Right);(KObj,Pos);(VB,Cat);(TRN,SMinus)]
       (function _ -> Lambda (PE, function yy -> Lambda (S, function s -> pred s yy))) verbs in pl @ to_dpsl pl)
let patient_with v prt s x = let b = Conj (T (v,[s]), T ("patient",[s; x])) in if prt = "" then b else Conj (b, T (prt,[s]))
(* `get in DP' keeps D262's literal reading, as `took up his son' does *)
let idm_get_in = idm_prt_tr IdmGetIn "in" (patient_with "get" "in") [("get","",get_forms)]
let idm_point = idm_prt_tr IdmPoint "out" (patient_with "indicate" "") [("point","",["point";"points";"pointed";"pointing"])]
let idm_try = idm_prt_tr IdmTry "out" (patient_with "test" "") [("try","",["try";"tries";"tried";"trying"])]
(* `make off' = flee *)
let idm_make_off = makelexcat [(IdmOff,Cat)] (function _ -> Vcs ()) [("off","",["off"])]
  @ makelexcat [(IdmOff,Right);(VB,Cat)] (function _ -> Lambda (S, function s -> T ("flee",[s])))
    [("make","",["make";"makes";"made";"making"])]
(* `fell through', D323's intransitive-only particle sites *)
let through_prt = makelexcat [(PartPby,Cat)] (function z -> Lambda (S, function e -> T (z,[e]))) [("through","through",["through"])]
let bs_d439 = idm_get @ idm_get_of @ idm_get_in @ idm_point @ idm_try @ idm_make_off @ through_prt

(* D440: attributive `quite', D151's quite_rel in D150's degree-word slot *)
let quite_w = makelexcat [(DegW,Cat)]
  (function _ -> Lambda (E, function sc -> Lambda (S, function s -> quite_rel sc s))) [("quite","",["quite"])]
(* D440: a degree word over an adjective with a complement, measured on the adjective's own scale *)
let deg_comp cat ty body rows = makelexcat [(cat,Right);(DegW,Right);(APred,Cat)]
  (function z -> Lambda (ty, function c -> Lambda (deg_rel_t, function d -> Lambda (S, function s ->
     Conj (body c s, naiveapply (naiveapply d (Name z)) s))))) rows
let willing_deg = deg_comp ToC (CF (E, CF (S, CF (S, TF))))
  (fun p s -> Conj (T ("Willing", [s]), want_conditions s (want_de_se p s))) [("willing","Willing",["willing"])]
let bs_d440 = quite_w @ willing_deg @ swap_feat (APred,Cat) (ApTo,Cat) willing_deg

(* D441: `to'/`with' + DP at a category only the listed adjectives select, as of_full is full's; the quantified twin is idm_catch's `of' *)
let qdp_t = CF (CF (E,TF),TF)
let p_adj cat w = let es = List.concat_map (fun ty -> makelexcat [(DP,Right);(KObj,Pos);(cat,Cat)]
  (function _ -> Lambda (ty, function y -> y)) [(w,"",[w])]) [E; PE] in
  es @ to_dpsl es @ makelexcat [(DP,Right);(KObj,Pos);(cat,Cat)] (function _ -> Lambda (qdp_t, function q -> q)) [(w,"",[w])]
(* listed adjectives over a P category, APred and its degree twin, at E, PE and a quantified complement scoped inside the state *)
let adj_pcomp cat body rows =
  let at ty app = makelexcat [(cat,Right);(APred,Cat)]
      (function z -> Lambda (ty, function c -> Lambda (S, function s -> app c (body z s)))) rows
    @ List.concat_map (fun (w, sc, r) -> deg_comp cat ty (fun c s -> app c (body r s)) [(w, sc, [w])])
        (List.map (fun (w, r, _) -> (w, String.capitalize_ascii w, r)) rows) in
  List.concat_map (fun ty -> at ty (fun y f -> f y)) [E; PE] @ at qdp_t (fun q f -> naiveapply q (Lambda (E, f)))
(* to/with read as the postnominal AP + PP already reads them, A(s) & P(s,y) *)
let adj_prep a p s y = Conj (T (a,[s]), T (p,[s; y]))
let bs_d441 = p_adj ToA "to" @ p_adj WithA "with"
  @ adj_pcomp ToA (fun z s y -> adj_prep z "To" s y) [("useful","Useful",["useful"]); ("serviceable","Serviceable",["serviceable"])]
  @ adj_pcomp WithA (fun z s y -> adj_prep z "With" s y) [("luxuriant","Luxuriant",["luxuriant"])]
  (* `afraid of DP' is proud_of's AfraidOf over of_inq's `of', which has the quantified twin of_full lacks *)
  @ adj_pcomp OfInq (fun z s y -> T (z,[s; y])) [("afraid","AfraidOf",["afraid"]); ("guilty","GuiltyOf",["guilty"])]
  @ List.concat_map (fun ty -> makelexcat [(OfInq,Right);(ApNh,Cat)]
      (function z -> Lambda (ty, function y -> Lambda (E, function x -> Lambda (S, function s ->
         Conj (T (z,[s;y]), T ("Holder",[s;x])))))) [("afraid","AfraidOf",["afraid"])]) [E; PE]

(* D409: the patients of event s, as has_patient finds them *)
let rec patient_args s f = match f with
  | T ("patient", s' :: y :: _) when s' = s -> [y]
  | Conj (a, b) | Disj (a, b) | Impl (a, b) | Bicond (a, b) -> patient_args s a @ patient_args s b
  | Ex (_, b) | Un (_, b) | R (_, b) | Neg b | SClose b | EClose b -> patient_args s b
  | RestrEx (_, a, b) | Rex (_, a, b) | Run (_, a, b) -> patient_args s a @ patient_args s b
  | D (_, _, a, b) | Com (_, _, a, b) | Num (_, _, a, b) -> patient_args s a @ patient_args s b
  | _ -> []

(* D409: any two distinct atoms of ee have runtimes ordered one way or the other *)
let obo_ordered ee =
  let e1 = V "e_obo1" and e2 = V "e_obo2" and i1 = V "i_obo1" and i2 = V "i_obo2" in
  Un (e1, Un (e2, Impl (Conj (Conj (AtPlurPart (e1, ee), AtPlurPart (e2, ee)), NonIdentity (e1, e2)),
    Ex (i1, Ex (i2, Conj (Conj (T ("Tau", [e1; i1]), T ("Tau", [e2; i2])),
                          Disj (T ("Prec", [i1; i2]), T ("Prec", [i2; i1]))))))))

(* D409: with a patient, a plurality of subevents of s, one per atom of it as patient; without one, the events causing s, which Voice* gives one agent atom each *)
let obo_rel s body = match patient_args s body with
  | y :: _ ->
      let ss = PV "ss_obo" and x = V "x_obo" and se = V "se_obo" in
      Ex (ss, Conj (T ("SubEv", [ss; s]), Conj (Un (x, Bicond (AtPlurPart (x, y),
        Ex (se, Conj (AtPlurPart (se, ss), T ("patient", [se; x]))))), obo_ordered ss)))
  | [] -> let ss = PV "ss_obo" in Un (ss, Impl (T ("cause", [ss; s]), obo_ordered ss))

(* D409: `one by one', the first `one' the head; its adjoiner is adv_adjoin's, post-verbal *)
let one_by_one =
  makelexcat [(OboOne,Cat)] (function z -> Name z) [("one","one",["one"])]
  @ makelexcat [(OboOne,Right);(OboBy,Cat)] (function _ -> Lambda (E, function x -> x)) [("by","",["by"])]
  @ makelexcat [(OboBy,Right);(OboP,Cat)] (function _ -> Lambda (E, function x -> x)) [("one","",["one"])]
  @ makelexcat [(OboP,Right);(VB,Right);(VB,Cat)]
      (function _ -> Lambda (E, function _ -> Lambda (CF (S,TF), function q ->
         Lambda (S, function e -> let body = naiveapply q e in Conj (body, obo_rel e body)))))
      [("\\emp","",["(obo-adjoin)"])];;

(* D409: `by and by', afterwards's relation at the frame adverbs' sites *)
let by_and_by =
  makelexcat [(BabBy,Cat)] (function z -> Name z) [("by","by",["by"])]
  @ makelexcat [(BabBy,Right);(BabAnd,Cat)] (function _ -> Lambda (E, function x -> x)) [("and","",["and"])]
  @ makelexcat [(BabAnd,Right);(AdvF,Cat)]
      (function _ -> Lambda (E, function _ -> Lambda (I, function i -> List.assoc "afterwards" temporal_adverbs i)))
      [("by","",["by"])];;

(* D409: `more or less', a vacuous hedge, `less' the head, over a predicate noun (pred_a's NPred) or a predicative AP *)
let more_or_less =
  makelexcat [(MolOrW,Cat)] (function z -> Name z) [("or","or",["or"])]
  @ makelexcat [(MolOrW,Right);(MolOr,Cat)] (function _ -> Lambda (E, function x -> x)) [("more","",["more"])]
  @ makelexcat [(N,Right);(MolOr,Right);(NPred,Cat)]
      (function _ -> Lambda (CF (E,TF), function p -> Lambda (E, function _ -> p))) [("less","",["less"])]
  @ makelexcat [(APred,Right);(MolOr,Right);(APred,Cat)]
      (function _ -> Lambda (CF (S,TF), function p -> Lambda (E, function _ -> p))) [("less","",["less"])];;

(* D410: partitive `several of', `many of', `both of': D285's determiners over D69's of_part *)
let several_of = swap_feat (Npl,Right) (OfPart,Right) many_pl
let both_of = swap_feat (Npl,Right) (OfPart,Right) both_dist

(* D410: `a bit of' + mass noun, bare_mass's existential over a quantity at DP; the smallness is not modelled *)
let a_bit_of =
  makelexcat [(Nmass,Right);(OfMass,Cat)] (function _ -> Lambda (CF (E,TF), function p -> p)) [("of","",["of"])]
  @ makelexcat [(OfMass,Right);(BitN,Cat)] (function _ -> Lambda (CF (E,TF), function p -> p)) [("bit","",["bit"])]
  @ makelexcat [(BitN,Right);(DP,Cat);(K,Minus)]
      (function _ -> Lambda (CF (E,TF), function p -> Lambda (CF (E,TF), function q ->
         let x = gensingular 1 in Ex (V x, Conj (apply p (V x), apply q (V x))))))
      [("a","",["a"])];;

(* D411: `DP could' with its VP elided; the DP checks its case in place and precedes the modal *)
let could_ell =
  List.concat_map (fun ty -> List.concat_map (fun k ->
    (* one entry per spelling: the elided-VP modal leaves tense uninterpreted, so neither form is a past twin *)
    List.concat_map (fun w -> makelexcat [(DP,Right);(k,Pos);(ModE,Cat)] (function _ -> Lambda (ty, function y -> y))
      [("can","",[w])]) ["can"; "could"]) [K; KNom]) [E; PE]
let as_cl = List.concat_map (fun ty ->
  makelexcat [(ModE,Right);(AsCl,Cat)] (function _ -> Lambda (ty, function y -> y)) [("as","",["as"])]) [E; PE]

(* D411: every degree on sc of an event caused by an act of y, in a world accessible from e, stands in cmp to n1; and there is one *)
let adv_eq_std sc y e n1 cmp =
  let w = V "w_eq" and e2 = V "s_eq" and c = V "s_eqa" and n2 = V "n_eq" in
  let reach = Conj (Conj (T ("Acc", [e; w]), T ("Wld", [e2; w])),
                    Conj (Ex (c, Conj (T ("Agent", [c; y]), T ("cause", [Sing c; e2]))), T ("Meas", [sc; e2; n2]))) in
  Conj (Ex (w, Ex (e2, Ex (n2, reach))), Un (w, Un (e2, Un (n2, Impl (reach, naiveapply (naiveapply cmp n2) n1)))))

(* D411: [as [fast [as [he could]]]], D317's pieces with a clausal standard, measured on the event as D148's adverbs are *)
let adv_eq = List.concat_map (fun ty ->
  makelexcat [(AsCl,Right);(AdvEqP,Cat)]
    (function z -> Lambda (ty, function y -> Lambda (deg_rel, function cmp -> Lambda (S, function e ->
       let n1 = V (gendegree 1) in Ex (n1, Conj (T ("Meas", [Name z; e; n1]), adv_eq_std (Name z) y e n1 cmp))))))
    [("fast","Fast",["fast"]); ("quickly","quick",["quickly"]); ("loudly","loud",["loudly"]);
     ("well","Well",["well"]); ("much","Much",["much"])]) [E; PE]
  @ makelexcat [(AdvEqP,Right);(AdvP,Cat)]
      (function _ -> Lambda (CF (deg_rel, CF (S,TF)), function p ->
         naiveapply p (Lambda (Deg, function a -> Lambda (Deg, function b -> T ("DLeq", [a; b]))))))
      [("as","",["as"])];;

(* D412: degree `how' over an adjective, its variable xwh bound only by the exclamative head; no question head checks EXC *)
let how_exc = makelexcat [(AdjDeg,Right);(APred,Cat);(EXC,Minus)]
  (function _ -> Lambda (E, function sc -> Lambda (S, function s -> T ("Meas", [sc; s; V "xwh"])))) [("how","",["how"])]

(* D412: the exclamative head closes xwh and presupposes the closed clause (factive); no question head checks EXC *)
let excl_pi ev = function _ -> Lambda (CF (ev, CF (S,TF)), function p -> Ex (V "xwh", close_all_prt p))
let c_excl = List.concat_map (fun ev -> makelexcat ~presup:(excl_pi ev)
  [(VP,Right);(EXC,Pos);(ST,Cat)]
  (function _ -> Lambda (CF (ev, CF (S,TF)), function p ->
     Lambda (ev, function ee -> Lambda (S, function e -> Ex (V "xwh", naiveapply (naiveapply p ee) e)))))
  [("\\emp","",["(c-excl)"])]) [PS; S]
(* D412: manner `how' over an uninverted clause, the manner of its located event closed, with no mover, so no question item changes *)
let with_manner ev p = Lambda (ev, function ee -> Lambda (S, function e ->
  Conj (naiveapply (naiveapply p ee) e, T ("Manner", [e; V "xwh"]))))
let how_excl_cl = List.concat_map (fun ev -> makelexcat
  ~presup:(function _ -> Lambda (CF (ev, CF (S,TF)), function p -> Ex (V "xwh", close_all_prt (with_manner ev p))))
  [(VP,Right);(ST,Cat)]
  (function _ -> Lambda (CF (ev, CF (S,TF)), function p ->
     let q = with_manner ev p in
     Lambda (ev, function ee -> Lambda (S, function e -> Ex (V "xwh", naiveapply (naiveapply q ee) e)))))
  [("how","",["how"])]) [PS; S]

(* D412: identity `very', `the very N' = `the N'; refused over an attributive adjective, where very is the degree word *)
let very_adj_names = List.map (fun (_, z, _) -> z ^ "(x_vy)")
  ([("grey","Grey",["grey"]);("busy","Busy",["busy"]);("friendly","Friendly",["friendly"]);
    ("old","Old",["old"]);("new","New",["new"]);("interesting","Interesting",["interesting"])] @ Open_class.adjective_rows)
let very_id =
  makelexcat [(N,Right);(VeryN,Cat)]
    (function _ -> Lambda (CF (E,TF), function p ->
       let r = try readableLF (naiveapply p (V "x_vy")) with _ -> "" in
       if mentions "Holder(" r || List.exists (fun z -> mentions z r) very_adj_names then Uncomposed else p))
    [("very","",["very"])]
  @ makelexcat [(VeryN,Right);(DP,Cat);(K,Minus)]
      (function _ -> Lambda (CF (E,TF), function p -> let x = gensingular 1 in Iota (x, apply p (V x))))
      [("the","",["the";"this";"that"])];;

let bk_entries = one_by_one @ by_and_by @ more_or_less @ several_of @ both_of @ a_bit_of
  @ could_ell @ as_cl @ adv_eq @ how_exc @ c_excl @ how_excl_cl @ very_id

(* D442: `DP be' with its predicate elided; one entry per spelling, as could_ell, since the elided clause's tense is not interpreted *)
let be_ell =
  List.concat_map (fun ty -> List.concat_map (fun k ->
    List.concat_map (fun w -> makelexcat [(DP,Right);(k,Pos);(BeE,Cat)] (function _ -> Lambda (ty, function y -> y))
      [("be","",[w])]) ["am"; "is"; "are"; "was"; "were"]) [K; KNom]) [E; PE]
(* D442: `than DP be' is a ThanP, so the comparative's adjective supplies the elided predicate and comp_std the maximum *)
let than_cl = List.concat_map (fun ty ->
  makelexcat [(BeE,Right);(ThanP,Cat)] (function _ -> Lambda (ty, function y -> y)) [("than","",["than"])]) [E; PE]

(* D443: a listed property noun under `of', as a predicate of the held state and as the scale a degree word measures *)
let of_rows = [("service","Service",["service"]); ("use","Use",["use"]); ("value","Value",["value"]);
               ("importance","Importance",["importance"])]
let of_noun = makelexcat [(OfN,Cat)] (function z -> Lambda (S, function s -> T (z, [s]))) of_rows
  @ makelexcat [(OfNs,Cat)] (function z -> Name z) of_rows
(* `of great N': quite_rel's positive standard on the noun's scale *)
let of_great = makelexcat [(OfNs,Right);(OfN,Cat)]
  (function _ -> Lambda (E, function sc -> Lambda (S, function s -> quite_rel sc s))) [("great","",["great"])]
(* `the least N' is `N' with ever's licensee, as D390's minimisers; `the' is npi_min's *)
let of_least = makelexcat [(OfN,Right);(NpiThe,Right);(OfN,Cat);(NPI,SMinus)]
  (function _ -> Lambda (CF (S,TF), function p -> Lambda (E, function _ -> p))) [("least","",["least"])]
let be_of = makelexcat [(OfN,Right);(APred,Cat)] (function _ -> Lambda (CF (S,TF), function p -> p)) [("of","",["of"])]

let bt_entries = be_ell @ than_cl @ of_noun @ of_great @ of_least @ be_of

(* D446, D447: neg_aux's head and meaning over an auxiliary in T, with its spelling and any licensee it checks *)
let neg_aux_as ?(lic = []) w =
  let mk t = makelexcat ([(TAux,CRight)] @ lic @ [(NegP,Cat)])
    (function _ -> Lambda (t, function p -> under_subject t p (fun q -> Neg (close_in_world world_actual q)))) [w] in
  List.concat_map mk (neg_shapes PS @ neg_shapes S @ [CF (PE, CF (S, CF (S,TF)))])
(* D446: `never' after an auxiliary, D60's negation of the closed, tensed clause *)
let never_aux = neg_aux_as ("never","",["never"])
(* D447: `of no N' is `not of N': `no' is the identity owing NoOf, which only a null twin of neg_aux checks *)
let no_of = makelexcat [(OfN,Right);(OfNno,Cat);(NoOf,SMinus)] (function _ -> Lambda (CF (S,TF), function p -> p)) [("no","",["no"])]
let be_of_no = makelexcat [(OfNno,Right);(APred,Cat)] (function _ -> Lambda (CF (S,TF), function p -> p)) [("of","",["of"])]
let neg_of_no = neg_aux_as ~lic:[(NoOf,SPos)] ("\\emp","",["(neg-of-no)"])
(* D448: a listed of-noun with D441's `to DP', N(s) & To(s,y) as `useful to' *)
let of_noun_to = List.concat_map (fun ty -> makelexcat [(ToA,Right);(OfN,Cat)]
    (function z -> Lambda (ty, function y -> Lambda (S, function s -> adj_prep z "To" s y))) of_rows) [E; PE]
  @ makelexcat [(ToA,Right);(OfN,Cat)]
    (function z -> Lambda (qdp_t, function q -> Lambda (S, function s -> naiveapply q (Lambda (E, function y -> adj_prep z "To" s y))))) of_rows

let bv_entries = never_aux @ no_of @ be_of_no @ neg_of_no @ of_noun_to


(* D444: `do so', D439's idiom device: `so' is a particle only `do' selects, and the event property is a free constant, unresolved *)
let idm_do_so = makelexcat [(IdmSo,Cat)] (function _ -> Vcs ()) [("so","",["so"])]
  @ makelexcat [(IdmSo,Right);(VB,Cat)] (function _ -> Lambda (S, function s -> T ("So_pred",[s])))
    [("do","",["do";"does";"did";"done";"doing"])]

(* D445: differential `much': each difference DDiff(lo,hi,d) exceeds nmuchd, which meets the standard for differences, as very's nvery *)
let n_muchd = V "nmuchd"
let much_diff = Lambda (Deg, function lo -> Lambda (Deg, function hi ->
  let d = V (gendegree 1) in Ex (d, Conj (T ("DDiff", [lo; hi; d]), T ("DLess", [n_muchd; d])))))
(* comparative twins that take the difference relation; diff is applied low degree first *)
let with_diff diff a b = Conj (T ("DLess", [a; b]), naiveapply (naiveapply diff a) b)
let comp_adj_d = List.concat_map (fun ty -> makelexcat [(ThanP,Right);(CompD,Cat)]
  (function z -> Lambda (ty, function y -> Lambda (deg_rel, function diff -> Lambda (S, function s ->
     let n1 = V (gendegree 1) in
     Ex (n1, Conj (T ("Meas", [Name z; s; n1]),
       comp_std_rel (Name z) y n1 (Lambda (Deg, function a -> Lambda (Deg, function b -> with_diff diff a b)))))))))
  comparative_rows) [PE; E]
let comp_bare_d = makelexcat [(CompD,Cat)]
  (function z -> Lambda (deg_rel, function diff -> Lambda (S, function s ->
     let n1 = V (gendegree 1) in Ex (n1, Conj (T ("Meas", [Name z; s; n1]), with_diff diff n_ctx n1)))))
  comparative_rows
let more_less_d less =
  let w = if less then "less" else "more" in
  let ord diff a b = if less then with_diff diff b a else with_diff diff a b in
  makelexcat [(AdjDegP,Right);(CompD,Cat)]
    (function _ -> Lambda (CF (deg_rel, CF (S,TF)), function p -> Lambda (deg_rel, function diff ->
       naiveapply p (Lambda (Deg, function a -> Lambda (Deg, function b -> ord diff a b)))))) [(w,"",[w])]
  @ makelexcat [(AdjDeg,Right);(CompD,Cat)]
    (function _ -> Lambda (E, function sc -> Lambda (deg_rel, function diff -> Lambda (S, function s ->
       let n1 = V (gendegree 1) in Ex (n1, Conj (T ("Meas", [sc; s; n1]), ord diff n_ctx n1)))))) [(w,"",[w])]
let much_comp = makelexcat [(CompD,Right);(APred,Cat)]
  (function _ -> Lambda (CF (deg_rel, CF (S,TF)), function c -> Lambda (S, function s ->
     Conj (naiveapply (naiveapply c much_diff) s, T ("DStnd", [Name "Diff"; n_muchd]))))) [("much","",["much"])]

let bu_entries = idm_do_so @ comp_adj_d @ comp_bare_d @ more_less_d false @ more_less_d true @ much_comp

let () = open_class := [register_open_class]

(* D424: temporal `as', when_clause / when_pre's containment SubInt(main, sub) as `while' has it; the causal reading is not built *)
let as_sub_body phi psi = match tense_index phi, tense_index psi with
  | i_sub :: _, i_main :: _ ->
      Conj (Conj (existential_closure_top psi, existential_closure_top phi), T ("SubInt", [i_main; i_sub]))
  | _ -> Uncomposed
let as_temporal =
  List.concat_map (fun t1 -> List.concat_map (fun t2 ->
    let sem = function _ -> Lambda (t1, function phi -> Lambda (t2, function psi -> as_sub_body phi psi)) in
    makelexcat [(ST,Right);(ST,Right);(ST,Cat)] sem [("as","",["as"])]
    @ makelexcat [(ST,Right);(AdvCl,Cat)] sem [("as","",["as"])]) cond_shapes) cond_shapes

(* a clause of shape t at world w, as that_cp's three entries build it; None for a closed clause with no actual-world anchor *)
let clause_at t p = match t with
  | CF (ev, CF (S, TF)) -> Stdlib.Option.Some (fun w ->
      let ee = (if ev = PS then PV (genevent 1) else V (genevent 1)) and e = V (genevent 1) in
      at_world (Ex (ee, Ex (e, Conj (naiveapply (naiveapply p ee) e, T ("Wld", [e; w]))))) w)
  | CF (PS, TF) -> Stdlib.Option.Some (fun w -> let sg = PV (genplurevent 1) in
      at_world (Ex (sg, Conj (naiveapply p sg, T ("Wld", [sg; w])))) w)
  | _ -> if mentions_actual p then Stdlib.Option.Some (fun w -> at_world p w) else Stdlib.Option.None

(* D426: `it is said (that) S', a saying with no agent whose content worlds are S-worlds; S itself is not asserted *)
let said_body q = let e = V (genevent 1) and w = V "w_said" in
  Ex (e, Conj (T ("say", [e]), Un (w, Impl (T ("Con", [e; w]), q w))))
let said_that = makelexcat [(ThatP,Right);(SCt,Cat)]
  (function _ -> Lambda (CF (W,TF), function q ->
     Lambda (PS, function ss -> Lambda (S, function s -> held_anchor ss s @@ said_body (naiveapply q)))))
  [("said","",["said"])]
(* the bare clause and the parenthetical: `it is said' is one AdvCl, which adv_front fronts and adv_medial puts after the subject *)
let it_is_said =
  makelexcat [(SaidW,Cat)] (function z -> Name z) [("said","said",["said"])]
  (* one entry per spelling: is/was is not interpreted here, so neither form is a past twin *)
  @ List.concat_map (fun w -> makelexcat [(SaidW,Right);(SaidIs,Cat)] (function _ -> Lambda (E, function n -> n)) [("is","",[w])]) ["is"; "was"]
  @ List.concat_map (fun t2 ->
      makelexcat [(SaidIs,Right);(AdvCl,Cat)]
        (function _ -> Lambda (E, function _ -> Lambda (t2, function psi ->
           match clause_at t2 psi with Stdlib.Option.Some q -> said_body q | Stdlib.Option.None -> Uncomposed)))
        [("it","",["it"])]) cond_shapes
let d426 = said_that @ it_is_said

(* D427: `so A that S', so_rel's degree on the AP's state and cause from that state to S's event; S at issue, an event clause only *)
let so_that_res =
  makelexcat [(AdjDeg,Right);(SoA,Cat)] (function _ -> Lambda (E, function sc -> sc)) [("so","",["so"])]
  @ List.concat_map (fun t1 ->
      makelexcat [(ST,Right);(SoA,Right);(APred,Cat)]
        (function _ -> Lambda (t1, function phi -> Lambda (E, function sc -> Lambda (S, function s ->
           close_k phi [] (fun phi_body e_sub -> match e_sub with
             | [es] -> Conj (so_rel sc s, Conj (phi_body, T ("cause", [Sing s; es])))
             | _ -> Uncomposed)))))
        [("that","",["that"])]) event_cond_shapes

(* D428: an if-clause before or after a question; every answer is conditional, the cell relation stated over phi -> P at both worlds *)
let rec cond_cells body cw cw' = match body with
  | Un (x, b) -> Un (x, cond_cells b cw cw')
  | Bicond (a, b) -> Bicond (Impl (cw, a), Impl (cw', b))
  | _ -> Uncomposed
let if_q =
  List.concat_map (fun t1 ->
    makelexcat [(ST,Right);(IfQ,Cat)]
      (function _ -> Lambda (t1, function phi ->
         match clause_at t1 phi with Stdlib.Option.Some c -> Lambda (W, function w -> c w) | Stdlib.Option.None -> Uncomposed))
      [("if","",["if"])]) cond_shapes
  @ (let sem = function _ -> Lambda (q_ty, function q -> Lambda (CF (W,TF), function c ->
       Lambda (W, function w -> Lambda (W, function w' ->
         cond_cells (naiveapply (naiveapply q w) w') (naiveapply c w) (naiveapply c w'))))) in
     makelexcat [(QC,Right);(IfQ,Right);(QC,Cat)] sem [("\\emp","",["(if-q-pre)"])]
     @ makelexcat [(IfQ,Right);(QC,Right);(QC,Cat)]
         (function z -> Lambda (CF (W,TF), function c -> Lambda (q_ty, function q -> naiveapply (naiveapply (sem z) q) c)))
         [("\\emp","",["(if-q-post)"])])
let bp_entries = as_temporal @ d426 @ so_that_res @ if_q

(* D465: `if p had VPed, q would have VPed', cf_if's meaning over a fronted IfQ clause; the consequent still owes the CFM only a counterfactual `if' checks *)
let cf_front =
  List.concat_map (fun t2 ->
    makelexcat [(ST,Right);(CFM,SPos);(IfQ,Right);(ST,Cat)]
      (function _ -> Lambda (t2, function psi -> Lambda (CF (W,TF), function c ->
         cf_at (V "w_cf") (V "w_cf2") (naiveapply c) (existential_closure_top psi))))
      [("\\emp","",["(cf-front)"])]) cond_shapes

(* D466: `as if S' on an event e of kind P: at every closest S-world there is a P-event, and e is like each of them in manner; S holds at e's time, its own tense fake *)
let at_event_time e =
  let i = V "i_asif" in
  on_spine (function
    | T ("Prec", [V t; Now]) | T ("Prec", [Now; V t]) | T ("SubInt", [Now; V t]) ->
        Stdlib.Option.Some (Ex (i, Conj (T ("Tau", [e; i]), T ("SubInt", [i; V t]))))
    | _ -> Stdlib.Option.None)
let as_if =
  List.concat_map (fun t ->
    makelexcat [(IfQ,Right);(LvP,Right);(LvP,Cat)]
      (function _ -> Lambda (CF (W,TF), function c ->
         let like kind e =
           let w = V "w_ai" and e2 = V "s_ai" in
           let k = at_world (Conj (kind e2, T ("Wld", [e2; world_actual]))) w in
           cf_at w (V "w_ai2") (fun u -> at_event_time e (naiveapply c u))
             (Conj (Ex (e2, k), Un (e2, Impl (k, T ("MannerLike", [e; e2]))))) in
         let rec body ty p = match ty with
           | CF ((E | PE) as a, rest) -> Lambda (a, function x -> body rest (naiveapply p x))
           | CF (te, CF (S, TF)) -> Lambda (te, function ee -> Lambda (S, function e ->
               let ee2 = if te = PS then PV "ss_aic" else V "s_aic" in
               Conj (naiveapply (naiveapply p ee) e, like (fun e2 -> Ex (ee2, naiveapply (naiveapply p ee2) e2)) e)))
           | _ -> Uncomposed in
         Lambda (t, body t)))
      [("as","",["as"])])
    (List.filter (function CF (PS, TF) | CF (_, CF (PS, TF)) -> false | _ -> true) tns_shapes)

(* D467: `find out that S' is discover that S; the particle takes the that-clause, and only `find' takes the particle *)
let find_out_that =
  makelexcat [(ThatP,Right);(IdmFind,Cat)] (function _ -> Lambda (CF (W,TF), function q -> q)) [("out","",["out"])]
  @ swap_feat (ThatP,Right) (IdmFind,Right)
      (List.filter_map (fun (e : Lxcn.t) ->
         if not (List.exists (fun w -> Inflection.mem w e.Lxcn.morphology) ["discover"; "discovering"]) then Stdlib.Option.None else
         Stdlib.Option.Some { e with Lxcn.syntactic_cat = (["find"], snd e.Lxcn.syntactic_cat); Lxcn.morphology = infl (if Inflection.mem "discover" e.Lxcn.morphology
                                                             then ["find"; "finds"; "found"; "finding"] else ["finding"]) })
         (attitude_cp @ attitude_cp_pl @ ing_cp))
let cb_entries = cf_front @ as_if @ find_out_that

(* D456: `feeding ground' as one noun; `bank of DP' is the riverside, as `bank' alone is the institution, which only the institutional `the' selects *)
let feeding_ground = List.concat_map (fun (g, n, w) ->
    makelexcat [(g,Cat)] (function z -> Lambda (E, function x -> T (z,[x]))) [(w,"feeding-ground",[w])]
    @ makelexcat [(g,Right);(n,Cat)] (function _ -> Lambda (CF (E,TF), function p -> p)) [("feeding","",["feeding"])])
  [(FeedG, N, "ground"); (FeedGpl, Npl, "grounds")]
let bank_of = List.concat_map (fun (n, w) -> List.concat_map (fun (ty, app) ->
    makelexcat [(OfInq,Right);(n,Cat)]
      (function z -> Lambda (ty, function c -> Lambda (E, function x -> Conj (T (z,[x]), app c (fun y -> T ("poss",[x; y])))))) [(w,"riverbank",[w])])
    [(E, fun y f -> f y); (PE, fun y f -> f y); (qdp_t, fun q f -> naiveapply q (Lambda (E, f)))])
  [(N,"bank"); (Npl,"banks")]
(* `the deep', the sea: the_ref's definite over a noun no other determiner selects, so `a deep well' builds no `a deep' *)
let the_deep = makelexcat [(NThe,Cat)] (function z -> Lambda (E, function x -> T (z,[x]))) [("deep","deep",["deep"])]
  @ makelexcat [(NThe,Right);(DP,Cat);(K,Minus)]
    (function _ -> Lambda (CF (E,TF), function p -> let x = gensingular 1 in Iota (x, apply p (V x)))) [("the","",["the"])]
let bz_d456 = feeding_ground @ bank_of @ the_deep

(* D457: `accustomed to DP' on D441's entries, and over a gerund as of_ger_a has `afraid of seeing', To for Of *)
let to_ger = makelexcat [(IngN,Right);(ToG,Cat)] (function _ -> Lambda (CF (E, CF (S,TF)), function pt ->
    let g0 = naiveapply (naiveapply pt (V "x_gchk")) (V "s_tog") in
    if mentions "Agent(" (try readableLF g0 with _ -> "") then pt else Uncomposed)) [("to","",["to"])]
let accustomed_ger = makelexcat [(ToG,Right);(APred,Cat)]
  (function z -> Lambda (CF (E, CF (S,TF)), function pt -> Lambda (S, function s ->
     let w = V "w_ofg" and e = V "s_ofg" in
     Conj (T (z,[s]), Ex (w, Ex (e, Conj (Conj (naiveapply (naiveapply pt (holder_of s)) e, T ("Wld", [e; w])), T ("To", [s; e]))))))))
  [("accustomed","Accustomed",["accustomed"])]
let bz_d457 = adj_pcomp ToA (fun z s y -> adj_prep z "To" s y) [("accustomed","Accustomed",["accustomed"])] @ to_ger @ accustomed_ger

(* D502: `accustomed to V' at accustomed_ger's meaning: the infinitive's Voice event is folded into the verb's, as the gerund has one event (begin_gerund's inverse) *)
let accustomed_to_at cat = makelexcat [(ToC,Right);(cat,Cat)]
  (function z -> Lambda (CF (E, CF (S, CF (S, TF))), function p -> Lambda (S, function s ->
     let w = V "w_ofg" and ee2 = V (genevent 1) and e2 = V "s_ofg" in
     let body = naiveapply (naiveapply (naiveapply p (holder_of s)) ee2) e2 in
     let cs = T ("cause", [Sing ee2; e2]) in
     let close b = Conj (Conj (b, T ("Wld", [e2; w])), T ("To", [s; e2])) in
     let content = if any_node (fun l -> l = cs) body
       then Ex (e2, close (subst_var ee2 e2 (map_bottom_up (function Conj (a, b) when b = cs -> a | Conj (a, b) when a = cs -> b | x -> x) body)))
       else Ex (ee2, Ex (e2, close body)) in
     Conj (T (z, [s]), Ex (w, content)))))
  [("accustomed","Accustomed",["accustomed"])]
let cm_d502 = accustomed_to_at APred @ accustomed_to_at ApTo

(* D503: `who are still A' at a plural head's relative, prt_cop over the copula that rel_op_agr's operator licenses *)
let prt_cop_rel = swap_feat (SLvP,CRight) (SLvPr,CRight) (swap_feat (SLvP,Cat) (SLvPr,Cat) prt_cop)
(* D503: `than ourselves' is `than us': a first- or second-person reflexive denotes directly (D282); a third-person one needs a binder and is refused *)
let than_refl = List.concat_map (fun ty -> makelexcat
  [(RFL,Right);(K,Pos);(ThanX,Cat)]
  (function _ -> Lambda (ty, function y ->
     if List.mem y [V "xspeaker"; V "xaddressee"; PV "xxspeakers"; PV "xxaddressees"] then y else Uncomposed))
  [("than","",["than"])]) [PE; E]
let cm_d503 = there_rel_coda @ prt_cop_rel @ than_refl

(* D504: a definite appositive (`these robbers the cranes'): appos_a's shape, the anchor at issue, anchor = appositive in pi; lib/recognize.ml's appos_def_dead guards the anchor and the site *)
let appos_the =
  (* neither noun phrase contains a clause: `the lion being old the fox relaxed' is an absolute, `the lion seeing him the fox relaxed' no sentence *)
  let eventive = any_node (function Ex ((V v | PV v), _) -> v <> "" && v.[0] = 's' | _ -> false) in
  (* `the next day the lion relaxed' has D127's frame reading, as in appos_a_ex *)
  let temporal = any_node (function T (f, [_]) -> List.mem f ("moment" :: tmp_nouns) | _ -> false) in
  let entry n ty iota = makelexcat
    ~presup:(function _ -> Lambda (CF (E,TF), function p -> Lambda (ty, function x -> Identity (x, iota p))))
    [(n,Right);(DP,RightO);(K,Pos);(DP,Cat);(K,Minus)]
    (function _ -> Lambda (CF (E,TF), function p ->
       if eventive (naiveapply p (V "x_apchk")) then Uncomposed else
       Lambda (ty, function x -> if temporal x || eventive x then Uncomposed else x)))
    [("the","",["the"])] in
  entry N E (fun p -> let y = gensingular 1 in Iota (y, naiveapply p (V y)))
  @ entry Npl PE (fun p -> let yy = genplural 1 in
      PIota (yy, Un (V "x", Bicond (AtPlurPart (V "x", PV yy), naiveapply p (V "x")))))

(* D458: an at- or by-PP on a participial adjective's state, A(s) & P(s,y); `broken' and `wounded' are left out, as their verbal passives take the by-phrase *)
let pp_participial = List.filter (fun a -> not (List.mem a ["Broken"; "Wounded"])) (List.map (fun (_, p, _) -> p) Open_class.participial_rows)
let rec participial_on s f = match f with
  | T ("Meas", Name a :: x :: _) | T (a, [x]) -> x = s && List.mem a pp_participial
  | Conj (a, b) -> participial_on s a || participial_on s b
  | Ex (_, b) -> participial_on s b
  | _ -> false
(* an individual argument only: P + gerund controls by the event's agent, which a state lacks *)
let rec at_by_on s f = match f with
  | T (("At" | "By"), [x; y]) -> x = s && y <> V "s_ger"
  | Conj (a, b) -> at_by_on s a || at_by_on s b
  | Ex (_, b) | D (_, _, _, b) | RestrEx (_, _, b) | Rex (_, _, b) | Num (_, _, _, b) -> at_by_on s b
  | _ -> false
let ap_pp = makelexcat [(PP,Right);(APred,Right);(APred,Cat)]
  (function _ -> Lambda (CF (S,TF), function pp -> Lambda (CF (S,TF), function q ->
     let s0 = V "s_appchk" in
     if not (at_by_on s0 (naiveapply pp s0) && participial_on s0 (naiveapply q s0)) then Uncomposed else
     Lambda (S, function s -> Conj (naiveapply q s, naiveapply pp s)))))
  [("\\emp","",["(ap-pp)"])]
(* `so frightened at his size that S', so_that_res with the PP inside the result clause *)
let so_that_pp = makelexcat [(PP,Right);(SoA,Right);(SoAP,Cat)]
  (function _ -> Lambda (CF (S,TF), function pp -> Lambda (E, function sc ->
     let s0 = V "s_appchk" in
     if not (at_by_on s0 (naiveapply pp s0) && (match sc with Name a -> List.mem a pp_participial | _ -> false)) then Uncomposed else
     Lambda (S, function s -> Conj (so_rel sc s, naiveapply pp s)))))
  [("\\emp","",["(so-ap-pp)"])]
  @ List.concat_map (fun t1 ->
      makelexcat [(ST,Right);(SoAP,Right);(APred,Cat)]
        (function _ -> Lambda (t1, function phi -> Lambda (CF (S,TF), function p -> Lambda (S, function s ->
           close_k phi [] (fun phi_body e_sub -> match e_sub with
             | [es] -> Conj (naiveapply p s, Conj (phi_body, T ("cause", [Sing s; es])))
             | _ -> Uncomposed)))))
        [("that","",["that"])]) event_cond_shapes
let bz_d458 = ap_pp @ so_that_pp

(* D459: a PP after a frame adverb (`brought it at once as a gift'): the PP on the result event, the adverb on the agent's, as pp_adjoin and frame_adjoin have them *)
let adv_then_pp = List.concat_map (fun te ->
    makelexcat [(PP,Right);(AdvF,Right);(AdvFP,Cat)]
      (function _ -> Lambda (CF (S,TF), function pp -> Lambda (CF (I,TF), function adv ->
         Lambda (te, function ee -> Lambda (S, function s -> Conj (naiveapply pp s, locate_runtime adv ee))))))
      [("\\emp","",["(adv-pp)"])]
    (* a further PP, as pp_adjoin iterates *)
    @ makelexcat [(PP,Right);(AdvFP,Right);(AdvFP,Cat)]
      (function _ -> Lambda (CF (S,TF), function pp -> Lambda (CF (te, CF (S,TF)), function r ->
         Lambda (te, function ee -> Lambda (S, function s -> Conj (naiveapply (naiveapply r ee) s, naiveapply pp s))))))
      [("\\emp","",["(adv-pp-pp)"])]) [S; PS]
let rec conj_at t r q = match t with
  | CF ((E | PE) as a, rest) -> Lambda (a, function x -> conj_at rest r (naiveapply q x))
  | CF (te, CF (S, TF)) -> Lambda (te, function ee -> Lambda (S, function s ->
      Conj (naiveapply (naiveapply q ee) s, naiveapply (naiveapply r ee) s)))
  | _ -> Uncomposed
let rec result_te t = match t with
  | CF ((E | PE), rest) -> result_te rest
  | CF (te, CF (S, TF)) -> [te]
  | _ -> []
(* a predicate of the caused event under a clause shape's leading arguments *)
let rec event_conj_at t pp q = match t with
  | CF ((E | PE) as a, rest) -> Lambda (a, function x -> event_conj_at rest pp (naiveapply q x))
  | CF (te, CF (S, TF)) -> Lambda (te, function ee -> Lambda (S, function s -> Conj (naiveapply (naiveapply q ee) s, naiveapply pp s)))
  | _ -> Uncomposed
let adv_pp_adjoin = List.concat_map (fun t -> List.concat_map (fun te ->
    makelexcat [(AdvFP,Right);(LvP,Right);(LvP,Cat)]
      (function _ -> Lambda (CF (te, CF (S,TF)), function r -> Lambda (t, function q -> conj_at t r q)))
      [("\\emp","",["(adv-pp-adjoin)"])]) (result_te t)) tns_shapes
(* D459: `in great want of food' and its adnominal use, idm_prep's existential under In(x,y) *)
let in_want = makelexcat [(PP,Right);(WantN,Cat)]
    (function z -> Lambda (CF (E,TF), function pp -> Lambda (E, function x -> Conj (T (z,[x]), naiveapply pp x)))) [("want","want",["want"])]
  @ List.concat_map (fun c -> makelexcat [(WantN,Right);(c,Cat)]
    (function z -> Lambda (CF (E,TF), function n -> Lambda (E, function x -> Conj (naiveapply n x, T (z,[x]))))) [("great","Great",["great"])]) [IdmIn; WantN]
  @ makelexcat [(WantN,Right);(P,Cat)]
    (function z -> Lambda (CF (E,TF), function n -> Lambda (E, function x ->
       let y = gensingular 1 in Ex (V y, Conj (naiveapply n (V y), T (z,[x; V y])))))) [("in","In",["in"])]
let bz_d459 = adv_then_pp @ adv_pp_adjoin @ in_want
(* D489: `so great a N', `a N' with the degree phrase as the article's specifier; deg_attr's held state and D151's and D290's degrees *)
let so_a_n =
  let attributive sc = not (List.exists (fun (_, p, _) -> sc = Name p) Open_class.predicative_only_rows) in
  let held p d x = let s = V (genevent 1) in Conj (apply p x, Ex (s, Conj (T ("Holder", [s; x]), naiveapply d s))) in
  let a_ex _ = Lambda (CF (E,TF), function p -> Lambda (CF (S,TF), function d ->
    let x = V (gensingular 1) in
    Lambda (CF (E,TF), function q -> D (Some, x, held p d x, apply q x)))) in
  let a = [("a","",["a";"an"])] in
  List.concat_map (fun (w, rel) -> makelexcat [(AdjDeg,Right);(DegAP,Cat)]
    (function _ -> Lambda (E, function sc -> if attributive sc then Lambda (S, function s -> rel sc s) else Uncomposed)) [(w,"",[w])])
    [("so", so_rel); ("too", too_rel)]
  @ makelexcat [(N,Right);(DegAP,Right);(DP,Cat);(K,Minus)] a_ex a
  @ makelexcat [(N,Right);(DegAP,Right);(DPpivS,Cat);(QT,SMinus)] a_ex a
  @ makelexcat [(N,Right);(DegAP,Right);(NPred,Cat)]
      (function _ -> Lambda (CF (E,TF), function p -> Lambda (CF (S,TF), function d -> Lambda (E, function x -> held p d x)))) a

(* D491: `no' over an event noun owes NoOf, so neg_of_no negates a_ev's clause; an attributive adjective of the event itself; the plural is bare_pl's every-atom predicate over the located events *)
let ev_more =
  let no = [("no","",["no"])] and idp = function _ -> Lambda (CF (S,TF), function p -> p) in
  List.concat_map (fun n -> makelexcat [(n,Right);(DPpivI,Cat);(NoOf,SMinus)] idp no) [Nev; Nst]
  (* nouns of states that only an existential selects: under D234's definite they would be causing events, `the danger passed' *)
  @ makelexcat [(Nst,Cat)] (function z -> Lambda (S, function e -> T (z, [e]))) [("danger","danger",["danger"]); ("intention","intention",["intention"])]
  @ makelexcat [(Nst,Right);(DPpivI,Cat)] idp [("a","",["a";"an"])]
  @ List.concat_map (fun n -> makelexcat [(n,Right);(NP,MinusJoin);(NP,Join);(n,Cat)] (function z -> Lambda (S, function e -> T (z, [e])))
      ([("old","Old",["old"]);("new","New",["new"])] @ Open_class.adjective_rows)) [Nev; NevPl; Nst]
  @ makelexcat [(NevPl,Cat)] (function z -> Lambda (S, function e -> T (z, [e])))
      [("battle","battle",["battles"]); ("accident","accident",["accidents"]); ("collision","collision",["collisions"]);
       ("explosion","explosion",["explosions"]); ("storm","storm",["storms"])]
  @ makelexcat [(NevPl,Right);(DPpivIs,Cat)] idp [("\\emp","",["(bare-ev-pl)"])]
  @ makelexcat [(NevPl,Right);(DPpivIs,Cat);(NoOf,SMinus)] idp no
  @ makelexcat [(DPpivIs,Right);(SC,Cat)]
      (function _ -> Lambda (CF (S,TF), function p -> Lambda (PS, function ss -> Lambda (S, function s ->
         held_anchor ss s @@ Un (V "se", Impl (AtPlurPart (V "se", ss), naiveapply p (V "se")))))))
      [("\\emp","",["(sc-exist-pl)"])]
  (* `intention to V', intend's content on the noun's own state *)
  @ makelexcat [(ToC,Right);(Nst,Cat)]
      (function z -> Lambda (CF (E, CF (S, CF (S, TF))), function p -> Lambda (S, function r -> Conj (T (z, [r]), intention_content false p r))))
      [("intention","intention",["intention"])]

(* D492: `much beer', many_pl's existential over a mass noun; its threshold is the positive's standard on D293's quantity scale *)
let much_mass = makelexcat [(Nmass,Right);(DP,Cat);(K,Minus)]
  (function z -> Lambda (CF (E,TF), function p ->
     let x = V (gensingular 1) in
     Lambda (CF (E,TF), function q -> D (Some, x, Conj (apply p x, quite_rel (Name z) x), apply q x))))
  [("much","quantity",["much"])]

let ci_entries = so_a_n @ ev_more @ much_mass

(* D498: an event adverb after a frame adverb (`waited some days in vain'), adv_then_pp's head with AdvP in the PP's place *)
let adv_then_advp = List.concat_map (fun te ->
  makelexcat [(AdvP,Right);(AdvF,Right);(AdvFP,Cat)]
    (function _ -> Lambda (CF (S,TF), function m -> Lambda (CF (I,TF), function adv ->
       Lambda (te, function ee -> Lambda (S, function s -> Conj (naiveapply m s, locate_runtime adv ee))))))
    [("\\emp","",["(adv-advp)"])]
  @ makelexcat [(AdvP,Right);(AdvFP,Right);(AdvFP,Cat)]
      (function _ -> Lambda (CF (S,TF), function m -> Lambda (CF (te, CF (S,TF)), function r ->
         Lambda (te, function ee -> Lambda (S, function s -> Conj (naiveapply (naiveapply r ee) s, naiveapply m s))))))
      [("\\emp","",["(adv-pp-advp)"])]) [S; PS]
let bz_entries = bz_d456 @ bz_d457 @ cm_d502 @ cm_d503 @ appos_the @ bz_d458 @ bz_d459 @ adv_then_advp

(* D429: the tag before its quote, `said the wolf you relax': the speaker after the verb only (KObj2), as inv_tag's *)
let tag_first_p = nom_twins (List.concat_map (fun (lemma, form) ->
  makelexcat [(DP,Right);(KObj2,Pos);(QTagI,Cat)]
    (* an object pronoun after the verb is what was said, not a speaker: `the hare said this he ran' *)
    (function _ -> Lambda (E, function x ->
       if List.mem x [V "xit"; V "xhim"; V "xher"; V "xthis"] then Uncomposed else T (qtag_mark, [x; Name lemma])))
    [(lemma, lemma, [form])]) quote_tag_verbs)
(* quote_tag's LF, the speaker and verb read off the tag phrase's marker *)
let tag_first = List.concat_map (fun ev ->
  makelexcat [(VP,Right);(QTagI,Right);(ST,Cat)]
    (function _ -> let tt = V (geninterval 1) in
       Lambda (CF (ev, CF (S,TF)), function q -> Lambda (TF, function m ->
         (* the dedup key probes with Vcs (): a dummy speaker keeps the quote's readings apart there *)
         match (match m with T (mk, [x; Name l]) when mk = qtag_mark -> Stdlib.Option.Some (x, l) | Vcs () -> Stdlib.Option.Some (V "", "say") | _ -> Stdlib.Option.None) with
         | Stdlib.Option.Some (x, lemma) ->
           Lambda (S, function e1 -> Lambda (S, function e2 ->
             let w = V "w" and e = V (genevent 1) in
             let ee = if ev = PS then PV (genevent 1) else V (genevent 1) in
             Conj (Conj (Conj (T ("Agent",[e1;x]), T (lemma,[e2])), T ("cause",[Sing e1; e2])),
               Conj (Un (w, Impl (T ("Con",[e2;w]),
                       at_world (Ex (ee, Ex (e, Conj (naiveapply (naiveapply q ee) e, T ("Wld",[e;w]))))) w)),
                     Conj (Conj (T ("Tau",[e2;tt]), T ("Prec",[tt; Now])), in_world e2)))))
         | Stdlib.Option.None -> Uncomposed)))
    [("\\emp","",["(tag-first)"])]) [PS; S]

(* D430: an adverb before a to-infinitive, `promised amply to repay him': adv_adjoin_pre's site at ToC, on the infinitive's event *)
let adv_toc =
  List.concat_map (fun (c, ev) ->
    let t = CF (c, CF (ev, CF (S,TF))) in
    makelexcat [(ToC,Right);(AdvP,Right);(ToC,Cat)]
      (function _ -> Lambda (t, function q -> Lambda (CF (S,TF), function adv -> if much_adv adv then Uncomposed else
         Lambda (c, function x -> Lambda (ev, function ee -> Lambda (S, function e ->
           Conj (naiveapply (naiveapply (naiveapply q x) ee) e, naiveapply adv e)))))))
      [("\\emp","",["(adv-toc)"])])
    [(E, S); (E, PS); (PE, PS); (PE, S)]

(* D431: a perfect infinitive under ECM, `supposing all danger to have passed': to_ecm over the bare perfect, perf_rel against the infinitive's own topic time *)
let to_ecm_perf =
  List.concat_map (fun t ->
    let rec body ty p = match ty with
      | CF ((E | PE) as a, rest) -> Lambda (a, function x -> body rest (naiveapply p x))
      | CF (te, CF (S, TF)) -> let tt = V (geninterval 1) in
          Lambda (te, function ee -> Lambda (S, function e -> Conj (naiveapply (naiveapply p ee) e, perf_rel tt e)))
      | CF (te, TF) -> let tt = V (geninterval 1) in Lambda (te, function ss -> Conj (naiveapply p ss, perf_rel tt ss))
      | _ -> Uncomposed in
    makelexcat [(PerfP,Right);(INF,SPos);(ToF,Cat)] (function _ -> Lambda (t, function p -> body t p)) [("to","",["to"])])
    tns_shapes

(* D432: `had better p than q', must over p and not q: than over a controlled bare LvP, as to_ctrl is over its LvP *)
let than_vp = List.concat_map (fun (pro, other, sort) -> List.concat_map (fun t ->
  makelexcat ~herit:(pro_presup pro sort) [(LvP,Right);(INF,SPos);(PRO,SPos);(ThanB,Cat)]
    (function _ -> Lambda (t, function p -> Lambda (sort, function x -> ctrl_subst pro other x p))) [("than","",["than"])]) tns_shapes)
  [(V "xpro", PV "xxpro", E); (PV "xxpro", V "xpro", PE)]
(* q's controller is the agent of p's caused event, as begin_to's is; q's events close at wactual, which the binding modal rebinds to its world *)
let better_than =
  let ev_shapes = [CF (PS, CF (S,TF)); CF (S, CF (S,TF))] in
  List.concat_map (fun c1 -> List.concat_map (fun c2 ->
    let (a, ctl) = (match c1 with CF (PS, _) -> (PE, agents_of_pl) | _ -> (E, agent_of)) in
    let not_q q = (match c2 with
      | CF (te, CF (S, TF)) ->
          let ee2 = if te = PS then PV (genplurevent 1) else V (genevent 1) and e2 = V (genevent 1) in
          Neg (Ex (ee2, Ex (e2, Conj (naiveapply (naiveapply q ee2) e2, T ("Wld", [e2; world_actual])))))
      | _ -> Uncomposed) in
    makelexcat [(ThanB,Right);(BetP,Right);(BetPt,Cat)]
      (function _ -> Lambda (CF (a, c2), function q -> Lambda (c1, function p ->
         match c1 with
         | CF (te, CF (S, TF)) -> Lambda (te, function ee -> Lambda (S, function e ->
             Conj (naiveapply (naiveapply p ee) e, not_q (naiveapply q (ctl e)))))
         | _ -> Uncomposed)))
      [("\\emp","",["(better-than)"])]) ev_shapes) ev_shapes
let had_better_than = modal_entry ~inf:false ~bind:true ~force:true ~neg:false ~sel:BetPt ~cat:HadB [("must","",["had"])]

(* D433: a VP-final emphatic reflexive, `i will come myself': D352's contrast in pi; first and second person only, denoting the speaker or addressee as refl_indexical's do (D282) *)
let emph_pi y x = Conj (NonIdentity (y, x), T ("Periph", [y; x]))
let emph_vp_w =
  makelexcat ~presup:(function z -> emph_pi (V "xself") (V z)) [(EmphA,Cat)] (function z -> V z)
    [("myself","xspeaker",["myself"]); ("yourself","xaddressee",["yourself"])]
  @ makelexcat ~presup:(function z -> emph_pi (PV "xxself") (PV z)) [(EmphA,Cat)] (function z -> PV z)
    [("ourselves","xxspeakers",["ourselves"]); ("yourselves","xxaddressees",["yourselves"])]
(* a transitive verb without its object takes the reflexive as that object, so `i admired myself' keeps one reading *)
let refl_object_lemmas = List.map (fun (_, l, _) -> l) transitive_words
let emph_vp = List.concat_map (fun a ->
  makelexcat [(EmphA,Right);(VB,Right);(VB,Cat)]
    (function _ -> Lambda (a, function _ -> Lambda (CF (S,TF), function q ->
       let s0 = V "s_emph" in
       let body = naiveapply q s0 in
       let lemmas = let r = ref [] in ignore (map_bottom_up (fun e -> (match e with T (z, [v]) when v = s0 -> r := z :: !r | _ -> ()); e) body); !r in
       if not (has_patient s0 body) && List.exists (fun z -> List.mem z refl_object_lemmas) lemmas then Uncomposed else q)))
    [("\\emp","",["(emph-vp)"])]) [E; PE]

(* D435: `because while p, q': when_pre's meaning with the main clause's events left open, in a category only because_pre selects *)
let open_conj ev psi extra = match ev with
  | `Ev te -> Lambda (te, function ee -> Lambda (S, function e -> Conj (naiveapply (naiveapply psi ee) e, extra)))
  | `St te -> Lambda (te, function ss -> Conj (naiveapply psi ss, extra))
let open_shapes = [(CF (PS, CF (S,TF)), `Ev PS); (CF (S, CF (S,TF)), `Ev S); (CF (PS, TF), `St PS)]
let when_pre_open =
  List.concat_map (fun t1 -> List.concat_map (fun (t2, ev) ->
    makelexcat [(ST,Right);(AdvClO,Cat)]
      (function _ -> Lambda (t1, function phi -> Lambda (t2, function psi ->
         match tense_index phi, tense_index psi with
         | i_sub :: _, i_main :: _ -> open_conj ev psi (Conj (existential_closure_top phi, T ("SubInt", [i_main; i_sub])))
         | _ -> Uncomposed)))
      [("when","",["when";"while"])]) open_shapes) cond_shapes
let adv_front_open = List.concat_map (fun (t2, _) ->
  makelexcat ~herit:Defer [(ST,Right);(AdvClO,Right);(STw,Cat)] (function _ -> Lambda (t2, function psi -> psi))
    [("\\emp","",["(adv-front-open)"])]) open_shapes
let because_pre =
  List.concat_map (fun (t1, _) -> List.concat_map (fun t2 ->
    makelexcat [(STw,Right);(ST,Right);(ST,Cat)]
      (function _ -> Lambda (t1, function phi -> Lambda (t2, function psi ->
         close_k psi [] (fun psi_body e_main -> close_k phi [] (fun phi_body e_sub ->
           match e_main, e_sub with
           | [em], [es] -> Conj (Conj (psi_body, phi_body), T ("cause", [Sing es; em]))
           | _ -> Uncomposed)))))
      [("because","",["because"])]) event_cond_shapes) open_shapes

let bq_d429 = tag_first_p @ tag_first @ adv_toc @ to_ecm_perf @ than_vp @ better_than @ had_better_than @ emph_vp_w @ emph_vp
  @ when_pre_open @ adv_front_open @ because_pre

(* D449: `said to the lion i do not fear you': the to-phrase is the quote's addressee, voc_quote's meaning with prep_at's To *)
let to_quote_p = List.concat_map (fun d ->
  makelexcat [(DP,Right);(K,Pos);(ToQh,Cat)] (function _ -> Lambda (d, function y -> Lambda (S, function s -> T ("To", [s; y]))))
    [("to","",["to"])]) [E; PE]
  (* the preposition raises over its case-shifted object, as pp_raise *)
  @ makelexcat [(ToQh,CRight);(ToQ,Cat)] (function _ -> Vcs ()) [("\\emp","",["(to-quote-raise)"])]
let to_quote =
  List.concat_map (fun t ->
    makelexcat [(ST,Right);(ToQ,Right);(VocQ,Cat)]
      (function _ -> Lambda (t, function psi -> Lambda (CF (S,TF), function pp ->
         let p = root_would (existential_closure_top psi) in
         if not (mentions_actual p) then Uncomposed else
         Lambda (S, function s -> let w = V "w" in
           Conj (naiveapply pp s, Un (w, Impl (T ("Con", [s; w]), at_world p w)))))))
      [("\\emp","",["(to-quote)"])]) cond_shapes
(* an imperative or question after the to-phrase is mentioned, as D393's and D318's quotes are *)
let to_quote_mention = List.concat_map (fun c ->
  makelexcat [(c,RightQ);(ToQ,Right);(VocQ,Cat)]
    (function _ -> Lambda (E, function n -> Lambda (CF (S,TF), function pp ->
       Lambda (S, function s -> Conj (naiveapply pp s, T ("Utters", [s; n]))))))
    [("\\emp","",["(to-quote-mention)"])]) [QC; JusP]

(* D450: `take me returned the kite i am strong': the tag's own entries projecting QTS, a second clause under the same saying's Con *)
let tag_qts =
  let qts (e : Lxcn.t) = let (w, fs) = e.Lxcn.syntactic_cat in
    { e with Lxcn.syntactic_cat = (w, List.map (fun f -> if f = (ST,Cat) then (QTS,Cat) else f) fs) } in
  (* a DP quote is left out: `the fox replied the lion i am strong' would read `the fox' as the first quote *)
  (* nor a PP or AP quote: `after the hare said this he ran' would read `after the hare' as the first quote *)
  let not_dp (e : Lxcn.t) = not (List.exists (fun c -> List.mem (c,RightQ) (snd e.Lxcn.syntactic_cat)) [DP; PP; APred]) in
  List.map qts (quote_tag @ quote_formula_tag @ List.filter not_dp quote_mention_tag)
let tag_cont = List.concat_map (fun ev ->
  makelexcat [(VP,RightB);(QTS,RightB);(VocS,Cat)]
    (function _ -> Lambda (CF (ev, CF (S,TF)), function q -> Lambda (CF (S, CF (S,TF)), function tg ->
       Lambda (S, function e1 -> Lambda (S, function e2 ->
         let w = V "w" and e = V (genevent 1) in
         let ee = if ev = PS then PV (genevent 1) else V (genevent 1) in
         Conj (naiveapply (naiveapply tg e1) e2,
           Un (w, Impl (T ("Con",[e2;w]),
             at_world (Ex (ee, Ex (e, Conj (naiveapply (naiveapply q ee) e, T ("Wld",[e;w]))))) w))))))))
    [("\\emp","",["(tag-cont)"])]) [PS; S]

(* D451: two juxtaposed root clauses, each closed and the two conjoined; recognize admits only the split of the whole sentence *)
let asyndeton = List.concat_map (fun t2 -> List.concat_map (fun t1 ->
  makelexcat [(ST,RightB);(ST,RightB);(VocS,Cat)]
    (function _ -> Lambda (t2, function psi2 -> Lambda (t1, function psi1 ->
       Conj (existential_closure_top psi1, existential_closure_top psi2))))
    [("\\emp","",["(asyndeton)"])]) cond_shapes) cond_shapes
(* an imperative before a declarative, `pray spare me i am happy': the addressee's property conjoined with the closed clause *)
let asyndeton_imp = List.concat_map (fun t2 ->
  makelexcat [(ST,RightB);(JusP,RightB);(JusP,Cat)]
    (function _ -> Lambda (t2, function psi2 -> Lambda (CF (E,TF), function p ->
       Lambda (E, function x -> Conj (naiveapply p x, existential_closure_top psi2)))))
    [("\\emp","",["(asyndeton-imp)"])]) cond_shapes
(* an imperative or question as the second quote is mentioned, as D393's *)
let tag_cont_mention = List.concat_map (fun c ->
  makelexcat [(c,RightQ);(QTS,RightB);(VocS,Cat)]
    (function _ -> Lambda (E, function n -> Lambda (CF (S, CF (S,TF)), function tg ->
       Lambda (S, function e1 -> Lambda (S, function e2 -> Conj (naiveapply (naiveapply tg e1) e2, T ("Utters", [e2; n])))))))
    [("\\emp","",["(tag-cont-mention)"])]) [JusP; QC]
let bw_entries = to_quote_p @ to_quote @ to_quote_mention @ tag_qts @ tag_cont @ tag_cont_mention @ asyndeton @ asyndeton_imp

(* D468: the generic bare mass subject of a copular clause, quantifying at its case site, so a second generic can sit under `than' *)
let bare_mass_gen_nom = swap_feat (DP,Cat) (DPgm,Cat)
  (List.map (fun (e : Lxcn.t) -> let (w, fs) = e.Lxcn.syntactic_cat in
     { e with Lxcn.syntactic_cat = (w, List.filter_map (fun f ->
         if f = (QT,SMinus) then Stdlib.Option.none else if f = (K,Minus) then Stdlib.Option.some (KNom,Minus) else Stdlib.Option.some f) fs) })
     bare_mass_gen)
let holder_gm = swap_feat (DP,Right) (DPgm,Right) (holder_sg @ swap_feat (StatP,CRight) (StatPs,CRight) holder_sg)

(* D469: `more N than N' in object position: the one object is a sum whose N part outmeasures every N2 part it has, `patient' being single-valued *)
let more_n_than_n =
  makelexcat [(AmtN,Cat)] (function z -> Lambda (E, function x -> T (z,[x]))) [("hurt","hurt",["hurt"])]
  @ List.concat_map (fun c1 -> List.concat_map (fun c2 ->
      makelexcat [(c2,Right);(c1,Right);(MoreNN,Cat)]
        (function _ -> Lambda (CF (E,TF), function p2 -> Lambda (CF (E,TF), function p1 -> Lambda (CF (PE,TF), function q ->
           let u = genplural 1 and x = V (gensingular 1) and y = V (gensingular 1) and n1 = V (gendegree 1) and n2 = V (gendegree 1) in
           let amt p z n = Conj (Conj (naiveapply p z, AtPlurPart (z, PV u)), T ("Meas", [Name "quantity"; z; n])) in
           Ex (PV u, Conj (Ex (x, Ex (n1, Conj (amt p1 x n1, Un (y, Un (n2, Impl (amt p2 y n2, T ("DLess", [n2; n1]))))))),
             naiveapply q (PV u)))))))
        [("than","",["than"])]) [Nmass; AmtN]) [Nmass; AmtN]
  @ makelexcat [(MoreNN,Right);(DPsl,Cat);(KObj2,Minus)] (function _ -> Lambda (CF (CF (PE,TF),TF), function q -> q)) [("more","",["more"])]

(* D470: `save / build / buy DP DP', ditrans's shape with the first object the beneficiary, not the recipient; RFL for a reflexive one *)
let ben_ditrans = List.concat_map (fun (first, theme, (tr, tx)) ->
    makelexcat [(first,Right);(KObj,Pos);(theme,Right);(KObj2,Pos);(VB,Cat)]
      (function z -> Lambda (tr, function r -> Lambda (tx, function x ->
         Lambda (S, function s -> Conj (Conj (T (z,[s]), T ("patient",[s;x])), T ("Ben",[s;r]))))))
      (List.map (fun w -> (w, w, List.assoc w Open_class.transitives)) ["save"; "build"; "buy"]))
  (List.concat_map (fun f -> List.map (fun t -> (f, DP, t)) [(E,E); (E,PE); (PE,E); (PE,PE)]
     @ List.map (fun t -> (f, DPsl, t)) [(E,PE); (PE,PE)]) [DP; RFL])

(* D471: `take care that S': an action whose goal worlds (try's Pur) verify S; S itself is not entailed *)
let take_care_vb = makelexcat [(IdmCare,Right);(VB,Cat)]
  (function z -> Lambda (CF (W,TF), function q -> Lambda (S, function s -> let w = V "w" in
     Conj (T (z,[s]), Un (w, Impl (T ("Pur",[s;w]), naiveapply q w))))))
  [("take","take_care",take_forms)]
let take_care = makelexcat [(ThatP,Right);(IdmCare,Cat)] (function _ -> Lambda (CF (W,TF), function q -> q)) [("care","",["care"])]
  @ take_care_vb @ ing_of_att take_care_vb
(* D471: `feel AP': a held state whose own content worlds (Fel) have its holder in an A-state; A itself is not entailed *)
let feel_body p s x = let w = V "w" and s2 = V "s_fel" in
  Conj (T ("feel",[s]), Un (w, Impl (T ("Fel",[s;w]),
    Ex (s2, Conj (Conj (naiveapply p s2, T ("Holder",[s2;x])), T ("Wld",[s2;w]))))))
let feel_ap =
  let entry forms feats = makelexcat ([(APred,Right);(StatPv,Cat)] @ feats)
    (function _ -> Lambda (CF (S,TF), function p -> Lambda (PS, function ss -> Lambda (S, function s -> held_anchor ss s @@
       Un (V "se", Impl (AtPlurPart (V "se", ss), feel_body p (V "se") (holder_of (V "se"))))))))
    [("feel","feel",forms)] in
  entry ["feel"] [] @ entry ["feels"] [(SG3,SMinus)] @ entry ["felt"] [(PST,SMinus)] @ entry ["feel"] [(INF,SMinus)] @ entry ["felt"] [(PRF,SMinus)]
  @ makelexcat [(APred,Right);(IngN,Cat)]
      (function _ -> Lambda (CF (S,TF), function p -> Lambda (E, function x -> Lambda (S, function s ->
         Conj (feel_body p s x, T ("Holder",[s;x]))))))
      [("feeling","feel",["feeling"])]

(* D471: `very wearied': the participle's scale only, so plain `wearied' keeps its participle reading alone *)
let wearied_deg = makelexcat [(AdjDeg,Cat)] (function z -> Name z) [("wearied","Wearied",["wearied"])]

(* D472: `he is wise who VP' says of the pronoun only that it holds a present state: one Holder, no other argument, no other participant *)
let he_holds_only he body =
  let ok = ref true and held = ref false and now = ref false in
  ignore (map_bottom_up (fun e -> (match e with
    | T ("SubInt", [Now; _]) -> now := true
    | T ("Holder", [_; x]) -> if x = he then held := true else (match he with V _ -> ok := false | _ -> ())
    | T (("Tau" | "SubInt" | "Within" | "Prec" | "Wld" | "Meas" | "DLess" | "DLeq" | "DStnd" | "DDiff"), _) -> ()
    | AtPlurPart (_, x) when x = he -> held := true
    | T (_, [x]) when x <> he -> ()
    | T _ | D _ | Iota _ | PIota _ | Num _ -> ok := false
    | _ -> ()); e) body);
  !ok && !held && !now
(* D472: pro_rel's generic with the relative extraposed: the clause's own he/they is bound with the relative's gap *)
let he_who = List.concat_map (fun rcat -> List.concat_map (fun t ->
  makelexcat [(rcat,Right);(VP,Right);(VP,Cat)]
    (function _ -> Lambda (CF (E,TF), function rc -> Lambda (t, function psi ->
       let body = existential_closure_top psi in
       let person x = Conj (T ("person",[x]), naiveapply rc x) in
       if rcat = RC && he_holds_only (V "xhe") body then
         let x = V (gensingular 1) in D (Gen, x, person x, subst_var (V "xhe") x body)
       else if he_holds_only (PV "xxthey") body then
         let xx = PV (genplural 1) in
         D (Gen, xx, Un (V "x", Impl (AtPlurPart (V "x", xx), person (V "x"))), subst_var (PV "xxthey") xx body)
       else Uncomposed)))
    [("\\emp","",["(he-who)"])]) cond_shapes) [RC; RCpl]

let cc_entries = bare_mass_gen_nom @ holder_gm @ more_n_than_n @ ben_ditrans @ take_care @ feel_ap @ wearied_deg @ he_who
(* D501: the general reading of an `a N' subject in the present: D418's GEN over occasions, each with a member of the restrictor in it, under a null present tense of its own *)
(* `a' with the case KGen, checked only by agrs_gen, so no object, past clause or other determiner reaches the reading *)
let a_gen = List.map (fun (e : Lxcn.t) -> { e with Lxcn.morphology = infl ["a"; "an"] }) (swap_feat (K,Minus) (KGen,Minus) a_nostore)
let agrs_gen = makelexcat [(TPg,Right);(KGen,Pos);(VP,Cat)] (function _ -> Vcs ()) [("\\emp","",["(agrs-gen)"])]
(* the clause on occasion s: an event's runtime inside s's, a state's around it; `he' in the clause is the subject's own variable *)
let gen_inst ~stative p x s =
  let ss = V "s_gss" and e = V "s_gen" and i = V "i_gen" and j = V "i_gocc" in
  let body = subst_var (V "xhe") x (naiveapply (naiveapply (naiveapply p x) ss) e) in
  Ex (ss, Ex (e, Conj (body, Conj (T ("Wld", [e; world_actual]),
    Ex (i, Ex (j, Conj (T ("Tau", [e; i]), Conj (T ("Tau", [s; j]), if stative then T ("SubInt", [j; i]) else T ("Within", [i; j])))))))))
(* D506: `not' goes inside the generality and over the indefinite: on each occasion with an N in it, no N in it does the clause *)
(* D507: `will' ranges over the occasions after now, so each case's event is after now *)
let tpg_at ?(neg = false) ?(future = false) feats stative words =
  let t = CF (E, CF (S, CF (S,TF))) and tt = V (geninterval 1) in
  makelexcat (feats @ [(TPg,Cat)])
    (function _ -> Lambda (t, function p -> Lambda (gq_e, function q -> Lambda (PS, function h ->
       let n e = if neg then Neg e else e in
       (* the chart key applies a dummy quantifier, under which two clauses differing only in scope would merge: show it the scope *)
       let gen = (match naiveapply q (Lambda (E, function _ -> Top)) with
         | Vcs () -> n (gen_inst ~stative p (V "x") h)
         | _ ->
           let s = V "s_occ" and j = V "i_fut" in
           let rs = Conj (T ("Occ", [h; s]), in_occ q s) in
           let rs = if future then Conj (rs, Ex (j, Conj (T ("Tau", [s; j]), T ("Prec", [Now; j])))) else rs in
           Conj (Un (s, Impl (rs, n (case_scope q (gen_inst ~stative p) s))), Ex (s, rs))) in
       Conj (gen, Conj (deictic_pres true tt h, in_world h))))))
    words
let tns_gen = List.concat_map (fun (sel, agr, stative) -> tpg_at ([(sel,Right)] @ agr) stative [("\\emp","",["(tns-gen)"])])
    [(LvP, [(SG3,SPos)], false); (PassP, [], false); (SLvP, [], true); (SLvPv, [(SG3,SPos)], true)]
let tns_gen_neg =
  let at sel stative w = tpg_at ~neg:true [(sel,Right);(INF,SPos)] stative [(List.hd w,"",w)] in
  at LvP false ["doesn't";"does-not"] @ at NegD false ["does"] @ at SLvPv true ["doesn't";"does-not"] @ at NegDv true ["does"]
  @ makelexcat [(SLvP,CRight);(TAuxg,Cat)] (function _ -> Lambda (CF (E, CF (S, CF (S,TF))), function p -> p)) [("\\emp","",["(tns-gen-aux)"])]
  @ tpg_at ~neg:true [(TAuxg,CRight)] true [("not","",["not"])]
let tns_gen_fut = List.concat_map (fun (sel, stative) -> tpg_at ~future:true [(sel,Right);(INF,SPos)] stative [("will","",["will"])])
    [(LvP, false); (SLvP, true); (SLvPv, true)]
let cl_entries = a_gen @ agrs_gen @ tns_gen @ tns_gen_neg @ tns_gen_fut

(* D477: `seeing S' and the belief verbs' `thinking S', the that-clause participle with no `that'; not the communicative verbs, whose bare clause after a participle stays out *)
let ing_cp_bare =
  let see = [("see",["seeing"])] in
  ing_of_att (attitude_bare_at "Epi" (see @ epistemic_bare) @ attitude_bare_closed_at "Epi" (see @ epistemic_bare)
              @ attitude_bare_at "Dox" doxastic_bare @ attitude_bare_closed_at "Dox" doxastic_bare)

(* D478: an AdvCl before a TP conjunct, adv_medial's pass-through; under a subject abstracted over both conjuncts the AdvCl applies inside the abstraction *)
let sc_tp = List.concat_map (fun (c, t2) ->
    makelexcat ~herit:Defer [(c,Right);(AdvCl,Right);(TPsc,Cat)] (function _ -> Lambda (t2, function psi -> psi)) [("\\emp","",["(sc-tp)"])]
    (* read_type sorts an AdvCl that needs a topic time as <t2,EMPTY>, since its dummy clause has none *)
    @ List.concat_map (fun sg -> List.concat_map (fun res -> makelexcat [(c,Right);(AdvCl,Right);(TPsc,Cat)]
        (function _ -> Lambda (CF (sg, t2), function psi -> Lambda (CF (t2,res), function adv ->
           Lambda (sg, function x -> let p = naiveapply psi x in
             (* the chart key applies a dummy AdvCl, so p must show through it or its readings collapse *)
             match naiveapply adv p with Vcs () -> Conj (existential_closure_top p, Top) | r -> r))))
        [("\\emp","",["(sc-tp)"])]) [TF; EMPTY]) [E; PE])
  ((NegP, TF) :: List.map (fun t -> (TP, t)) event_cond_shapes)
(* D478: a participle before a TP conjunct, on the conjunct's patient or holder; an active conjunct has it at VB already, so its agent is refused *)
let ing_tp = List.concat_map (fun ev -> List.concat_map (fun lead ->
    let core = CF (ev, CF (S,TF)) in
    let subject psi ee s = surface_subject ee s (naiveapply (naiveapply psi ee) s) in
    (* tested before the events close, since a refusal under the closing binders would not be seen *)
    let active psi = let ee = (if ev = PS then PV "ss_itchk" else V "s_itchk1") and s = V "s_itchk2" in
      naiveapply (naiveapply psi ee) s <> Vcs () && (match subject psi ee s with Iota (_, Ex (V "s_ctl", _)) -> true | _ -> false) in
    let add psi pt = close_in_world world_actual (Lambda (ev, function ee -> Lambda (S, function s ->
      Conj (naiveapply (naiveapply psi ee) s, Ex (V "s_ing", naiveapply (naiveapply pt (subject psi ee s)) (V "s_ing")))))) in
    makelexcat [(TP,Right);(IngN,Right);(TPsc,Cat)]
      (function _ -> match lead with
         | [] -> Lambda (core, function psi -> if active psi then Uncomposed else Lambda (CF (E, CF (S,TF)), function pt -> add psi pt))
         | a :: _ -> Lambda (CF (a, core), function psi ->
             if active (naiveapply psi (if a = PE then PV "xx_itchk" else V "x_itchk")) then Uncomposed else
             Lambda (CF (E, CF (S,TF)), function pt -> Lambda (a, function x -> add (naiveapply psi x) pt))))
      [("\\emp","",["(ing-tp)"])]) [[]; [E]; [PE]]) [PS; S]
(* D478: and_tp_atb and and_tp_neg with the closed TPsc on the right *)
let and_tp_sc =
  let c q = close_in_world world_actual q in
  let mk l tr tl sem = makelexcat [(TPsc,RightO);(l,RightATB);(TPco,Cat)]
      (function _ -> Lambda (tr, function phi -> Lambda (tl, function psi -> sem psi phi))) [("and","",["and";"but"])] in
  List.concat_map (fun (l, t) -> mk l TF t (fun psi phi -> Conj (c psi, phi))
    @ List.concat_map (fun sg -> mk l (CF (sg, TF)) (CF (sg, t)) (fun psi phi ->
        Lambda (sg, function x -> Conj (c (naiveapply psi x), naiveapply phi x)))) [E; PE])
    ((NegP, TF) :: List.map (fun t -> (TP, t)) clause_shapes_headable)

(* D479: `being' + plural noun, be_nominal_pl's distributive predication: each member of the controller holds a state and falls under the noun *)
let being_nominal_pl = makelexcat [(Npl,Right);(IngNpl,Cat)]
  (function _ -> Lambda (CF (E,TF), function p -> Lambda (PE, function xx -> let x = V (gensingular 1) in
     Un (x, Impl (AtPlurPart (x, xx), Ex (V "s_ing", Conj (T ("Holder", [V "s_ing"; x]), naiveapply p x)))))))
  [("being","",["being"])]
(* D479: its sites: the plural noun, before or after a VP whose Voice is plural (ATTP, owed or already there), and fronted *)
let ing_pl_sites =
  let pt_ty = CF (PE,TF) in
  let vb = fun q pt -> Lambda (S, function s -> Conj (naiveapply q s, naiveapply pt (agents_of_pl s))) in
  makelexcat [(IngNpl,Right);(Npl,Right);(Npl,Cat)]
    (function _ -> Lambda (pt_ty, function pt -> Lambda (CF (E,TF), function n -> Lambda (E, function x -> Conj (naiveapply n x, naiveapply pt (Sing x))))))
    [("\\emp","",["(ing-pl-adjoin)"])]
  @ List.concat_map (fun chk ->
      makelexcat ([(VB,Right)] @ chk @ [(IngNpl,Right);(VB,Cat);(ATTP,SMinus)])
        (function _ -> Lambda (CF (S,TF), function q -> Lambda (pt_ty, function pt -> vb q pt))) [("\\emp","",["(ing-pl-pre)"])]
      @ (if chk = [] then makelexcat [(IngNpl,Right);(VB,Right);(VB,Cat);(ATTP,SMinus)]
          (function _ -> Lambda (pt_ty, function pt -> Lambda (CF (S,TF), function q -> vb q pt))) [("\\emp","",["(ing-pl-post)"])]
         else [])) [[]; [(ATTP,SPos)]]
  @ makelexcat [(ST,Right);(IngNpl,Right);(ST,Cat)]
    (function _ -> Lambda (CF (PS, CF (S,TF)), function psi -> Lambda (pt_ty, function pt ->
       Lambda (PS, function ee -> Lambda (S, function s ->
         let body = naiveapply (naiveapply psi ee) s in
         let xx = (match surface_subject ee s body with Iota (_, Ex (V "s_ctl", _)) -> agents_of_pl s | x -> x) in
         Conj (body, naiveapply pt xx))))))
    [("\\emp","",["(ing-pl-front)"])]
(* D479: `having become AP', become_pred's Inch on the participle's own state; `becoming AP' is D454's *)
let become_ing = List.concat_map (fun (cat, w) -> makelexcat [(APred,Right);(cat,Cat)]
  (function _ -> Lambda (CF (S,TF), function p -> Lambda (E, function x -> Lambda (S, function s ->
     Conj (Conj (T ("Inch", [s]), naiveapply p s), T ("Holder", [s; x]))))))
  [("become","",[w])]) [(PrfN, "become")]

(* D480: the fronted concessive, though_clause's conjunction as an AdvCl *)
let though_pre = List.concat_map (fun t1 -> List.concat_map (fun t2 ->
  makelexcat [(ST,Right);(AdvCl,Cat)]
    (function _ -> Lambda (t1, function phi -> Lambda (t2, function psi ->
       Conj (existential_closure_top psi, existential_closure_top phi))))
    [("though","",["though";"although"])]) cond_shapes) cond_shapes
(* D480: reduced `when' + participle, while_w's entry; and `when' / `while' + adjective, being_pred's holder; a PP, early and late are refused, and next and first, which are adverbs after `when' *)
let when_w = makelexcat [(IngN,Right);(IngW,Cat)] (function _ -> Lambda (CF (E, CF (S,TF)), function p -> p)) [("when","",["when"])]
  @ makelexcat [(APred,Right);(IngW,Cat)]
    (function _ -> Lambda (CF (S,TF), function p ->
       let lf = (try readableLF (naiveapply p (V "s_whc")) with _ -> "(s_whc,") in
       if refused_dep "s_whc" lf || mentions "Next(" lf || mentions "First(" lf then Uncomposed else
       Lambda (E, function x -> Lambda (S, function s -> Conj (naiveapply p s, T ("Holder", [s; x]))))))
    [("when","",["when";"while"])]
let ce_entries = ing_cp_bare @ sc_tp @ ing_tp @ and_tp_sc @ being_nominal_pl @ ing_pl_sites @ become_ing @ though_pre @ when_w


(* D473: a frame adverb between the copula and its complement, `was once greatly agitated': cop_pp's head, dating the tense-located state *)
let cop_frame = List.concat_map (fun c -> makelexcat [(c,CRight);(AdvF,Right);(c,Cat)]
  (function _ -> Lambda (CF (PS, CF (S,TF)), function q -> Lambda (CF (I,TF), function adv ->
     Lambda (PS, function ss -> Lambda (S, function s -> Conj (naiveapply (naiveapply q ss) s, locate_runtime adv s))))))
  [("\\emp","",["(cop-frame)"])]) [StatP; StatPs; StatPpl; StatPsl; StatPsls; StatPslpl]
(* D473: a PP between an overt modal and its verb, `shall with less scruple take': LvPw only the modals' twins select, so no PP precedes a verb without one *)
let aux_pp = List.concat_map (fun t ->
    makelexcat [(LvP,Right);(PP,Right);(LvPw,Cat)]
      (function _ -> Lambda (t, function q -> Lambda (CF (S,TF), function pp -> event_conj_at t pp q)))
      [("\\emp","",["(aux-pp)"])]
    @ makelexcat [(LvPw,Right);(AdvF,Right);(LvPw,Cat)]
      (function _ -> Lambda (t, function q -> Lambda (CF (I,TF), function adv -> frame_at t adv q)))
      [("\\emp","",["(aux-pp-frame)"])]) tns_shapes
  (* ModPw and not ModP: only the declarative tense heads below take it, so no question raises the modal and strands the PP after the subject *)
  @ List.filter_map (fun (e : Lxcn.t) -> match e.Lxcn.syntactic_cat with
      | (w, (LvP,Right) :: r) -> Stdlib.Option.some { e with Lxcn.syntactic_cat =
          (w, (LvPw,Right) :: List.map (fun f -> if f = (ModP,Cat) || f = (ModPPI,Cat) then (ModPw,Cat) else f) r) }
      | _ -> Stdlib.Option.none) (tns_fut @ tns_shall @ modal_nec @ modal_poss @ modal_might @ modal_cannot)
  @ swap_feat (ModP,Right) (ModPw,Right) (tns_pres_mod @ tns_past_mod)
(* D473: `less scruple', a quantity below D146's contextual degree, on the scale `more N than N' measures *)
let less_mass = makelexcat [(Nmass,Right);(DP,Cat);(K,Minus)]
  (function _ -> Lambda (CF (E,TF), function p -> Lambda (CF (E,TF), function q ->
     let x = gensingular 1 and n1 = V (gendegree 1) in
     Ex (V x, Conj (Conj (apply p (V x), Ex (n1, Conj (T ("Meas", [Name "quantity"; V x; n1]), T ("DLess", [n1; n_ctx])))), apply q (V x))))))
  [("less","",["less"])]
let cd_d473 = cop_frame @ aux_pp @ less_mass

(* D474: `exhibited one by one the spots' and `killed quickly the old lamb', transvp_hnps's shape with the adverb's post-verbal meaning *)
let adv_before_obj =
  let shapes cat mk = List.concat_map (fun (ty, lic) ->
    let es = makelexcat ([(cat,Right);(DP,Right);(KObj,Pos);(VB,Cat)] @ lic) (mk ty) transitive_words in
    if lic = [] then es else es @ to_dpsl es) [(E, []); (PE, [(TRN,SMinus)])] in
  let body z s x = Conj (T (z,[s]), T ("patient",[s; x])) in
  shapes OboP (fun ty z -> Lambda (E, function _ -> Lambda (ty, function x -> Lambda (S, function s ->
    let b = body z s x in Conj (b, obo_rel s b)))))
  @ shapes AdvP (fun ty z -> Lambda (CF (S,TF), function adv -> if much_adv adv then Uncomposed else
      Lambda (ty, function x -> Lambda (S, function s -> Conj (body z s x, naiveapply adv s)))))
let cd_d474 = adv_before_obj

(* D475: `hard pressed': hard only on a passive participle, the conjunct `greatly' adds at each of its two sites *)
let hard_psv =
  List.concat_map (fun t -> let ct = CF (E, t) in makelexcat [(PassV,Right);(PassV,Cat)]
    (function z -> Lambda (ct, function q -> manner_at ct (Lambda (S, function e -> T (z,[e]))) q)) [("hard","hard",["hard"])]) pass_shapes
  @ makelexcat [(IngN,Right);(IngN,Cat)]
      (function z -> Lambda (CF (E, CF (S,TF)), function p ->
         let g = (try readableLF (naiveapply (naiveapply p (V "x_hard")) (V "s_hard")) with _ -> "") in
         if ing_negated p || not (mentions "patient(s_hard,x_hard)" g) then Uncomposed else
         Lambda (E, function x -> Lambda (S, function s -> Conj (naiveapply (naiveapply p x) s, T (z,[s]))))))
      [("hard","hard",["hard"])]
(* D475: verbal `a little', a degree on much_v's amount scale below the standard `much' exceeds *)
let a_little_v = makelexcat [(LitW,Cat)] (function z -> Name z) [("little","little",["little"])]
  @ makelexcat [(LitW,Right);(AdvP,Cat)]
      (function _ -> Lambda (E, function _ -> Lambda (S, function e -> let n1 = V (gendegree 1) in
         Conj (Ex (n1, Conj (T ("Meas", [Name "Much"; e; n1]), T ("DLess", [n1; n_much]))), T ("DStnd", [Name "Much"; n_much])))))
      [("a","",["a"])]
(* D475: `a few days afterwards', afterwards's relation; the measure is discarded, as after_while discards its length *)
let measure_after =
  let rel = List.assoc "afterwards" temporal_adverbs and itf = CF (I,TF) in
  let keep c c' w = makelexcat [(c,Right);(c',Cat)] (function _ -> Lambda (itf, function p -> p)) [(w,"",[w])] in
  keep TmpNpl MsrF "few" @ keep MsrF MsrT "a"
  @ List.concat_map (keep TmpNpl MsrT) ["two";"three";"four";"five";"six";"seven";"eight";"nine";"ten";"some";"several";"many"]
  @ List.concat_map (keep TmpN MsrT) ["a";"an";"one"]
  @ makelexcat [(AftW,Cat)] (function z -> Name z) [("afterwards","afterwards",["afterwards"]); ("later","later",["later"])]
  @ makelexcat [(AftW,Right);(MsrT,Right);(AdvF,Cat)]
      (function _ -> Lambda (E, function _ -> Lambda (itf, function _ -> Lambda (I, rel)))) [("\\emp","",["(msr-after)"])]
  @ List.concat_map (fun w -> List.concat_map (fun ev ->
      makelexcat [(ST,Right);(MsrT,Right);(ST,Cat)]
        (function _ -> Lambda (CF (ev, CF (S, TF)), function psi -> Lambda (itf, function _ ->
           Lambda (ev, function ee -> Lambda (S, function s ->
             Conj (naiveapply (naiveapply psi ee) s, locate_runtime (Lambda (I, rel)) ee)))))) [(w,"",[w])]) [PS; S]
    @ makelexcat [(ST,Right);(MsrT,Right);(ST,Cat)]
        (function _ -> Lambda (TF, function phi -> Lambda (itf, function _ -> front_closed rel phi))) [(w,"",[w])]) ["afterwards";"later"]
let cd_d475 = hard_psv @ a_little_v @ measure_after

(* D476: `unable after a long chase to V': the adjective rises past the PP, which holds of its state; ApToP keeps the raise from applying without one *)
let ap_to_pp = makelexcat [(ApTo,CRight);(PP,Right);(ApToP,Cat)]
    (function _ -> Lambda (CF (S,TF), function p -> Lambda (CF (S,TF), function pp -> Lambda (S, function s -> Conj (naiveapply p s, naiveapply pp s)))))
    [("\\emp","",["(ap-to-pp)"])]
  @ List.concat_map (fun c -> makelexcat [(ApToP,CRight);(c,Cat)] (function _ -> Lambda (CF (S,TF), function p -> p))
      [("\\emp","",["(ap-to-pp-raise)"])]) [APred; ApTo]
let cd_entries = cd_d473 @ cd_d474 @ cd_d475 @ ap_to_pp

(* D485: the count noun `a beauty', a beautiful one, beside the mass noun's packaged portion *)
let beauty_n = makelexcat [(N,Cat)] (function z -> Lambda (E, function x -> T (z,[x]))) [("beauty","beautiful_one",["beauty"])]
(* D485: `enemies to each other': the adnominal `to' with the reciprocal over the plurality's own members, as prep_n and each_other have them *)
let npl_recip = makelexcat [(OtherR,Right);(RecN,Cat)] (function _ -> Lambda (E, function x -> x)) [("each","each",["each"])]
  @ makelexcat [(AnotherR,Right);(RecN,Cat)] (function _ -> Lambda (E, function x -> x)) [("one","one",["one"])]
  @ makelexcat [(RecN,Right);(Npl,Right);(NplRec,Cat)]
    (function z -> Lambda (E, function _ -> Lambda (CF (E,TF), function n -> Lambda (PE, function xx ->
       Conj (Un (V "x", Impl (AtPlurPart (V "x", xx), naiveapply n (V "x"))), RECIP (xx, Name z)))))) [("to","To",["to"])]
(* D485: `two men enemies to each other', appos_a_ex over a plural existential anchor *)
let appos_npl_rec = makelexcat [(NplRec,Right);(DP,RightO);(K,Pos);(DP,Cat);(K,Minus)]
  (function _ -> Lambda (CF (PE,TF), function n -> Lambda (CF (CF (PE,TF),TF), function g ->
     match naiveapply g (Lambda (PE, function xx -> T ("appos_chk", [xx]))) with
     | Num _ | Ex _ -> Lambda (CF (PE,TF), function q -> naiveapply g (Lambda (PE, function xx -> Conj (naiveapply n xx, naiveapply q xx))))
     | Vcs () -> Lambda (CF (PE,TF), function _ -> naiveapply n (PV "xx_akey"))
     | _ -> Uncomposed))) [("\\emp","",["(appos-npl)"])]
(* D486: `a hunter very bold', `not very bold': a degree word's AP, or `not' over an AP, as D314's ApNh; a bare adjective stays out *)
let deg_aph = List.concat_map (fun (w, rel) -> makelexcat [(AdjDeg,Right);(ApNh,Cat)]
    (function _ -> Lambda (E, function sc -> Lambda (E, function x -> Lambda (S, function s -> Conj (rel sc s, T ("Holder", [s; x]))))))
    [(w,"",[w])]) [("very", very_rel); ("so", so_rel); ("quite", quite_rel); ("too", too_rel)]
(* the AP's state is closed inside the negation, as not_ing closes the participle's event *)
let not_aph =
  let neg p = Lambda (E, function x -> Lambda (S, function _ -> let s2 = V (genevent 1) in Neg (Ex (s2, p x s2)))) in
  makelexcat [(ApNh,Right);(ApNh,Cat)]
    (function _ -> Lambda (CF (E, CF (S,TF)), function pt -> if ing_negated pt then Uncomposed else
       neg (fun x s2 -> naiveapply (naiveapply pt x) s2))) [("not","",["not"])]
  @ makelexcat [(AdjDeg,Right);(ApNh,Cat)]
    (function _ -> Lambda (E, function sc -> match sc with
       | Name z -> neg (fun x s2 -> Conj (T (z, [s2]), T ("Holder", [s2; x]))) | _ -> Uncomposed)) [("not","",["not"])]
(* D486: `ready to V', afraid_to's shape with To for Of: the event is in some world, so nothing says it happened *)
let ready_to_at cat = makelexcat [(ToC,Right);(cat,Cat)]
  (function z -> Lambda (CF (E, CF (S, CF (S, TF))), function p -> Lambda (S, function s ->
     let w = V "w_rdy" and ee2 = V (genevent 1) and e2 = V "s_rdy" in
     Conj (T (z, [s]), Ex (w, Ex (ee2, Ex (e2, Conj (Conj (naiveapply (naiveapply (naiveapply p (holder_of s)) ee2) e2,
       T ("Wld", [e2; w])), T ("To", [s; e2])))))))))
  [("ready","Ready",["ready"])]
let cg_d486 = deg_aph @ not_aph @ ready_to_at APred @ ready_to_at ApTo

(* D488: `we lions', `you men': the pronoun's term at issue, the noun of each member in pi, as you_rel has the relative *)
let pron_n = List.concat_map (fun (k, v, w) ->
    makelexcat ~presup:(function _ -> Lambda (CF (E,TF), function n -> Un (V "x", Impl (AtPlurPart (V "x", PV v), naiveapply n (V "x")))))
      [(Npl,Right);(DP,Cat);(k,Minus)] (function _ -> Lambda (CF (E,TF), function _ -> PV v)) [(w,"",[w])])
  [(KNom, "xxspeakers", "we"); (K, "xxspeakers", "us"); (K, "xxaddressees", "you")]
let cg_d488 = pron_n

(* D511: `give them some water to drink', `he had nothing to eat': an infinitive over its subject x and its missing object y, the verb supplying both *)
let gap_op = makelexcat [(DP,Cat);(KObj,Minus);(WHg,Minus)] (function _ -> V "xgap") [("\\emp","",["(gap-op)"])]
let to_gap = List.concat_map (fun (pro, other, sort, ev) ->
    makelexcat ~herit:(pro_presup pro sort) [(LvP,Right);(WHg,Pos);(INF,SPos);(PRO,SPos);(ToCG,Cat);(OCT,Minus)]
      (function _ -> Lambda (CF (ev, CF (S,TF)), function p -> Lambda (sort, function x -> Lambda (E, function y ->
         ctrl_subst pro other x (under_lambdas (subst_var (V "xgap") y) p)))))
      [("to","",["to"])])
  [(V "xpro", PV "xxpro", E, S); (PV "xxpro", V "xpro", PE, PS)]
let gap_property pl = CF ((if pl then PE else E), CF (E, CF ((if pl then PS else S), CF (S,TF))))
(* each member of a plural theme is the object of its own event, as in a relative on a plural noun *)
let gap_event pl p x y rel =
  let ee = (if pl then PV "ss_gap1" else V "s_gap1") and e = V "s_gap2" in
  let at y = Ex (ee, Ex (e, Conj (naiveapply (naiveapply (naiveapply (naiveapply p x) y) ee) e, rel e))) in
  if (try read_type y = PE with _ -> false) then Un (V "x_gap", Impl (AtPlurPart (V "x_gap", y), at (V "x_gap"))) else at y
let gap_pi y api = if not (pro_mentions (V "xgap") api) then api else
  match (try read_type y with _ -> TF) with E -> under_lambdas (subst_var (V "xgap") y) api | _ -> Uncomposed
let gap_give_words = give_word :: List.filter (fun (w, _, _) -> w <> "hire") oc_theme_words
let gap_give_pi pl r y = match oc_controller_presup pl with
  | Stage f -> (match f r with Filter g -> Filter (fun a api -> gap_pi y (g a api)) | h -> h) | h -> h
let gap_give_sem pl ty z = Lambda ((if pl then PE else E), function r -> Lambda (ty, function y -> Lambda (gap_property pl, function p -> Lambda (S, function s ->
  let w = V "w" in
  Conj (Conj (Conj (T (z,[s]), T ("patient",[s;y])), T ("To",[s;r])),
    Un (w, Impl (T ("Pur",[s;w]), gap_event pl p r y (fun e -> T ("Wld",[e;w])))))))))
let gap_give = List.concat_map (fun (pl, ty) ->
    let es = makelexcat ~herit:(Stage (fun r -> Stage (fun y -> gap_give_pi pl r y)))
      [(DP,Right);(KObj,Pos);(DP,Right);(KObj2,Pos);(ToCG,Right);(OCT,Pos);(VB,Cat)] (gap_give_sem pl ty) gap_give_words in
    (* the theme, the second DP, as an existential bare noun *)
    es @ List.map (fun (e : Lxcn.t) -> let (w, fs) = e.Lxcn.syntactic_cat in
      { e with Lxcn.syntactic_cat = (w, List.mapi (fun i f -> if i = 2 then (DPsl,Right) else f) fs) }) es)
  [(false, E); (false, PE); (true, E); (true, PE)]
(* `gave some water to them to drink', oc_theme's order with the goal inside the middle phrase as the drinker *)
let gap_give_to = List.concat_map (fun (pl, ty) ->
    let es = makelexcat ~herit:(Stage (fun r -> Stage (fun y -> gap_give_pi pl r y)))
      [(MidG,Right);(DP,Right);(KObj,Pos);(OCT,Pos);(ToCG,Right);(OCT,Pos);(VB,Cat)] (gap_give_sem pl ty) gap_give_words in
    es @ to_dpsl es)
  [(false, E); (false, PE); (true, E); (true, PE)]
  @ List.concat_map (fun ty -> makelexcat [(DP,Right);(KObj,Pos);(MidG,Cat);(OCT,Minus)] (function _ -> Lambda (ty, function y -> y)) [("to","",["to"])]) [E; PE; CF (CF (E,TF),TF)]
  (* `to a lion': the quantified goal taken whole, as mid_o's is *)
  @ List.concat_map (fun ty ->
    let es = makelexcat [(MidG,Right);(DP,Right);(KObj,Pos);(OCT,Pos);(ToCG,Right);(OCT,Pos);(VB,Cat)]
      (function z -> Lambda (CF (CF (E,TF),TF), function q -> Lambda (ty, function y -> Lambda (gap_property false, function p -> Lambda (S, function s ->
         naiveapply q (Lambda (E, function r -> naiveapply (naiveapply (naiveapply (naiveapply (gap_give_sem false ty z) r) y) p) s))))))) gap_give_words in
    es @ to_dpsl es) [E; PE]
(* the subject is the one who may eat: ready_to's world, To the having *)
let gap_have = List.concat_map (fun ty ->
    let es = makelexcat ~herit:(Stage (fun y -> Filter (fun _ api -> gap_pi y api)))
      [(DP,Right);(KObj,Pos);(ToCG,Right);(OCT,Pos);(VB,Cat)]
      (function z -> Lambda (ty, function y -> Lambda (gap_property false, function p -> Lambda (S, function s ->
         let w = V "w_gap" in
         Conj (Conj (T (z,[s]), T ("patient",[s;y])),
           Ex (w, gap_event false p (agent_of s) y (fun e -> Conj (T ("Wld",[e;w]), T ("To",[s;e])))))))))
      (List.filter (fun (z, _, _) -> z = "have" || z = "find") transitive_words) in
    es @ to_dpsl es) [E; PE]
let cg_d511 = gap_op @ to_gap @ gap_give @ gap_give_to @ gap_have
let cg_entries = cg_d511 @ beauty_n @ npl_recip @ appos_npl_rec @ cg_d486 @ cg_d488

let english_lexicon = split_pres3sg (split_infinitive (split_perfect (split_past (split_participles (
  (* The number-blind `n' is dropped from the surface path; matched on morphology and features, never on expression, which holds a closure *)
  let is_number_blind_noun (e : Lxcn.t) =
    snd e.Lxcn.syntactic_cat = [(N,Cat)]
    && not (List.exists (fun (x : Lxcn.t) ->
              x.Lxcn.morphology = e.Lxcn.morphology
              && x.Lxcn.syntactic_cat = e.Lxcn.syntactic_cat) n_sg) in
  (* Storing quantifiers and the quantificational `the' are dropped from the surface path, where nothing checks (Q,SMinus); lexicon keeps them for the annotated path *)
  let is_storing_quantifier (e : Lxcn.t) =
    List.exists (fun f -> f = (Q,SMinus)) (snd e.Lxcn.syntactic_cat) in
  let is_quantificational_the (e : Lxcn.t) =
    Inflection.mem "the" e.Lxcn.morphology
    && List.exists (fun f -> f = (Q,SMinus)) (snd e.Lxcn.syntactic_cat) in
  List.filter (fun (e : Lxcn.t) ->
    snd e.Lxcn.syntactic_cat <> g0_voice_features && not (is_number_blind_noun e)
    && not (is_storing_quantifier e)
    (* the legacy null determiner: on the surface path it only gave every DP slot a silent `right' *)
    && not (Inflection.mem "(combright)" e.Lxcn.morphology)
    (* the annotated path's AgrO: on the surface path it made a bare verb a subjectless, tenseless clause (D107) *)
    && not (Inflection.mem "(agro)" e.Lxcn.morphology)
    (* The LvP-taking `agrs' is the annotated path's; the surface path uses `agrs_t' *)
    && snd e.Lxcn.syntactic_cat <> [(LvP,Right);(K,Pos);(VP,Cat)]) lexicon
  @ voice_hm @ voice_cause @ vstar_hm @ vstar_w_hm @ agentive_dpsl @ the_ref_pl @ caus @ numeral @ prep_v @ prep_pred @ prep_pred_pl @ apred_raise @ pp_raise
  @ pp_adjoin @ adv_manner @ adv_listed @ adv_temporal @ frame_adjoin @ manner_voice @ adv_particle @ adv_adjoin @ adv_state @ adv_adjoin_ap @ adv_adjoin_ap_pre @ cop_pp @ part_adjoin @ adv_adjoin_pre @ every_nostore @ every_qtop @ q_top @ bare_pl @ bare_pl_gen @ numeral_adn @ the_ref_pl_num @ a_nostore @ of_part @ one_part @ some_nostore @ some_pl @ many_pl @ few_pl @ few_adn @ a_few @ both_dist @ other_adj @ another_d @ recip_two @ the_other @ same_adj @ such_a @ just_now @ just_as @ just_adj @ just_pp @ enough_n @ nor_clause @ any_npi @ any_d @ ever_adv @ npi_min @ without_npi @ prt_pre @ prt_post_w @ prt_post @ even_dp @ emph_refl @ appos_a @ you_rel @ be_pred_rel @ holder_sg_rel @ tns_pres_stat_rel @ too_deg @ yet_front @ even_w @ even_sub @ sub_w @ as_soon_as @ now_that @ so_that @ and_w @ and_prt @ and_so @ much_q @ too_much @ no_sg @ no_pl @ no_obj @ no_obj_pl @ only_dp @ only_dp_qt @ only_dp_pl @ alone_foc @ only_post @ n_sg @ n_pl @ adj_pl @ adj_mass @ bl_d413 @ bl_d414 @ bl_d415 @ bl_d416 @ bs_d439 @ bs_d440 @ bs_d441
  @ prep_n @ prep_n_pl @ pp_adjoin_n @ pp_adjoin_npl @ pp_adjoin_nmass @ proper_name
  @ group_atom_name @ group_atom_name_g @ the_inst_g @ voice_const @ voice_std @ voice_std_dp @ voice_dec @ proper_name_rh @ voice_hab @ usually @ from_time_to_time @ ftt_ing @ tmp_names @ tmp_stative @ sign_inst @ sign_basic @ fire_inst @ fire_basic @ reject_inst @ deny_inst @ decide_inst @ decide_inst_pl @ n_inst @ the_inst @ n_inst_pl @ the_inst_pl @ the_inst_dist @ inst_nouns
  @ comp_that @ whether_c @ attitude_q @ attitude_q_pl @ do_support @ never_pl @ never_sg @ do_support_sg @ do_support_pres @ do_support_pres_sg @ do_support_pres_nsg3 @ do_support_2w @ wont @ not_do @ do_q @ do_q_pres @ do_q_neg @ do_q_nsg3 @ wh_np @ wh_pp @ for_reason @ pstr @ pass_prep @ of_full @ full_of @ agrs_neg @ tns @ agrs_t @ and_tp_atb @ and_tp_neg @ tp_qclose @ and_tp_q @ refl_co @ refl_co_att @ and_refl @ and_ing @ and_psv_n @ ing_adjoin_co @ adj_a @ adj_na @ and_attr @ agrs_t_co @ agrs_wh_co @ tns_aux @ neg_aux @ neg_aux_pe @ tns_auxv @ neg_auxv
  (* Stative twins only for LvP selectors (neg_head and agrs_t select TP, the progressive tense heads ProgP); stative_twin_overt raises on a wrong member *)
  @ perf_have @ perf_have_inf @ perf_have_nsg3 @ prog_am_nsg3 @ stative_twin_overt perf_have @ stative_twin_overt perf_have_inf @ stative_twin_overt perf_have_nsg3
  (* The modals need stative twins too, or a modal cannot reach a copular (SLvP) clause *)
  @ modal_nec @ modal_ought @ modal_poss @ modal_cannot @ stative_twin_overt modal_nec @ stative_twin_overt modal_poss @ stative_twin_overt modal_cannot
  @ modal_might @ stative_twin_overt modal_might @ modal_poss_perf
  @ modal_perf @ not_perf
  (* `modal_nec_neg' selects NegL, not LvP, so it has no stative twin; `not_low''s twin carries SLvP *)
  @ modal_nec_neg @ not_low @ stative_twin_overt not_low
  @ pro_ctrl @ to_ctrl @ want_at @ voice_hm_att @ pro_imp @ jus @ jus_neg @ voc_my @ vocative @ voc_o @ voc_dear @ voc_dear_final @ vocative_st @ vocative_q @ voc_my_pl @ vocative_st_pl @ voc_quote @ say_voc @ say_voc_pl @ interjection @ before_imp @ pray_imp @ to_oc @ to_oc_pl @ bare_oc @ bare_oc_pl @ bare_roots @ begin_to @ and_toc @ become_pred @ oc_directive @ oc_permission @ oc_compel @ oc_deploy @ oc_theme @ mid_o @ see_ing @ ing_oc @ inform_c @ inform_root @ not_to_oc @ not_to @ want_at_neg @ like_inf @ willing_to @ in_order_to @ at_temporal_noun @ at_temporal @ at_temporal_front @ being_pred @ being_nominal @ being_psv @ tmp_noun @ tmp_while @ tmp_mods @ tmp_adverbials @ tmp_front @ adv_there @ there_front @ what_free @ pro_rel @ quant_pronouns @ all_npl @ each_pro @ nothing_imp @ jus_negi @ though_ap @ d401_d404 @ and_usedto @ every_pro_rel @ bk_entries @ bp_entries @ cb_entries @ one_pro @ the_one_two @ man_kind @ bq_d429 @ bt_entries @ bu_entries @ bv_entries @ bw_entries @ bz_entries @ ci_entries @ cc_entries @ ce_entries @ cg_entries @ cl_entries @ by_entries @ cd_entries
  @ that_cp @ attitude_cp @ attitude_cp_pl @ attitude_bare @ attitude_bare_pl @ quote_tag @ inv_tag @ split_tag @ that_cp_closed @ whether_c_closed @ attitude_bare_closed @ attitude_bare_closed_pl @ quote_formula @ quote_formula_tag @ quote_formula_vb @ quote_mention @ agrs_q @ c_q @ c_q_wh @ gap_rem @ and_gap @ do_t @ agrs_qd @ q_top_q @ c_q_closed @ wh_dp @ wh_dp_obj @ wh_adv @ agrs_wh @ c_wh @ c_wh_emb
  @ to_ecm @ stative_twin_overt to_ecm @ for_ecm @ want_ecm @ predict_ecm
  @ pro_ctrl_pl @ to_ctrl_pl @ vstar_hm_att
  @ intend_at @ intend_at_neg @ intend_at_coll @ holder_coll @ intend_that @ adv_intentionally @ int_adjoin @ setting_at @ setting_at_pl @ setting_at_neg @ persuade_at @ res_comp @ decide_that @ stit_it @ stit_to @ stit_see @ the_evp @ prevent_ev @ promise_that @ order_that @ promise_to @ if_c @ of_inq @ inquire_c @ inquire_of @ inquire_q @ ask_q_dp @ ask_q @ to_ctrl_st @ pretend_to @ pretend_to_st @ begin_to_st @ want_st @ begin_ing_st @ want_ing_st @ decide_inst_to
  @ holder_v @ holder_num @ statv_selectors @ not_do_v @ do_support_statv
  @ the_dist @ agrs_neg_ks
  @ unit_n @ bound_lm @ bound_at @ share_n @ share_of @ share_in @ share_the @ cmp_equals
  @ cmp_dir true @ cmp_dir false @ cmp_or @ cmp_at @ cmp_differs @ cmp_from @ cmp_is
  @ cat_n @ cat_the @ cat_equals @ cat_from @ cat_differs @ category_values
  @ mom_word @ mom_the
  @ range_between @ range_and @ range_nolm
  @ to_inf @ stative_twin_overt to_inf @ able_at false @ able_at true @ about_to @ be_able @ be_able_nsg3 @ be_to @ be_to_neg @ not_to_low
  @ max_all @ the_ref_pl_bare @ max_all_unfloated @ max_alone @ vstar_max @ compound_pl @ compound_sg @ prog_are @
  (* agrs_prog is excluded: it would let a progressive bypass tense *) and_causp @ and_causp_prg @ and_causp_past @ and_causp_sg3 @ and_causp_trn @ causp_qclose @ and_causp_q @ and_causp_iter @ and_causp_att @ and_causp3_past @ not_only @ but_not_only @ causp_frame @ and_causp_adv @ and_causp_att_adv @ after_while @ vstar_co @ vstar_w_co @ voice_co_sg @ voice_co_sg_t @ voice_co_att
  @ rel_op @ relativizer @ relativizer_sg @ rel_adjoin @ rel_adjoin_pl @ rel_op_agr @ relativizer_pl @ rel_adjoin_pl_agr @ rel_adjoin_inst
  @ conditional @ cf_if @ unless_clause @ though_clause @ for_clause @ when_clause @ seq_clause @ and_clause @ or_clause @ or_either @ either_head @ adv_modal @ when_pre @ when_next @ seq_pre @ adv_front @ adv_medial @ pp_front @ pp_front_closed @ adv_front_ev @ and_advp @ ing_front @ ing_front_vp @ that_cp_ing @ pp_tp @ and_tp_atb_pp @ adj_human @ the_adj @ but_front @ temporal_front @ not_long_afterwards @ because_clause @ because_vp @ iv_set @ caus_set @ vstar_set @ vstar_w_set @ pp_adjoin_set
  @ n_mass @ n_mass_pl @ packager @ a_piv @ bare_mass @ bare_mass_gen @ the_ref_mass
  @ voice_hm_trn
  @ stative_dpsl @ object_dpsl @ object_dpsl_pl @ full_of_ex @ deprive_ex @ prep_n_dpsl_pl @ oc_dpsl @ object_dpsl_pl_obj @ object_dpsl_hnps @ object_dpsl_prt @ ing_n @ ing_n_prt @ ing_cp @ ing_adjoin @ ap_adjoin @ ing_mod @ by_particle @ part_adjoin_by @ ing_mod_by @ ing_vadjoin @ depictive @ ing_vadjoin_pre @ while_w @ ing_front_w @ ing_vadjoin_w @ idm_noun @ idm_prep @ idm_of @ idm_make @ idm_take @ idm_catch @ become_of @ idm_keep @ idm_wage @ idm_let @ of_bc @ because_of @ ger_prep @ of_ger @ of_ger_n @ of_ger_a @ ing_dep @ been_prf @ begin_ing @ want_ing @ cause_ing @ ap_front @ poss_ger @ ger_prep_poss @ of_gerp @ of_gerp_n @ at_ger @ at_ger_n @ not_ing @ able_c @ being_able @ adj_to @ abs_dp @ abs_front @ purp_adjoin @ caus_pass @ voice_pass @ caus_pass_open @ voice_pass_open @ pp_adjoin_pass @ part_adjoin_pass @ pass_close @ by_agent @ by_agent_q @ pass_by @ pass_by_q @ pass_be @ tns_pres_pass @ tns_past_pass @ tns_aux_pass @ tns_pres_pass_p @ tns_past_pass_p @ pass_e @ and_tp_pass @ and_lvp_pass @ and_tp_atb_pass @ prt_cop @ ing_front_co @ bare_pl_piv @ bare_mass_piv @ sc_head @ sc_head_sg @ be_there @ there_dp @ there_ex @ there_ex_q @ tns_auxq_there @ tns_have_q @ tns_auxq_ppi @ agrs_q_only @ no_piv @ such_piv @ n_ev @ compound_ev @ a_ev @ the_ev @ cause_ev @ oc_cause @ sc_exist @ adv_tmp @ sc_temporal @ be_there_inf @ sc_adj_that @ it_adj_to @ be_it @ happen_that @ it_expl @ it_ex @ it_ex_q @ rel_op_for @ whom_for @ relativizer_for @ cleft_rel @ be_cleft @ cleft_not @ which_rw @ prep_rw @ pp_raise_rw @ relativizer_pp @ where_rel @ rel_op_contact @ relativizer_contact @ apred_raise_sl @ be_pred_sl
  @ pro_sg @ pro_sg_agr @ pro_nsg3 @ pro_pl @ refl_sg @ refl_pl @ refl_indexical @ transvp_refl @ transvp_refl_pl @ ditrans @ ditrans_ex @ and_dp @ and_dp3 @ and_n @ and_gq
  @ voice_refl @ vstar_refl @ vstar_w_refl
  @ poss_sg @ poss_pl @ poss_their_sg @ poss_their_pl @ poss_mass @ bare_defs @ all_pl @ all_float @ all_mass @ name_poss @ air_canada @ behalf @ own_mod @ poss_own @ own_bare @ prf_n @ psv_n @ deprive_psv @ having_prf @ if_pre @ in_vain
  @ each_other @ prep_v_pl @ prep_v_recip @ prep_v_refl @ by_self @ prep_v_refl_pl @ vstar_recip @ vstar_w_recip @ vstar_recip_obj @ transvp_pl_trn @ transvp_hnps_pl_trn @ demand_of @ deprive_of @ transvp_prt_pl_trn @ vstar_hm_t @ vstar_w_hm_t @ vstar_co_t @ vstar_w_co_t @ adj_pred @ adj_atom @ than_p @ than_raise @ comp_adj @ comp_bare @ comp_attr @ adv_comp @ adj_deg @ adj_deg_than @ more_less @ equative @ very_adj @ adv_deg @ very_adv @ deg_attr @ very_w @ so_quite @ part_deg @ much_part @ much_v @ be_atom @ be_pred @ be_nominal @ be_nominal_a @ be_nominal_pl @ pred_a @ name_pred @ be_eq @ holder_star @ holder_star_w @ holder_sg @ and_apred @ and_statp_cum @ holder_star_co @ holder_star_w_co @ transvp_recip))))) @ pass_part @ deprive_pass @ pass_been @ pass_being @ pass_be_inf @ pass_co;;

(* the present copula's number is a category: is/am project the singular StatP, are the plural, which only the matching Holder heads select; was/were stay neutral *)
let split_copula_number (es : Lxcn.t list) : Lxcn.t list =
  let sg = ["am"; "is"] and pl = ["are"] in
  let bare_or_participle (e : Lxcn.t) =
    List.exists (fun f -> f = (INF,SMinus) || f = (PRF,SMinus)) (snd e.Lxcn.syntactic_cat) in
  let recat (e : Lxcn.t) forms m =
    { e with Lxcn.morphology = infl forms;
             Lxcn.syntactic_cat = (fst e.Lxcn.syntactic_cat,
               List.map (fun f -> match List.assoc_opt f m with Some g -> g | None -> f) (snd e.Lxcn.syntactic_cat)) } in
  List.concat_map (fun (e : Lxcn.t) ->
    let feats = snd e.Lxcn.syntactic_cat in
    if fst e.Lxcn.syntactic_cat <> ["be"] || bare_or_participle e then [e]
    else
      let forms = Inflection.elements e.Lxcn.morphology in
      let fs = List.filter (fun w -> List.mem w sg) forms and fp = List.filter (fun w -> List.mem w pl) forms
      and rest = List.filter (fun w -> not (List.mem w sg || List.mem w pl)) forms in
      let part m = (if rest = [] then [] else [ { e with Lxcn.morphology = infl rest } ])
        @ (if fs = [] then [] else [recat e fs [((StatP,Cat),(StatPs,Cat)); ((StatPsl,Cat),(StatPsls,Cat))]])
        @ (if fp = [] then [] else [recat e fp [((StatP,Cat),(StatPpl,Cat)); ((StatPsl,Cat),(StatPslpl,Cat))]]) in
      if List.mem (StatP,Cat) feats || List.mem (StatPsl,Cat) feats then part ()
      (* `be_atom' takes only a plurality, so its singular forms go *)
      else if List.mem (SLvP,Cat) feats && List.mem (APredAtom,Right) feats then
        (if rest @ fp = [] then [] else [ { e with Lxcn.morphology = infl (rest @ fp) } ])
      else [e])
    es
let english_lexicon = split_copula_number english_lexicon;;

(* D403: come's participle twins owing PRFB, so only perf_be takes them; built from the split output, so no INF or PRF twin of them exists *)
let english_lexicon =
  let come_prf (e : Lxcn.t) = Inflection.elements e.Lxcn.morphology = ["come"]
    && List.mem (VB,Cat) (snd e.Lxcn.syntactic_cat) && List.mem (PRF,SMinus) (snd e.Lxcn.syntactic_cat) in
  english_lexicon @ swap_feat (PRF,SMinus) (PRFB,SMinus) (List.filter come_prf english_lexicon);;

(* D462: `saw and seized the prey': the verbs join by head movement, so the pair raises as one verb, and take one object, the patient of each event *)
let english_lexicon =
  let x = V "x_vt" and s = V "s_vt" in
  (* a transitive whose meaning is V(s) and patient(s,x), with or without a particle's conjunct *)
  let verb_of b : string option = match b with Conj (T (z, [s']), T ("patient", [s''; x'])) when s' = s && s'' = s && x' = x -> Some z | _ -> None in
  let body = Lambda (S, function _ -> Vcs ()) in
  let vt = List.filter_map (fun (e : Lxcn.t) ->
    let (w, fs) = e.Lxcn.syntactic_cat in
    let plain f = naiveapply (naiveapply f x) s in
    let mk fs' sem : Lxcn.t option = Some { e with Lxcn.syntactic_cat = (w, fs'); Lxcn.expression = sem } in
    match fs, e.Lxcn.expression with
    | (DP,Right) :: (KObj,Pos) :: (VB,Cat) :: lics, (Lambda (E, _) as f) when not (List.mem (TRN,SMinus) lics) ->
        (match verb_of (plain f) with Some z -> mk ((Vt,Cat) :: lics) (Lambda (S, function s -> T (z, [s]))) | None -> None)
    | (PartP,Right) :: (DP,Right) :: (KObj,Pos) :: (VB,Cat) :: lics, Lambda (CF (S,TF), g) when not (List.mem (TRN,SMinus) lics) ->
        (match g body with
         | Lambda (E, _) as f -> (match plain f with
             | Conj (c, _) -> (match verb_of c with
                 | Some z -> mk ((PartP,Right) :: (Vt,Cat) :: lics)
                     (Lambda (CF (S,TF), function prt -> Lambda (S, function s -> Conj (T (z, [s]), naiveapply prt s))))
                 | None -> None)
             | _ -> None)
         | _ -> None)
    | (idm,Right) :: (DP,Right) :: (KObj,Pos) :: (VB,Cat) :: lics, (Lambda (E, _) as f) when not (List.mem (TRN,SMinus) lics) ->
        (match verb_of (plain f) with Some z -> mk ((idm,Right) :: (Vt,Cat) :: lics) (Lambda (S, function s -> T (z, [s]))) | None -> None)
    | _ -> None) english_lexicon in
  let rec after_vt = function (Vt,Cat) :: l -> l | _ :: r -> after_vt r | [] -> [] in
  let forms = List.sort_uniq compare (List.map (fun (e : Lxcn.t) -> after_vt (snd e.Lxcn.syntactic_cat)) vt) in
  let and_v = List.concat_map (fun lics ->
    let chk = List.map (fun (c, _) -> (c, SPos)) lics in
    let mk ty obj trn = makelexcat ([(Vt,CLeft)] @ chk @ [(Vt,CRight)] @ chk @ obj @ [(VB,Cat)] @ trn @ lics)
      (function _ -> Lambda (CF (S,TF), function q -> Lambda (CF (S,TF), function p -> Lambda (ty, function y -> Lambda (S, function s ->
         let own f = let v = V (genevent 1) in Ex (v, Conj (Conj (naiveapply f v, T ("patient", [v; y])), T (coloc, [v; s]))) in
         Conj (own p, own q))))))
      [("and","",["and"])] in
    (* the plural object's twins owe TRN as transvp_pl_trn and its existential bare plural do *)
    mk E [(DP,Right);(KObj,Pos)] [] @ mk PE [(DP,Right);(KObj,Pos)] [(TRN,SMinus)] @ mk PE [(DPsl,Right);(KObj2,Pos)] [(TRN,SMinus)]) forms in
  english_lexicon @ vt @ and_v;;

(* D201, Elsewhere: the constitutive path VBg to CausPg takes every verb except one with an institutional entry *)
let english_lexicon =
  let remap m (e : Lxcn.t) = let (w, fs) = e.Lxcn.syntactic_cat in
    { e with Lxcn.syntactic_cat = (w, List.map (fun f -> try List.assoc f m with Not_found -> f) fs) } in
  let inst = List.concat_map (fun (e : Lxcn.t) -> fst e.Lxcn.syntactic_cat) (sign_inst @ fire_inst @ reject_inst @ deny_inst @ decide_inst) in
  let caus_g = List.map (remap [((VB,CRight),(VBg,CRight)); ((CausP,Cat),(CausPg,Cat))]) caus in
  (* D244: on a twin, D8's controller of the twin's own event (the last S argument) becomes agent_of_inst; other events' controllers stay *)
  let rec ctl_inst last e = match e with
    | Lambda (S, g) -> Lambda (S, fun v -> ctl_inst [v] (g v))
    | Lambda (t, g) -> Lambda (t, fun v -> ctl_inst last (g v))
    | body -> (match last with
        | [] -> body
        | s :: _ -> map_bottom_up (function
            | Iota (x, Ex (V "s_ctl", Conj (T ("cause", [Sing (V "s_ctl"); s']), T ("Agent", [V "s_ctl"; V x']))))
              when s' = s && x' = x -> agent_of_inst s
            | y -> y) body) in
  (* D244, D249: promise and agree are speech acts, which a constituting act performs, so their twins drop ATT and reach the constitutive Voice *)
  let speech = ["promise"; "agree"] in
  let twins = List.filter_map (fun (e : Lxcn.t) ->
    let (w, fs) = e.Lxcn.syntactic_cat in
    if List.mem (VB,Cat) fs && not (List.exists (fun x -> List.mem x inst) w)
    then let g = remap [((VB,Cat),(VBg,Cat))] e in
      let fs' = if List.exists (fun x -> List.mem x speech) w then List.filter (fun f -> f <> (ATT,SMinus)) (snd g.Lxcn.syntactic_cat) else snd g.Lxcn.syntactic_cat in
      Some { g with Lxcn.syntactic_cat = (w, fs'); Lxcn.expression = ctl_inst [] g.Lxcn.expression }
    else None) english_lexicon in
  english_lexicon @ caus_g @ twins;;

(* D289: a twin of each negation and yes/no question head checking (NPI,SPos) before its category, so `any' is licensed only under them *)
let english_lexicon =
  let licenses (e : Lxcn.t) = let fs = snd e.Lxcn.syntactic_cat in
    List.mem (NegP,Cat) fs || List.mem (NegL,Right) fs || List.mem (NegTo,Right) fs
    || (List.mem (ModP,Cat) fs && (Inflection.mem "cannot" e.Lxcn.morphology || Inflection.mem "can't" e.Lxcn.morphology))
    || (List.mem (QC,Cat) fs && not (List.mem (QC,Right) fs)) in
  let twin (e : Lxcn.t) = let (w, fs) = e.Lxcn.syntactic_cat in
    let rec ins = function [] -> [] | ((_, Cat) as c) :: r -> (NPI,SPos) :: c :: r | f :: r -> f :: ins r in
    { e with Lxcn.syntactic_cat = (w, ins fs) } in
  english_lexicon @ List.map twin (List.filter licenses english_lexicon);;

(* D292: if-antecedents and before-clauses check NPI right after their own clause; a no-subject's agrs twin checks it after the subject *)
let english_lexicon =
  let sub_clause (e : Lxcn.t) = (Inflection.mem "if" e.Lxcn.morphology || Inflection.mem "before" e.Lxcn.morphology)
    && (match snd e.Lxcn.syntactic_cat with (ST,Right) :: _ -> true | _ -> false) in
  let no_subj (e : Lxcn.t) = List.mem (KS,Minus) (snd e.Lxcn.syntactic_cat)
    && List.exists (fun w -> Inflection.mem w e.Lxcn.morphology) ["no"; "nobody"; "nothing"] in
  let ks_head (e : Lxcn.t) = List.mem (KS,Pos) (snd e.Lxcn.syntactic_cat) in
  let recat f (e : Lxcn.t) = let (w, fs) = e.Lxcn.syntactic_cat in { e with Lxcn.syntactic_cat = (w, f fs) } in
  let after_first = function f :: r -> f :: (NPI,SPos) :: r | [] -> [] in
  let neg_case = List.map (fun f -> if f = (KS,Minus) then (KSneg,Minus) else f) in
  let neg_head = List.concat_map (fun f -> if f = (KS,Pos) then [(KSneg,Pos); (NPI,SPos)] else [f]) in
  let placeholder_without (e : Lxcn.t) = Inflection.mem "without" e.Lxcn.morphology
    && List.mem (K,Pos) (snd e.Lxcn.syntactic_cat) && not (List.mem (NPI,SPos) (snd e.Lxcn.syntactic_cat)) in
  let kpw = List.map (fun f -> if f = (K,Pos) then (KPw,Pos) else f) in
  List.map (fun e -> if placeholder_without e then recat kpw e else e) english_lexicon
  @ List.map (recat after_first) (List.filter sub_clause english_lexicon)
  @ List.map (recat neg_case) (List.filter no_subj english_lexicon)
  @ List.map (recat neg_head) (List.filter ks_head english_lexicon);;

(* D320: a null-headed post-adjunct takes its VP as a specifier, so its head is null and no verb can rise past `not'; each gets a twin taking the VP by head movement, its own meaning, owing NTA (NTB stacked) to `not' *)
let english_lexicon =
  let twin_shapes = neg_shapes PS @ neg_shapes S in
  (* an LvP or SLvPv adjunct only at the shapes tns_auxv and jus_auxv raise from *)
  let raisable_shape e = match e with
    | Lambda (tm, _) -> (match naiveapply e (make_dummy tm) with Lambda (t, _) -> List.mem t twin_shapes | _ -> false)
    | _ -> false in
  let twins nt = List.concat_map (fun (e : Lxcn.t) ->
    match e.Lxcn.syntactic_cat with
    | (["\\emp"], [(x, Right); (m, Right); (m', Cat)])
      when m = m' && x <> m && List.mem m [VB; LvP; SLvPv] && (m = VB || raisable_shape e.Lxcn.expression) ->
        [{ e with Lxcn.syntactic_cat = (["\\emp"], [(x, Right); (m, CLeftO); (m, Cat); (nt, SMinus)]) }]
    | _ -> []) english_lexicon in
  (* D484: the same twins at VB let inverted `have' rise past an adjunct, `how many sons have you at a birth' *)
  let have_twins = List.filter (fun (e : Lxcn.t) -> match snd e.Lxcn.syntactic_cat with
    | ((PP | AdvP), Right) :: (VB, _) :: _ -> true | _ -> false) (twins HVQ) in
  english_lexicon @ jus_auxv @ jus_notv @ twins NTA @ twins NTB @ have_twins;;
