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
 ("run","run",["run";"ran";"running"]);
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
 ("beat","beat",["beat";"beats";"beating"]);("write","write",["write";"writes";"wrote";"written";"writing"]);
 ("adore","adore",["adore";"adores";"adored";"adoring"]);("ignore","ignore",["ignore";"ignores";"ignored";"ignoring"]);
 ("pass","pass",["pass";"passes";"passed";"passing"]);] @ Open_class.transitive_rows);;

let transvp = makelexcat
[(DP,Right);(KObj,Pos);(VB,Cat)] 
(* Severed internal argument: [[sink]] = \y \e'. sinking(e') & patient(e', y), so a higher head can see the patient conjunct *)
(function z ->  Lambda (E, function x ->
   Lambda (S , function  s -> Conj (T (z,[s]), T ("patient",[s;x])))))
transitive_words;;

(* D262: the particle before the object (`took up his son'); the particle is a predicate of the event, as in part_adjoin *)
let transvp_prt = makelexcat
[(PartP,Right);(DP,Right);(KObj,Pos);(VB,Cat)]
(function z -> Lambda (CF (S,TF), function prt -> Lambda (E, function x ->
   Lambda (S, function s -> Conj (Conj (T (z,[s]), T ("patient",[s;x])), naiveapply prt s)))))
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

let verb_phrase = List.flatten [ vactive; iv1; ivc; cbvp; transvp; transvp_prt; oblpass; fut; pas; prog; perf; gnv1;gnv2];;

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

let tns_entry ?(shapes = tns_shapes) ?(agr = fun _ -> []) ?(phon = "\\emp") ftrs morph deictic stative =
  List.concat_map (fun t ->
    (* locate the caused event, pushing under any leading individual abstraction *)
    let rec body ty p = match ty with
      | CF ((E | PE) as a, rest) -> Lambda (a, function x -> body rest (naiveapply p x))
      | CF (te, CF (S, TF)) ->           (* two eventualities: locate the caused one *)
          (* Minted outside the lambda: the body re-runs on every descent, and a gensym inside it would mint a fresh index each time *)
          let tt = V (geninterval 1) in
          Lambda (te, function ee -> Lambda (S, function e ->
            Conj (naiveapply (naiveapply p ee) e, Conj (deictic stative tt e, in_world e))))
      | CF (te, TF) ->                   (* stative: one eventuality, no Caus *)
          let tt = V (geninterval 1) in
          Lambda (te, function ss ->
            Conj (naiveapply p ss, Conj (deictic stative tt ss, in_world ss)))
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
let tns_pres_stat = tns_entry [(SLvP,Right);(TP,Cat)] ["(tns-stat)"] deictic_pres true
(* a stative main verb's clause has the agentive spine's four shapes, so its tense heads are generated for those only *)
let statv_shapes = let b = [CF (S, CF (S,TF)); CF (PS, CF (S,TF))] in b @ [CF (E, List.nth b 0); CF (PE, List.nth b 1)]
let tns_pres_statv = tns_entry ~shapes:statv_shapes ~agr:agr_sg3 [(SLvPv,Right);(TP,Cat)] ["(tns-statv)"] deictic_pres true

(* Past head: Prec(tt, Now); it checks (PST,SPos), so only a verb split_past has marked can merge with it, and tns_pres cannot *)
let tns_past =
  tns_entry [(LvP,Right);(PST,SPos);(TP,Cat)] ["(tns-past)"] deictic_past false
(* `will' is the overt future tense; tns_entry's default phon is null *)
let tns_fut =
  tns_entry ~phon:"will" [(LvP,Right);(INF,SPos);(TP,Cat)] ["will"] deictic_fut false
let tns_fut_stat =
  tns_entry ~phon:"will" [(SLvP,Right);(INF,SPos);(TP,Cat)] ["will"] deictic_fut true
(* `shall' in its future sense only; the deontic `you shall not' is not modelled *)
let tns_shall =
  tns_entry ~phon:"shall" [(LvP,Right);(INF,SPos);(TP,Cat)] ["shall"] deictic_fut false
let tns_shall_stat =
  tns_entry ~phon:"shall" [(SLvP,Right);(INF,SPos);(TP,Cat)] ["shall"] deictic_fut true
let tns_past_stat =
  tns_entry [(SLvP,Right);(PST,SPos);(TP,Cat)] ["(tns-past-stat)"] deictic_past true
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
  (* Copula twins, with the stative default; SLvP only, since a stative main verb (SLvPv) does not raise past `not' *)
  @ tns_entry [(SLvP,CRight);(TAux,Cat)] ["(tns-stat-aux)"] deictic_pres true
  @ tns_entry [(SLvP,CRight);(PST,SPos);(TAux,Cat)] ["(tns-past-stat-aux)"] deictic_past true
  (* D177: overt `will' in T projects TAux as well, so `neg_aux' raises it past `not': `will not relax' *)
  @ tns_entry ~phon:"will" [(LvP,Right);(INF,SPos);(TAux,Cat)] ["will"] deictic_fut false
  @ tns_entry ~phon:"will" [(SLvP,Right);(INF,SPos);(TAux,Cat)] ["will"] deictic_fut true

(* D188: counterfactual `would have', fake past (Iatridou 2000): a past perfect, as the antecedent's `had', owing CFM, which only the counterfactual `if' checks *)
let tns_cf_would = tns_entry ~phon:"would" [(PerfP,Right);(INF,SPos);(TP,Cat);(CFM,SMinus)] ["would"] deictic_past_perf false
  (* `would not have': `would' in T projects TAux too, so `neg_aux' raises it past `not', as D177's `will not' *)
  @ tns_entry ~phon:"would" [(PerfP,Right);(INF,SPos);(TAux,Cat);(CFM,SMinus)] ["would"] deictic_past_perf false

let tns = tns_pres @ tns_past @ tns_fut @ tns_fut_stat @ tns_shall @ tns_shall_stat @ tns_pres_prog @ tns_past_prog
            @ tns_pres_perf @ tns_past_perf @ tns_pres_mod @ tns_past_mod @ tns_past_mod_pfv @ tns_pres_modppi
            @ tns_pres_stat @ tns_past_stat @ tns_pres_statv @ tns_past_statv @ tns_fut_statv @ tns_shall_statv @ tns_cf_would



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
let freq_heads quant pre phon morph =
  List.concat_map (fun (t, agr) ->
    makelexcat (pre @ [(LvP,Right)] @ agr @ [(SLvP,Cat)])
      (function _ -> Lambda (t, function p -> Lambda (PS, function h -> quant h (hab_inst p))))
      [(phon,"",morph)])
    [ (CF (PS, CF (S,TF)), []); (CF (S, CF (S,TF)), []); (CF (S, CF (S,TF)), [(SG3,SPos)]) ]
let usually = freq_heads usually_occ [] "usually" ["usually"]
let from_time_to_time = freq_heads ftt_occ [(FrqP,Right)] "\\emp" ["(ftt)"]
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
    ("earnestly","earnest",["earnestly"]);("piteously","piteous",["piteously"])] @ Open_class.manner_rows);;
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

(* Yields StatPco, not StatP: holder_star selects by head movement (CRight), which cannot apply to a phrase headed by `and' *)
let and_statp_cum = makelexcat
[(APred,Right);(StatP,Right);(StatPco,Cat)]
(function _ -> Lambda (CF (S,TF), function q ->
   Lambda (CF (PS, CF (S,TF)), function p ->
     Lambda (PS, function ss -> Lambda (S, function s ->
       Conj (naiveapply (naiveapply p ss) s,
             Ex (V "s2", Conj (AtPlurPart (V "s2", ss), naiveapply q (V "s2")))))))))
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

(* Caus: lam P lam ee lam e'. P(e') & cause(ee, e'); a separate CausP is a non-English setting (Pylkkanen) that the semantics requires *)
let caus = makelexcat
(* (VB,CRight): V raises to Caus, then Caus+V to Voice; with plain selection the null Caus leaves the verb right of its object *)
[(VB,CRight);(CausP,Cat)]
(function z -> Lambda (CF (S,TF), function p ->
   Lambda (PS, function ee -> Lambda (S, function e' ->
     Conj (naiveapply p e', T ("cause", [ee; e']))))))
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
 ("thus","thus",["thus"]);("together","together",["together"])] @ Open_class.manner_rows);;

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

let adv_temporal =
  List.concat_map (fun (word, rel) ->
    makelexcat [(AdvP,Cat)]
      (function _ -> Lambda (S, function e ->
         (* a fixed bound name, not a gensym: identical meanings then merge in the chart *)
         let i = V "i_adv" in Ex (i, Conj (T ("Tau", [e; i]), rel i))))
      [(word, "", [word])])
    temporal_adverbs

(* Directional particles as event predicates, post-verbal only; an idiom (`gave up') gets the literal reading *)
let adv_particle = makelexcat
[(PartP,Cat)]
(function z -> Lambda (S, function e -> T (z,[e])))
[("away","away",["away"]);("down","down",["down"]);("up","up",["up"]);("out","out",["out"]);
 ("off","off",["off"]);("back","back",["back"]);("forward","forward",["forward"]);("aside","aside",["aside"]);
 ("home","home",["home"]);("along","along",["along"]);
 ("about","about",["about"]);("round","round",["round"]);("around","around",["around"]);
 ("within","within",["within"]); ("forth","forth",["forth"])];;

(* VB only, not PP: a PP also adjoins to nouns, so adverbs as PPs would build `the boys quickly' *)
let adv_adjoin = makelexcat
[(AdvP,Right);(VB,Right);(VB,Cat)]
(function z -> Lambda (CF (S,TF), function adv ->
   Lambda (CF (S,TF), function q ->
     Lambda (S, function e -> Conj (naiveapply q e, naiveapply adv e)))))
[("\\emp","",["(adv-adjoin)"])];;

(* Particles attach after the verb only; sharing AdvP would let `*the boys away ran' through the pre-verbal site *)
let part_adjoin = makelexcat
[(PartP,Right);(VB,Right);(VB,Cat)]
(function z -> Lambda (CF (S,TF), function adv ->
   Lambda (CF (S,TF), function q ->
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

(* D226: Rooth's DP-adjoined `only': nothing else satisfies the scope, and the prejacent is presupposed; it checks its complement's case in place, as a preposition does *)
let only_dp = makelexcat
  ~presup:(function _ -> Lambda (E, function x -> Lambda (CF (E,TF), function p -> naiveapply p x)))
[(DP,Right);(KObj2,Pos);(DP,Cat);(K,Minus)]
(function _ -> Lambda (E, function x -> Lambda (CF (E,TF), function p ->
   let y = V (gensingular 1) in Un (y, Impl (naiveapply p y, Identity (y, x))))))
[("only","only",["only"])];;

(* The twin that scopes at the clause top through a trace, as every_qtop does for `every' *)
let only_dp_qt = makelexcat
  ~presup:(function _ -> Lambda (E, function x -> Lambda (CF (E,TF), function p -> naiveapply p x)))
[(DP,Right);(KObj2,Pos);(DP,Cat);(K,Minus);(QT,SMinus)]
(function _ -> Lambda (E, function x -> Lambda (CF (E,TF), function p ->
   let y = V (gensingular 1) in Un (y, Impl (naiveapply p y, Identity (y, x))))))
[("only","only",["only"])];;

(* The plural: every plurality satisfying the scope is part of the focused one *)
let only_dp_pl = makelexcat
  ~presup:(function _ -> Lambda (PE, function xx -> Lambda (CF (PE,TF), function p -> naiveapply p xx)))
[(DP,Right);(KObj2,Pos);(DP,Cat);(K,Minus)]
(function _ -> Lambda (PE, function xx -> Lambda (CF (PE,TF), function p ->
   let yy = PV (genplural 1) in Un (yy, Impl (naiveapply p yy, PlurPart (yy, xx))))))
[("only","only",["only"])];;

(* D132: `nothing', `someone', `everything' and the rest: the determiner's own entry with its noun supplied *)
let fuse_noun noun words entries =
  List.map (fun (e : Lxcn.t) ->
    { e with Lxcn.morphology = infl words;
             Lxcn.syntactic_cat = ([List.hd words], List.filter (fun f -> f <> (N,Right)) (snd e.Lxcn.syntactic_cat));
             Lxcn.expression = naiveapply e.Lxcn.expression (Lambda (E, function x -> T (noun, [x]))) })
    entries
let spelled w = List.filter (fun (e : Lxcn.t) -> Inflection.mem w e.Lxcn.morphology)
let quant_pronouns =
  List.concat_map (fun (noun, no_w, some_w, every_w) ->
    fuse_noun noun no_w (no_sg @ no_obj)
    @ fuse_noun noun some_w (spelled "some" some_nostore)
    @ fuse_noun noun every_w (spelled "every" (every_nostore @ every_qtop)))
  [ ("thing", ["nothing"], ["something"], ["everything"]);
    ("person", ["nobody"], ["someone"; "somebody"], ["everyone"; "everybody"]) ]

(* Predicate-nominal copula: lam p lam ss lam s. forall se (se <= ss -> forall x (Holder(se,x) -> p(x))) *)
let be_nominal = makelexcat
[(N,Right);(StatP,Cat)]
(function _ -> Lambda (CF (E,TF), function p ->
   Lambda (PS, function ss -> Lambda (S, function s -> held_anchor ss s @@
     Un (V "se", Impl (AtPlurPart (V "se", ss),
       Un (V "x", Impl (T ("Holder", [V "se"; V "x"]), naiveapply p (V "x")))))))))
[("be","",["am";"are";"is";"were";"was";"been"]);];;

(* the equative, `is the mother of invention': be_nominal's stative analysis with identity to a referential DP; the copula checks its case *)
let be_eq =
  List.concat_map (fun ty -> makelexcat [(DP,RightO);(KObj2,Pos);(StatP,Cat)]
    (function _ -> Lambda (ty, function y ->
       Lambda (PS, function ss -> Lambda (S, function s -> held_anchor ss s @@
         Un (V "se", Impl (AtPlurPart (V "se", ss),
           Un (V "x", Impl (T ("Holder", [V "se"; V "x"]), Identity (V "x", y)))))))))
    [("be","",["am";"are";"is";"were";"was";"been"])]) [E; PE];;

(* a predicate `a', vacuous: `is a neighbor' says the holder falls under the noun, as `is Nuer property' does *)
let pred_a = makelexcat [(N,Right);(NPred,Cat)] (function _ -> Lambda (CF (E,TF), function p -> p)) [("a","",["a";"an"])];;

(* the same copula over `a' + N and over a plural noun, `were neighbors' *)
let be_nominal_a =
  List.map (fun (e : Lxcn.t) -> let (w, fs) = e.Lxcn.syntactic_cat in
    { e with Lxcn.syntactic_cat = (w, List.map (fun f -> if f = (N,Right) then (NPred,Right) else f) fs) }) be_nominal
let be_nominal_pl =
  List.map (fun (e : Lxcn.t) -> let (w, fs) = e.Lxcn.syntactic_cat in
    { e with Lxcn.syntactic_cat = (w, List.map (fun f -> if f = (N,Right) then (Npl,Right) else f) fs) }) be_nominal

(* Number-marked nouns for the surface path: singular forms project N, plural Npl; irregular plurals are listed, and `food' has none *)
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
 ("food","food",["food"]);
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
       Conj (naiveapply (naiveapply q ee) e, deictic stative tt e))) in
   Neg (close_in_world world_actual tensed))))
forms) (neg_shapes ev);;

(* D177: `won't' is do-support's head with the future; over SLvP too, so `there won't be' and `won't be old' compose *)
let wont =
  let f = [("won't","",["won't"])] in
  do_support_at ~deictic:deictic_fut ~forms:f PS @ do_support_at ~deictic:deictic_fut ~forms:f S
  @ do_support_at ~stative:true ~sel:SLvP ~deictic:deictic_fut ~forms:f PS
  @ do_support_at ~stative:true ~sel:SLvP ~deictic:deictic_fut ~forms:f S;;

(* Do-support question: agrs_bare places the subject over a tenseless clause and `did' takes that phrase as its complement, so no inversion rule is needed *)
let agrs_bare = makelexcat
[(LvP,Right);(INF,SPos);(K,Pos);(BareC,Cat)]
(function x -> Vcs ())
[("\\emp","",["(agrs-bare)";]);];;

let do_q_at ?(deictic = deictic_past) ?(forms = [("did","",["did"])]) ev = makelexcat
[(BareC,Right);(QC,Cat)]
(function _ -> Lambda (CF (ev, CF (S,TF)), function p ->
   let tt = V (geninterval 1) in
   let ee = (if ev = PS then PV (genevent 1) else V (genevent 1)) and e = V (genevent 1) in
   let core = Conj (naiveapply (naiveapply p ee) e, deictic false tt e) in
   let prop w = Ex (ee, Ex (e, Conj (core, T ("Wld", [e; w])))) in
   Lambda (W, function w -> Lambda (W, function w' -> Bicond (prop w, prop w')))))
forms;;

(* Object-question twin of `did': (WHQO,Pos) lands the fronted wh in its specifier, giving who ++ did ++ the lion admire *)
let do_q_wh_at ?(deictic = deictic_past) ?(forms = [("did","",["did"])]) ev = makelexcat
[(BareC,Right);(WHQO,Pos);(QC,Cat)]
(function _ -> Lambda (CF (ev, CF (S,TF)), function p ->
   let tt = V (geninterval 1) in
   let ee = (if ev = PS then PV (genevent 1) else V (genevent 1)) and e = V (genevent 1) in
   let core = Conj (naiveapply (naiveapply p ee) e, deictic false tt e) in
   let prop w = Ex (ee, Ex (e, Conj (core, T ("Wld", [e; w])))) in
   Lambda (W, function w -> Lambda (W, function w' ->
     Un (V "xwh", Bicond (prop w, prop w'))))))
forms;;

let do_q = agrs_bare @ do_q_at PS @ do_q_at S @ do_q_wh_at PS @ do_q_wh_at S;;

(* present do-questions agree as `don't'/`doesn't' do: `does' at the singular event type, `do' at the plural *)
let do_q_pres =
  do_q_at ~deictic:deictic_pres ~forms:[("do","",["do"])] PS @ do_q_at ~deictic:deictic_pres ~forms:[("does","",["does"])] S
  @ do_q_wh_at ~deictic:deictic_pres ~forms:[("do","",["do"])] PS @ do_q_wh_at ~deictic:deictic_pres ~forms:[("does","",["does"])] S;;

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

(* Root modals (Hacquard 2010): Q w (Acc(e,w), E e2 (p(e2) & Wld(e2,w))), one entry per tns_shapes shape; ~inf:false where the selected phrase already checked INF (D114b) *)
let modal_entry ?(inf=true) ?(bind=false) ~force ~neg ~sel ~cat forms =
  List.concat_map (fun t -> makelexcat
([(sel,Right)] @ (if inf then [(INF,SPos)] else []) @ [(cat,Cat)])
(function _ ->
  let rec body ty p = match ty with
    | CF ((E | PE) as a, rest) -> Lambda (a, function x -> body rest (naiveapply p x))
    | CF (te, CF (S, TF)) ->
        Lambda (te, function ee -> Lambda (S, function e ->
          let w = V "w" and e2 = V (genevent 1) in
          let inner = Ex (e2, Conj (naiveapply (naiveapply p ee) e2, T ("Wld", [e2; w]))) in
          let inner = if bind then at_world inner w else inner in
          let inner = if neg then Neg inner else inner in
          if force then Un (w, Impl (T ("Acc", [e; w]), inner))
          else Ex (w, Conj (T ("Acc", [e; w]), inner))))
    | CF (te, TF) ->
        Lambda (te, function ss ->
          let w = V "w" and e2 = V (genevent 1) in
          let inner = Ex (e2, Conj (naiveapply p e2, T ("Wld", [e2; w]))) in
          let inner = if neg then Neg inner else inner in
          if force then Un (w, Impl (T ("Acc", [ss; w]), inner))
          else Ex (w, Conj (T ("Acc", [ss; w]), inner)))
    | _ -> Uncomposed in
  Lambda (t, function p -> body t p))
forms) tns_shapes;;

(* `would' joins the necessity root modal: its counterfactual base and future-in-the-past are not modelled *)
let modal_at force =
  if force then modal_entry ~force ~neg:false ~sel:LvP ~cat:ModPPI [("must","",["must";"should";"would"])]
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
  modal_entry ~force:true ~neg:true ~sel:NegL ~cat:ModPPI [("must","",["must";"should";"ought";"would"])];;

(* positive `ought' is `must''s necessity over a to-infinitive, through D22's vacuous `to'; `ought not' keeps the bare verb above *)
let modal_ought = modal_entry ~inf:false ~force:true ~neg:false ~sel:ToF ~cat:ModPPI [("must","",["ought"])];;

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
         Lambda (E, function x -> under_lambdas (subst_var (V "xpro") x) p)))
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
let want_stat sel ty content =
  List.concat_map (fun (lemma, pres, past) ->
    let entry forms feats = makelexcat ([(sel,Right);(StatPv,Cat)] @ feats)
      (function z -> Lambda (ty, function p ->
         Lambda (PS, function ss -> Lambda (S, function s -> held_anchor ss s @@
           Un (V "se", Impl (AtPlurPart (V "se", ss),
             Conj (T (z, [V "se"]), want_conditions (V "se") (content p (V "se")))))))))
      [(lemma, lemma, forms)] in
    entry [lemma] [] @ entry [pres] [(SG3,SMinus)] @ entry [past] [(PST,SMinus)] @ entry [lemma] [(INF,SMinus)]
    @ entry [past] [(PRF,SMinus)])
    [("want", "wants", "wanted"); ("wish", "wishes", "wished")]

(* `want NP to V' (D22): the ECM clause's own world is the content *)
let want_ecm = want_stat ForP (CF (W,TF)) (fun q _ w -> naiveapply q w)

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
      ("hope",    ["hope"; "hopes"; "hoped"; "hoping"],             `Bouletic);
      (* D138: `think' and `suppose' as belief *)
      ("think",   ["think"; "thinks"; "thought"; "thinking"],       `Doxastic);
      ("suppose", ["suppose"; "supposes"; "supposed"; "supposing"], `Doxastic);
      ("wish",    ["wish"; "wishes"; "wished"; "wishing"],          `Counterfactual);
      (* D155: a forecast's content is what was said of the future; a `that'-complement only, no bare-clause or quote frame *)
      ("predict", ["predict"; "predicts"; "predicted"; "predicting"], `Communicative) ]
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
let attitude_bare = attitude_bare_at "Con" communicative @ attitude_bare_at "Dox" doxastic_bare;;

(* the quotative tag, `my name is truth she replied' and `no more said the fox': the speaker is the verb's complement and the quote its specifier, so a complement landing inverts and a specifier landing does not *)
let quote_tag =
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
    [("say","said"); ("reply","replied"); ("answer","answered"); ("exclaim","exclaimed"); ("cry","cried"); ("rejoin","rejoined")])
    [PS; S];;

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
  List.concat_map (fun (lemma, form) ->
    makelexcat [(DP,Right);(KObj,Pos);(QuoteF,RightB);(ST,Cat)]
      (function _ -> let tt = V (geninterval 1) in
         Lambda (E, function x -> Lambda (CF (S,TF), function q ->
           Lambda (S, function e1 -> Lambda (S, function e2 ->
             Conj (Conj (Conj (T ("Agent",[e1;x]), T (lemma,[e2])), T ("cause",[Sing e1; e2])),
               Conj (naiveapply q e2, Conj (Conj (T ("Tau",[e2;tt]), T ("Prec",[tt; Now])), in_world e2))))))))
      [(lemma, lemma, [form])])
    [("say","said"); ("reply","replied"); ("answer","answered"); ("exclaim","exclaimed"); ("cry","cried"); ("rejoin","rejoined")]
(* the formula after the verb, `the ass replied thank you': a plain verb whose complement is the formula *)
let quote_formula_vb =
  List.concat_map (fun (word, forms) ->
    makelexcat [(QuoteF,Right);(VB,Cat)]
      (function z -> Lambda (CF (S,TF), function q -> Lambda (S, function s -> Conj (T (z,[s]), naiveapply q s))))
      [(word, word, forms)]) communicative @
  makelexcat [(QuoteF,Right);(VB,Cat)]
    (function z -> Lambda (CF (S,TF), function q -> Lambda (S, function s -> Conj (T (z,[s]), naiveapply q s))))
    [("rejoin","rejoin",["rejoin";"rejoins";"rejoined";"rejoining"])]

(* the inverted tag with its quote in an adjacent sentence, `then said the wolf': the speaker lands only on the right (KObj2), and the content is left open *)
let inv_tag =
  List.concat_map (fun (lemma, form) ->
    makelexcat [(DP,Right);(KObj2,Pos);(ST,Cat)]
      (function _ -> let tt = V (geninterval 1) in
         Lambda (E, function x -> Lambda (S, function e1 -> Lambda (S, function e2 ->
           Conj (Conj (Conj (T ("Agent",[e1;x]), T (lemma,[e2])), T ("cause",[Sing e1; e2])),
                 Conj (Conj (T ("Tau",[e2;tt]), T ("Prec",[tt; Now])), in_world e2))))))
      [(lemma, lemma, [form])])
    [("say","said"); ("reply","replied"); ("answer","answered"); ("exclaim","exclaimed"); ("cry","cried"); ("rejoin","rejoined")];;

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

let whether_c_closed = makelexcat [(VP,RightB);(QCemb,Cat)]
  (function _ -> Lambda (TF, function p ->
     if mentions_actual p
     then Lambda (W, function w -> Lambda (W, function w' -> Bicond (at_world p w, at_world p w')))
     else Uncomposed))
  [("whether","",["whether"])]

let attitude_bare_closed_at rel verbs =
  List.concat_map (fun (word, forms) ->
    makelexcat [(VP,RightB);(VB,Cat);(ATT,SMinus)]
      (function z -> Lambda (TF, function p ->
         if mentions_actual p
         then Lambda (S, function s -> let w = V "w" in
                Conj (T (z, [s]), Un (w, Impl (T (rel, [s; w]), at_world p w))))
         else Uncomposed))
      [(word, word, forms)]) verbs
let attitude_bare_closed = attitude_bare_closed_at "Con" communicative @ attitude_bare_closed_at "Dox" doxastic_bare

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
let jus_at ~neg ~sel ~shapes words =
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
      [(sel,Right);(INF,SPos);(IMPS,SPos);(JusP,Cat)]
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
         Lambda (PE, function xx -> under_lambdas (subst_var (PV "xxpro") xx) p)))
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
let want_at = want_stat ToC (CF (E, CF (S, CF (S, TF)))) (fun p se w ->
  let xc = V (gensingular 1) and ee2 = V (genevent 1) and e2 = V (genevent 1) in
  Un (xc, Impl (T ("Cpt", [se; w; xc]),
    Ex (ee2, Ex (e2, Conj (naiveapply (naiveapply (naiveapply p xc) ee2) e2, T ("Wld", [e2; w])))))))

(* Object control (D112): to_ctrl plus OCT, landing the infinitive after the object; ToCO, not ToC, or every ToC selector carries the licensee to the root *)
let to_oc = makelexcat ~herit:(pro_presup (V "xpro") E)
  [(LvP,Right);(INF,SPos);(PRO,SPos);(ToCO,Cat);(OCT,Minus)]
  (function _ -> Lambda (CF (S, CF (S,TF)), function p ->
     Lambda (E, function x -> under_lambdas (subst_var (V "xpro") x) p)))
  [("to","",["to"])]

let oc_property = CF (E, CF (S, CF (S, TF)))
let oc_property_pl = CF (PE, CF (PS, CF (S, TF)))

(* The plural twin, over to_ctrl_pl's plural PRO, for `ordered them to break it' *)
let to_oc_pl = makelexcat ~herit:(pro_presup (PV "xxpro") PE)
  [(LvP,Right);(INF,SPos);(PRO,SPos);(ToCO,Cat);(OCT,Minus)]
  (function _ -> Lambda (CF (PS, CF (S,TF)), function p ->
     Lambda (PE, function xx -> under_lambdas (subst_var (PV "xxpro") xx) p)))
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

(* D236: `inform y that S', a saying's content (attitude_cp's `Con') with y its addressee (`To', as the directives have it) *)
let inform_c = makelexcat [(ThatP,Right);(InfC,Cat);(OCT,Minus)]
  (function _ -> Lambda (CF (W,TF), function q -> q)) [("\\emp","",["(inform-c)"])]
let inform_root = List.concat_map (fun pl -> makelexcat [(DP,Right);(KObj,Pos);(InfC,Right);(OCT,Pos);(VB,Cat)]
  (function z -> Lambda ((if pl then PE else E), function y -> Lambda (CF (W,TF), function q ->
     Lambda (S, function s -> let w = V "w" in
       Conj (Conj (T (z,[s]), T ("To",[s;y])), Un (w, Impl (T ("Con",[s;w]), naiveapply q w)))))))
  [("inform","inform",["inform";"informs";"informed";"informing"])]) [false; true]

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
let whether_c_at ev = makelexcat
[(VP,RightB);(QCemb,Cat)]
(function _ -> Lambda (CF (ev, CF (S,TF)), function p ->
   let ee = (if ev = PS then PV (genevent 1) else V (genevent 1)) and e = V (genevent 1) in
   let core = naiveapply (naiveapply p ee) e in
   let prop w = at_world (Ex (ee, Ex (e, Conj (core, T ("Wld", [e; w]))))) w in
   Lambda (W, function w -> Lambda (W, function w' -> Bicond (prop w, prop w')))))
[("whether","",["whether"])];;

let whether_c = whether_c_at PS @ whether_c_at S;;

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
      ("wonder", ["wonder"; "wonders"; "wondered"; "wondering"],      `Open) ];;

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

let agrs_prog = makelexcat
[(ProgP,Right);(K,Pos);(VP,Cat)]
(function z -> Vcs ())
[("\\emp","",["(agrs-prog)"])];;

(* Caus must keep head movement: a rightward-selecting Caus lets coordination parse but makes SOV (`the boys the cats admired') derivable *)

(* Coordination attaches at CausP, the first level where a transitive conjunct is contiguous (at VB the object is still a mover); CausPco is selected phrasally *)
let and_causp = makelexcat
[(CausP,Right);(CausP,Right);(CausPco,Cat)]
(function z -> Lambda (CF (PS, CF (S,TF)), function q ->
   Lambda (CF (PS, CF (S,TF)), function p ->
     Lambda (PS, function ee -> Lambda (S, function e ->
       Conj (naiveapply (naiveapply p ee) e, naiveapply (naiveapply q ee) e))))))
[("and","",["and";"but"]);];;

(* Participial coordination: checks one PRG per conjunct and re-emits one, so the SMC sees a single mover; the plain entry stays for coordinations with at most one marked conjunct *)
let and_causp_prg = makelexcat
(* One SPos per conjunct, each before the next selector: the SMC clash happens during the second merge *)
[(CausP,Right);(PRG,SPos);(CausP,Right);(PRG,SPos);(CausPco,Cat);(PRG,SMinus)]
(function z -> Lambda (CF (PS, CF (S,TF)), function q ->
   Lambda (CF (PS, CF (S,TF)), function p ->
     Lambda (PS, function ee -> Lambda (S, function e ->
       Conj (naiveapply (naiveapply p ee) e, naiveapply (naiveapply q ee) e))))))
[("and","",["and";"but"]);];;

(* Past-finite coordination: and_causp_prg with PST for PRG; the conjuncts share one topic time; mixed tense still composes through the plain entry *)
let and_causp_past = makelexcat
[(CausP,Right);(PST,SPos);(CausP,Right);(PST,SPos);(CausPco,Cat);(PST,SMinus)]
(function z -> Lambda (CF (PS, CF (S,TF)), function q ->
   Lambda (CF (PS, CF (S,TF)), function p ->
     Lambda (PS, function ee -> Lambda (S, function e ->
       Conj (naiveapply (naiveapply p ee) e, naiveapply (naiveapply q ee) e))))))
[("and","",["and";"but"]);];;

(* TRN absorbed per conjunct and re-emitted once, as PST and PRG are; nine combinations of form setting and TRN pattern, the all-intransitive three being the entries above *)
let and_causp_trn =
  let sem = (function _ -> Lambda (CF (PS, CF (S,TF)), function q ->
     Lambda (CF (PS, CF (S,TF)), function p ->
       Lambda (PS, function ee -> Lambda (S, function e ->
         Conj (naiveapply (naiveapply p ee) e, naiveapply (naiveapply q ee) e)))))) in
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
    [ ([], []); ([(PST,SPos)], [(PST,SMinus)]); ([(PRG,SPos)], [(PRG,SMinus)]) ]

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

let vstar_w_co = makelexcat
[(CausPco,Right);(VB,MinusJoin);(VB,Join);(DP,Right);(LvP,Cat)]
(function z ->
  Lambda (PE, function xx ->
    Lambda (PS, function ee ->
      Un (V "x",
        Impl (AtPlurPart (V "x", xx),
          Ex (V "se", Conj (AtPlurPart (V "se", ee), T (z, [V "se"; V "x"]))))))))
[("\\emp","Agent",["(voice*wco)"])];;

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

(* clause coordination at ST, where both conjuncts are complete: `when' without its temporal conjunct (D49's entry) *)
let and_clause =
  List.concat_map (fun t1 -> List.concat_map (fun t2 ->
    makelexcat [(ST,Right);(ST,Right);(ST,Cat)]
      (function _ -> Lambda (t1, function phi -> Lambda (t2, function psi ->
         Conj (existential_closure_top psi, existential_closure_top phi))))
      [("and","",["and";"but"])]) cond_shapes) cond_shapes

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

(* clause-initial `but' and `and': each takes a finished clause and returns it; the link to prior discourse is not modelled *)
let but_front =
  List.concat_map (fun t -> makelexcat [(ST,Right);(ST,Cat)] (function _ -> Lambda (t, function psi -> psi))
    [("but","",["but"]); ("and","",["and"])]) (cond_shapes @ [TF])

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
             Conj (naiveapply (naiveapply psi ee) s, Ex (i, Conj (T ("Tau", [s; i]), rel i)))))))
        [(word, "", [word])])
      temporal_adverbs)
    [PS; S]
  @ List.concat_map (fun (word, rel) ->
      makelexcat [(ST,Right);(ST,Cat)] (function _ -> Lambda (TF, function phi -> front_closed rel phi)) [(word, "", [word])])
    temporal_adverbs

(* D125: `at last', `at once': D110's relation, after the contextual time; finality and immediacy are not modelled *)
let at_temporal_rel i = T ("Prec", [V "ithen"; i])
let at_temporal_noun = makelexcat [(TmpX,Cat)]
  (function _ -> Lambda (S, function e -> let i = V "i_adv" in Ex (i, Conj (T ("Tau", [e; i]), at_temporal_rel i))))
  [("last","",["last"]); ("once","",["once"])]
let at_temporal =
  makelexcat [(TmpX,Right);(AdvP,Cat)] (function _ -> Lambda (CF (S,TF), function p -> p)) [("at","",["at"])]
(* the fronted order, overt so only its sentences pay: `last'/`once' takes the clause on its right, `at' takes that *)
let at_temporal_front =
  List.concat_map (fun ev ->
    makelexcat [(ST,Right);(TmpY,Cat)]
      (function _ -> Lambda (CF (ev, CF (S, TF)), function psi -> Lambda (ev, function ee -> Lambda (S, function s ->
         let i = V "i_adv" in Conj (naiveapply (naiveapply psi ee) s, Ex (i, Conj (T ("Tau", [s; i]), at_temporal_rel i)))))))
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
let tmp_nouns = ["day"; "night"; "morning"; "evening"; "winter"; "summer"; "hour"; "time"]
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
let tmp_adverbials =
  tmp_adv TmpN tmp_det_ex tmp_rel_frame [("one","",["one"])]
  @ tmp_adv TmpN tmp_det_def tmp_rel_frame [("that","",["that"]); ("this","",["this"])]
  @ tmp_adv TmpNm tmp_det_def tmp_rel_frame [("the","",["the"])]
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
          Conj (naiveapply (naiveapply psi ee) s, tmp_front_frame z det (fun k -> tmp_rel_frame s k)))))) [PS; S]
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

(* Conditional `psi if phi': Stage captures the antecedent, and Filter puts the consequent's presupposition under its at-issue content *)
let conditional =
  List.concat_map (fun t1 ->
    List.concat_map (fun t2 ->
      makelexcat
        ~herit:(Stage (fun phi_a ->
                  (* Karttunen: p -> T is T, so an unpresupposing consequent leaves nothing to filter *)
                  Filter (fun _ psi_pi -> match psi_pi with
                    | Top -> Top
                    | _ -> Impl (existential_closure_top phi_a, psi_pi))))
        [(ST,Right);(ST,Right);(ST,Cat)]
        (function z -> Lambda (t1, function phi -> Lambda (t2, function psi ->
           Impl (existential_closure_top phi, existential_closure_top psi))))
        [("if","",["if"])])
      cond_shapes)
    cond_shapes;;

(* D135: the preposed `if p, q'; D64's Filter fires because adv_front defers its clause's pi to it *)
let if_pre =
  List.concat_map (fun t1 ->
    List.concat_map (fun t2 ->
      makelexcat
        ~herit:(Stage (fun phi_a ->
                  Filter (fun _ psi_pi -> match psi_pi with
                    | Top -> Top
                    | _ -> Impl (existential_closure_top phi_a, psi_pi))))
        [(ST,Right);(AdvCl,Cat)]
        (function z -> Lambda (t1, function phi -> Lambda (t2, function psi ->
           Impl (existential_closure_top phi, existential_closure_top psi))))
        [("if","",["if"])])
      cond_shapes)
    cond_shapes;;

(* D188: Lewis's counterfactual: the consequent holds at every closest antecedent world; Closer(w, w1, w2) is w1 strictly more similar to w than w2 *)
let cf_body phi psi =
  let w = V "w_cf" and v = V "w_cf2" in
  let p = existential_closure_top phi and q = existential_closure_top psi in
  Un (w, Impl (Conj (at_world p w, Neg (Ex (v, Conj (at_world p v, T ("Closer", [world_actual; v; w]))))), at_world q w))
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
  @ makelexcat [(RC,Right);(DP,Cat);(K,Minus)]
    (function _ -> Lambda (CF (E,TF), function rc -> let xx = genplural 1 in
       PIota (xx, Un (V "x", Bicond (AtPlurPart (V "x", PV xx), person (V "x") rc)))))
    [("those","",["those";"they";"them"])]
  @ makelexcat [(RC,Right);(DP,Cat);(K,Minus);(QT,SMinus)]
    (function _ -> Lambda (CF (E,TF), function rc -> let xx = genplural 1 in
       Lambda (CF (PE,TF), function q ->
         D (Gen, PV xx, Un (V "x", Impl (AtPlurPart (V "x", PV xx), person (V "x") rc)), naiveapply q (PV xx)))))
    [("those","",["those";"they";"them"])]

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

(* Lets a relative clause reach an institutional noun (Ninst) *)
let rel_adjoin_inst = makelexcat
[(RC,Right);(Ninst,Right);(Ninst,Cat)]
(function z -> Lambda (CF (E,TF), function rc ->
   Lambda (CF (E,TF), function n ->
     Lambda (E, function x -> Conj (naiveapply n x, naiveapply rc x)))))
[("\\emp","",["(rel-adjoin-inst)"])];;

(* Nominal compounding, the parser's own choice: head(x) & E y (mod(y) & Compound-rel(x, y)), with Compound-rel uninterpreted so truth turning on it is unsettled *)
let compound_pl = makelexcat
[(Npl,Right);(N,Right);(Npl,Cat)]
(function z -> Lambda (CF (E,TF), function head ->
   Lambda (CF (E,TF), function modifier ->
     Lambda (E, function x ->
       Conj (naiveapply head x,
             Ex (V "y", Conj (naiveapply modifier (V "y"),
                              T ("Compound-rel", [x; V "y"]))))))))
[("\\emp","",["(compound-pl)"])];;

let compound_sg = makelexcat
[(N,Right);(N,Right);(N,Cat)]
(function z -> Lambda (CF (E,TF), function head ->
   Lambda (CF (E,TF), function modifier ->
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
  List.exists (fun f -> f = (ModP,Cat) || f = (ModPPI,Cat)) (snd e.Lxcn.syntactic_cat)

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
   "could"] @ Open_class.irregular_pasts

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
   "been"] @ Open_class.irregular_participles

let is_participle_form w =
  let n = String.length w in
  not (List.mem w Open_class.declared_bases) && ((n > 3 && String.sub w (n-2) 2 = "ed") || List.mem w irregular_participles)

(* Participle-only forms (`been', `given') leave the source entry or they compose as presents; syncretic forms stay, since their preterite lives there *)
let split_perfect (es : Lxcn.t list) : Lxcn.t list =
  let participle_only w = is_participle_form w && not (is_past_form w) in
  List.map (fun (e : Lxcn.t) ->
    if not (is_verb e || is_copula e) then e
    else
      let keep = List.filter (fun w -> not (participle_only w))
                   (Inflection.elements e.Lxcn.morphology) in
      if keep = Inflection.elements e.Lxcn.morphology then e
      else { e with Lxcn.morphology = infl keep }) es
  @ List.filter_map (fun (e : Lxcn.t) ->
    if not (is_verb e || is_copula e) then None
    else
      let parts = List.filter (fun w -> is_participle_form w || List.mem w Open_class.syncretic_pasts)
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

let split_past (es : Lxcn.t list) : Lxcn.t list =
  List.concat_map (fun (e : Lxcn.t) ->
    (* A head whose forms include a past must be listed here, or the split skips it silently *)
    if not (is_verb e || is_copula e || is_perfect_aux e || is_modal e || is_verb_set e) then [e]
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
     Un (V "xwh", Bicond (prop w, prop w'))))))
[("\\emp","",["(c-wh)"])];;

let c_wh = List.concat_map c_wh_at [PS; S];;

(* Head-moves TAux (an inverted auxiliary) and takes the subject as specifier; it alone projects VPQ, so only inverted clauses become questions *)

let agrs_q = makelexcat
[(TAux,CRight);(K,Pos);(VPQ,Cat)]
(function x -> Vcs ())
[("\\emp","",["(agrs-q)";]);];;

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
   @ List.map (fun w -> (w, w, [w])) ["loss"; "harm"; "damage"; "injury"; "collision"; "crash"; "accident"; "rejection"; "denial"; "misrepresentation"])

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
(function _ -> Lambda (CF (S,TF), function head -> Lambda (CF (E,TF), function modifier ->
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
(* D177: the expletive `it', vacuous as `there_dp' is; EXPL, because `explmg' is not in the English lexicon and nothing live selects EXPL but `it_ex' *)
let it_expl = makelexcat [(EXPL,Cat);(K,Minus)] (function _ -> Vcs ()) [("it","",["it"])]
let it_ex =
  List.concat_map (fun t ->
    makelexcat [(SLvPt,Right);(EXPL,Right);(SLvP,Cat)] (function _ -> Lambda (t, function p -> p)) [("\\emp","",["(it-ex)"])])
    tns_shapes

(* The pivot slot rejects every definite by selection: only bare_pl and the mass determiners project DPsl *)
let there_ex =
  List.concat_map (fun t ->
    makelexcat
      [(SLvPw,Right);(DPexpl,Right);(SLvP,Cat)]
      (function _ -> Lambda (t, function p -> p))
      [("\\emp","",["(there)"])])
    tns_shapes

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

(* D73: complement twins taking DPsl, so a bare mass object or PP complement has its existential reading; plural twins would be inert *)
let object_dpsl = to_dpsl (transvp @ prep_v @ prep_pred @ prep_n)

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
        (if List.mem (DP,Right) feats then
           (match e.Lxcn.expression with Lambda (t, g) -> Lambda (t, function y -> close (g y)) | x -> x)
         else close e.Lxcn.expression) })
    (iv1 @ transvp @ transvp_pl_trn)

(* D268: the past participle as an IngN (`persuaded by these words', `the cat wounded by the boys'): the transitive's own meaning, its patient the controller *)
let psv_n =
  List.filter_map (fun (e : Lxcn.t) ->
    let (w, feats) = e.Lxcn.syntactic_cat in
    let parts = List.filter (fun f -> is_participle_form f || List.mem f Open_class.syncretic_pasts)
                  (Inflection.elements e.Lxcn.morphology) in
    (* `had' is the perfect auxiliary's form too, and a participle twin of `have' reads `who had captured him' as an adjunct *)
    if parts = [] || List.mem "had" parts || not (List.mem (VB,Cat) feats) || not (List.mem (DP,Right) feats) then Stdlib.Option.none
    else Stdlib.Option.some { e with
      Lxcn.morphology = infl parts;
      Lxcn.syntactic_cat = (w, List.filter_map (fun f ->
          if f = (VB,Cat) then Stdlib.Option.some (IngN,Cat)
          else if f = (DP,Right) || f = (KObj,Pos) then Stdlib.Option.none else Stdlib.Option.some f) feats) })
    transvp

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
        (if List.mem (DP,Right) feats then
           (match e.Lxcn.expression with Lambda (t, g) -> Lambda (t, function y -> close (g y)) | x -> x)
         else close e.Lxcn.expression) })
    (iv1 @ transvp @ transvp_pl_trn)
let having_prf = makelexcat [(PrfN,Right);(IngN,Cat)]
  (function _ -> Lambda (CF (E, CF (S,TF)), function p -> p)) [("having","",["having"])]

(* CRight, not Right: head movement puts the participle before its case-moved object, as pp_raise does for P *)
let ing_adjoin_at ncat = makelexcat
[(IngN,CRight);(ncat,Right);(ncat,Cat)]
(function _ -> Lambda (CF (E, CF (S,TF)), function pt -> Lambda (CF (E,TF), function n ->
   Lambda (E, function x -> let s = V "s_ing" in Conj (naiveapply n x, Ex (s, naiveapply (naiveapply pt x) s))))))
[("\\emp","",["(ing-adjoin)"])];;
let ing_adjoin = ing_adjoin_at N @ ing_adjoin_at Npl

(* a particle or verbal PP on the participle's own event, `turning about', `sending for a leech' *)
let ing_mod_at cat = makelexcat [(cat,Right);(IngN,Right);(IngN,Cat)]
  (function _ -> Lambda (CF (S,TF), function m -> Lambda (CF (E, CF (S,TF)), function p ->
     Lambda (E, function x -> Lambda (S, function s -> Conj (naiveapply (naiveapply p x) s, naiveapply m s))))))
  [("\\emp","",["(ing-mod)"])]
(* an adverb before the participle, `slightly hissing': adv_adjoin_pre's order on the participle's own event *)
let ing_adv_pre = makelexcat [(IngN,Right);(AdvP,Right);(IngN,Cat)]
  (function _ -> Lambda (CF (E, CF (S,TF)), function p -> Lambda (CF (S,TF), function m ->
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

(* D266: a depictive adjective after the VP (`fell dead', `found the nest empty'), a state of the subject or the object whose time overlaps the event's *)
let patient_of s = let x = gensingular 1 in Iota (x, T ("patient", [s; V x]))
let mentions sub str = let n = String.length sub and m = String.length str in
  let rec go i = i + n <= m && (String.sub str i n = sub || go (i + 1)) in go 0
let depictive_at needs_patient holder = makelexcat [(APred,Right);(VB,Right);(VB,Cat)]
  (function _ -> Lambda (CF (S,TF), function a -> Lambda (CF (S,TF), function q ->
     Lambda (S, function s -> let st = V "s_dep" and i = V "i_dep" and i1 = V "i_dep1" and i2 = V "i_dep2" in
       (* the object's depictive needs a VP with an object; an intransitive's has no patient to hold the state *)
       if needs_patient && not (mentions "patient(" (try readableLF (naiveapply q s) with _ -> "")) then Uncomposed else
       (* adjectives only: a raised PP relates the state to a second argument, and the VP already takes the PP itself *)
       if mentions "s_dep," (try readableLF (naiveapply a st) with _ -> "s_dep,") then Uncomposed else
       Conj (naiveapply q s, Ex (st, Conj (Conj (naiveapply a st, T ("Holder", [st; holder s])),
         Ex (i, Ex (i1, Ex (i2, Conj (Conj (T ("Tau", [s; i1]), T ("Tau", [st; i2])),
           Conj (T ("SubInt", [i; i1]), T ("SubInt", [i; i2])))))))))))))
  [("\\emp","",["(depictive)"])]
let depictive = depictive_at false agent_of @ depictive_at true patient_of

(* D268: a fronted free participle, `seeing this the man put a halter on him': pp_front's site, with ing_vadjoin's control by the clause's agent *)
let ing_front =
  List.concat_map (fun ev -> makelexcat [(ST,Right);(IngN,Right);(ST,Cat)]
    (function _ -> Lambda (CF (ev, CF (S,TF)), function psi -> Lambda (CF (E, CF (S,TF)), function pt ->
       Lambda (ev, function ee -> Lambda (S, function s ->
         Conj (naiveapply (naiveapply psi ee) s, Ex (V "s_ing", naiveapply (naiveapply pt (agent_of s)) (V "s_ing"))))))))
    [("\\emp","",["(ing-front)"])]) [PS; S]

(* a purpose infinitive, `came to break into a house': the controlled property holds in the event's goal worlds (Pur) *)
let purp_adjoin_at sel =
  (* D232: Defer holds the infinitive's abstracted presupposition past the VB, so the subject, the controller, saturates it *)
  List.concat_map (fun ev -> makelexcat ~herit:Defer [(sel,Right);(VB,Right);(VB,Cat)]
    (function _ -> Lambda (CF (E, CF (ev, CF (S,TF))), function inf -> Lambda (CF (S,TF), function q ->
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
    let parts = List.filter (fun w -> is_participle_form w || List.mem w Open_class.syncretic_pasts)
                  (Inflection.elements e.Lxcn.morphology) in
    if parts = [] then Stdlib.Option.none
    else Stdlib.Option.some { e with Lxcn.morphology = infl parts;
      Lxcn.syntactic_cat = (w, List.map (fun f -> if f = (VB,Cat) then (VBpass,Cat) else f)
                                 (List.filter (fun f -> f <> (KObj,Pos)) feats) @ [(PSV,SMinus)]) })
    (transvp @ transvp_pl)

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
  (function _ -> Lambda (CF (S,TF), function pt -> Lambda (CF (S,TF), function q ->
     Lambda (S, function e -> Conj (naiveapply q e, naiveapply pt e)))))
  [("\\emp","",["(part-adjoin-pass)"])]
  @ List.concat_map (fun ty -> makelexcat [(PartP,Right);(VBpass,Right);(VBpass,Cat)]
  (function _ -> Lambda (CF (S,TF), function pt -> Lambda (CF (ty, CF (S,TF)), function q ->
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

let tns_pres_pass = tns_entry [(PassP,Right);(TP,Cat)] ["(tns-pass)"] deictic_pres false
let tns_past_pass = tns_entry [(PassP,Right);(PST,SPos);(TP,Cat)] ["(tns-past-pass)"] deictic_past false

(* Pronoun variables carry an x prefix: read_type types a variable by its first character (s event, i interval), so an unprefixed `she' would be an event *)

(* A free pronoun is a free variable; the evaluator rejects it unless the assignment supplies it, as a deictic requires *)
let pro_sg = makelexcat
[(DP,Cat);(K,Minus)]
(function z -> V z)
[("he","xhe",["he"]);("she","xshe",["she"]);("it","xit",["it"]);
 ("him","xhim",["him"]);("her","xher",["her"]);
 (* `I'/`me' share xspeaker and `you'/`thee' xaddressee: the grammar draws no case distinction *)
 ("I","xspeaker",["i";"I"]);("me","xspeaker",["me"]);
 ("you","xaddressee",["you"]); ("thee","xaddressee",["thee"]);
 (* `this' as a pronoun is deictic like `it'; as a determiner it spells the definite, with its proximity not modelled *)
 ("this","xthis",["this"])];;

(* `I' takes the bare present form, so the subject discharges the present head's check, not a person claim *)
let pro_sg_agr = makelexcat
[(DP,Cat);(SG3,SMinus);(K,Minus)]
(function z -> V z)
[("I","xspeaker",["i";"I"])];;

(* D121: `I' owing NSG3, which only the singular `don't'/`do' checks; D66's full person split is not built *)
let pro_nsg3 = makelexcat
[(DP,Cat);(NSG3,SMinus);(K,Minus)]
(function z -> V z)
[("I","xspeaker",["i";"I"])];;

(* Case is not enforced: one (K,Minus) serves both positions, so `him relaxed' parses *)
let pro_pl = makelexcat
[(DP,Cat);(K,Minus)]
(function z -> PV z)
[("they","xxthey",["they"]);("them","xxthem",["them"]);
 ("we","xxspeakers",["we"]);("us","xxspeakers",["us"]);
 (* `you' is number-ambiguous and has both the singular entry and this plural one *)
 ("you","xxaddressees",["you"])];;

(* Reflexives have their own category RFL, which only object positions select, so Voice cannot bind its own external argument (`himself admired the lion') *)
let refl_sg = makelexcat
[(RFL,Cat);(K,Minus);(RFLX,SMinus)]
(function z -> V "xrefl")
[("himself","",["himself"]);("herself","",["herself"]);("itself","",["itself"])];;

(* First- and second-person reflexives are absent: they need a person feature the fragment lacks *)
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
let and_dp =
  List.concat_map (fun (ta, tb) -> makelexcat [(DP,RightO);(KObj2,Pos);(DP,RightO);(KObj,Pos);(DP,Cat);(K,Minus)]
    (function _ -> Lambda (tb, function b -> Lambda (ta, function a -> sum_term a b)))
    [("and","",["and"])]) [(E,E); (E,PE); (PE,E); (PE,PE)]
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

(* Double object (`gave him this advice'): the recipient lands first and precedes the theme; one entry per number of recipient and theme (D114) *)
let ditrans = List.concat_map (fun (tr, tx) -> makelexcat
[(DP,Right);(KObj,Pos);(DP,Right);(KObj2,Pos);(VB,Cat)]
(function z -> Lambda (tr, function r -> Lambda (tx, function x ->
   Lambda (S, function s -> Conj (Conj (T (z,[s]), T ("patient",[s;x])), T ("To",[s;r]))))))
[("give","give",["give";"gives";"gave";"given";"giving"]); ("send","send",["send";"sends";"sent";"sending"]);
 ("bring","bring",["bring";"brings";"brought";"bringing"]); ("show","show",["show";"shows";"showed";"shown";"showing"]);
 ("tell","tell",["tell";"tells";"told";"telling"]); ("teach","teach",["teach";"teaches";"taught";"teaching"]);
 ("promise","promise",["promise";"promises";"promised";"promising"]); ("sell","sell",["sell";"sells";"sold";"selling"]);
 ("spare","spare",["spare";"spares";"spared";"sparing"]);
 (* D269: `provide him a handle' *)
 ("provide","provide",["provide";"provides";"provided";"providing"])]) [(E,E); (E,PE); (PE,E); (PE,PE)];;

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

(* Mass noun: a predicate of quantities, like n_sg; mass/count lives in the category, and so in which determiners reach it (Link 1983) *)
let n_mass = makelexcat
[(Nmass,Cat)]
(function z -> (Lambda (E , function  x -> T (z,[x]))))
([("beer","beer",["beer"]);("water","water",["water"]);("wine","wine",["wine"]);
 ("gold","gold",["gold"]);("mud","mud",["mud"]);("rice","rice",["rice"]);
 ("gunk","gunk",["gunk"]);("furniture","furniture",["furniture"]);] @ Open_class.n_mass_rows);;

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

(* Universal packager (Bach 1986): a null head turning a mass noun into a count noun of its conventional portions, Portion(x,y); what fixes the portion is not modelled *)
let packager = makelexcat
[(Nmass,Right);(N,Cat)]
(function _ -> Lambda (CF (E,TF), function p ->
   Lambda (E, function x ->
     (* a fixed bound name, not a gensym: a fresh variable per application stops identical chart items merging *)
     let ym = V "y_pkg" in
     Ex (ym, Conj (apply p ym, T ("Portion", [x; ym]))))))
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

let agents_of_pl s = let xx = genplural 1 in
  PIota (xx, Ex (PV "ss_ctl", Conj (T ("cause", [PV "ss_ctl"; s]),
    Un (V "x", Bicond (AtPlurPart (V "x", PV xx),
      Ex (V "se", Conj (AtPlurPart (V "se", PV "ss_ctl"), T ("Agent", [V "se"; V "x"]))))))))

(* D165, White & Rawlins 2018 (29): the result's runtime begins where the setting's ends, in each world the setting lies in; vacuous for an untensed setting *)
let result_located s r =
  let i = V "i_res" and j = V "i_res2" and w = V "w_res" in
  Conj (Un (i, Impl (T ("Tau", [s; i]), Ex (j, Conj (T ("Tau", [r; j]), T ("Meets", [i; j]))))),
        Un (w, Impl (T ("Wld", [s; w]), T ("Wld", [r; w]))))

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

(* D238: `promise to V', subject control: the promiser, by D8's holder description, does V in every fulfilment world *)
let promise_to = makelexcat [(ToC,Right);(VB,Cat);(ATT,SMinus)]
  (function z -> Lambda (CF (E, CF (S, CF (S, TF))), function p -> Lambda (S, function s ->
     let w = V "w" and ee2 = V (genevent 1) and e2 = V (genevent 1) in
     Conj (T (z, [s]), Un (w, Impl (T ("Ful", [s; w]),
       Ex (ee2, Ex (e2, Conj (naiveapply (naiveapply (naiveapply p (agent_of s)) ee2) e2, T ("Wld", [e2; w]))))))))))
  (* D249: the commissive `agree to V' on promise's entry *)
  [("promise", "promise", ["promise"; "promises"; "promised"; "promising"]); ("agree", "agree", ["agree"; "agrees"; "agreed"; "agreeing"])]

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

let () = open_class := [register_open_class]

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
  @ voice_hm @ vstar_hm @ vstar_w_hm @ agentive_dpsl @ the_ref_pl @ caus @ numeral @ prep_v @ prep_pred @ prep_pred_pl @ apred_raise @ pp_raise
  @ pp_adjoin @ adv_manner @ adv_temporal @ adv_particle @ adv_adjoin @ part_adjoin @ adv_adjoin_pre @ every_nostore @ every_qtop @ q_top @ bare_pl @ bare_pl_gen @ numeral_adn @ the_ref_pl_num @ a_nostore @ of_part @ one_part @ some_nostore @ some_pl @ no_sg @ no_pl @ no_obj @ no_obj_pl @ only_dp @ only_dp_qt @ only_dp_pl @ n_sg @ n_pl @ adj_pl @ adj_mass
  @ prep_n @ prep_n_pl @ pp_adjoin_n @ pp_adjoin_npl @ pp_adjoin_nmass @ proper_name
  @ group_atom_name @ group_atom_name_g @ the_inst_g @ voice_const @ voice_std @ voice_std_dp @ voice_dec @ proper_name_rh @ voice_hab @ usually @ from_time_to_time @ tmp_names @ tmp_stative @ sign_inst @ sign_basic @ fire_inst @ fire_basic @ reject_inst @ deny_inst @ decide_inst @ decide_inst_pl @ n_inst @ the_inst @ n_inst_pl @ the_inst_pl @ the_inst_dist @ inst_nouns
  @ comp_that @ whether_c @ attitude_q @ attitude_q_pl @ do_support @ never_pl @ never_sg @ do_support_sg @ do_support_pres @ do_support_pres_sg @ do_support_pres_nsg3 @ do_support_2w @ wont @ not_do @ do_q @ do_q_pres @ agrs_neg @ tns @ agrs_t @ and_tp_atb @ agrs_t_co @ agrs_wh_co @ tns_aux @ neg_aux
  (* Stative twins only for LvP selectors (neg_head and agrs_t select TP, the progressive tense heads ProgP); stative_twin_overt raises on a wrong member *)
  @ perf_have @ perf_have_inf @ stative_twin_overt perf_have @ stative_twin_overt perf_have_inf
  (* The modals need stative twins too, or a modal cannot reach a copular (SLvP) clause *)
  @ modal_nec @ modal_ought @ modal_poss @ modal_cannot @ stative_twin_overt modal_nec @ stative_twin_overt modal_poss @ stative_twin_overt modal_cannot
  @ modal_might @ stative_twin_overt modal_might @ modal_poss_perf
  (* `modal_nec_neg' selects NegL, not LvP, so it has no stative twin; `not_low''s twin carries SLvP *)
  @ modal_nec_neg @ not_low @ stative_twin_overt not_low
  @ pro_ctrl @ to_ctrl @ want_at @ voice_hm_att @ pro_imp @ jus @ jus_neg @ voc_my @ vocative @ pray_imp @ to_oc @ to_oc_pl @ oc_directive @ oc_permission @ oc_compel @ oc_deploy @ inform_c @ inform_root @ not_to_oc @ not_to @ want_at_neg @ in_order_to @ at_temporal_noun @ at_temporal @ at_temporal_front @ being_pred @ being_nominal @ tmp_noun @ tmp_while @ tmp_mods @ tmp_adverbials @ tmp_front @ adv_there @ there_front @ what_free @ pro_rel @ quant_pronouns
  @ that_cp @ attitude_cp @ attitude_cp_pl @ attitude_bare @ attitude_bare_pl @ quote_tag @ inv_tag @ that_cp_closed @ whether_c_closed @ attitude_bare_closed @ attitude_bare_closed_pl @ quote_formula @ quote_formula_tag @ quote_formula_vb @ agrs_q @ c_q @ wh_dp @ wh_dp_obj @ agrs_wh @ c_wh
  @ to_ecm @ stative_twin_overt to_ecm @ for_ecm @ want_ecm @ predict_ecm
  @ pro_ctrl_pl @ to_ctrl_pl @ vstar_hm_att
  @ intend_at @ intend_at_neg @ intend_at_coll @ holder_coll @ intend_that @ adv_intentionally @ int_adjoin @ setting_at @ setting_at_pl @ setting_at_neg @ persuade_at @ res_comp @ decide_that @ stit_it @ stit_to @ stit_see @ the_evp @ prevent_ev @ promise_that @ promise_to @ decide_inst_to
  @ holder_v @ holder_num @ statv_selectors @ not_do_v @ do_support_statv
  @ the_dist @ agrs_neg_ks
  @ unit_n @ bound_lm @ bound_at @ share_n @ share_of @ share_in @ share_the @ cmp_equals
  @ cmp_dir true @ cmp_dir false @ cmp_or @ cmp_at @ cmp_differs @ cmp_from @ cmp_is
  @ cat_n @ cat_the @ cat_equals @ cat_from @ cat_differs @ category_values
  @ mom_word @ mom_the
  @ range_between @ range_and @ range_nolm
  @ to_inf @ stative_twin_overt to_inf @ able_at false @ able_at true @ about_to @ be_able
  @ max_all @ the_ref_pl_bare @ max_all_unfloated @ max_alone @ vstar_max @ compound_pl @ compound_sg @ prog_are @
  (* agrs_prog is excluded: it would let a progressive bypass tense *) and_causp @ and_causp_prg @ and_causp_past @ and_causp_trn @ vstar_co @ vstar_w_co @ voice_co_sg
  @ rel_op @ relativizer @ relativizer_sg @ rel_adjoin @ rel_adjoin_pl @ rel_adjoin_inst
  @ conditional @ cf_if @ unless_clause @ though_clause @ when_clause @ seq_clause @ and_clause @ or_clause @ or_either @ either_head @ adv_modal @ when_pre @ seq_pre @ adv_front @ pp_front @ ing_front @ but_front @ temporal_front @ because_clause @ because_vp @ iv_set @ caus_set @ vstar_set @ vstar_w_set @ pp_adjoin_set
  @ n_mass @ n_mass_pl @ packager @ a_piv @ bare_mass @ bare_mass_gen @ the_ref_mass
  @ voice_hm_trn
  @ stative_dpsl @ object_dpsl @ ing_n @ ing_adjoin @ ing_mod @ ing_vadjoin @ depictive @ ing_vadjoin_pre @ purp_adjoin @ caus_pass @ voice_pass @ caus_pass_open @ voice_pass_open @ pp_adjoin_pass @ part_adjoin_pass @ pass_close @ by_agent @ by_agent_q @ pass_by @ pass_by_q @ pass_be @ tns_pres_pass @ tns_past_pass @ bare_pl_piv @ bare_mass_piv @ sc_head @ sc_head_sg @ be_there @ there_dp @ there_ex @ n_ev @ compound_ev @ a_ev @ the_ev @ cause_ev @ oc_cause @ sc_exist @ adv_tmp @ sc_temporal @ be_there_inf @ sc_adj_that @ be_it @ it_expl @ it_ex @ apred_raise_sl @ be_pred_sl
  @ pro_sg @ pro_sg_agr @ pro_nsg3 @ pro_pl @ refl_sg @ refl_pl @ transvp_refl @ transvp_refl_pl @ ditrans @ and_dp @ and_n @ and_gq
  @ voice_refl @ vstar_refl @ vstar_w_refl
  @ poss_sg @ poss_pl @ poss_their_sg @ poss_their_pl @ poss_mass @ bare_defs @ all_pl @ all_mass @ name_poss @ air_canada @ behalf @ own_mod @ poss_own @ prf_n @ psv_n @ having_prf @ if_pre @ in_vain
  @ each_other @ prep_v_pl @ prep_v_recip @ prep_v_refl @ by_self @ prep_v_refl_pl @ vstar_recip @ vstar_w_recip @ vstar_recip_obj @ transvp_pl_trn @ vstar_hm_t @ vstar_w_hm_t @ vstar_co_t @ vstar_w_co_t @ adj_pred @ adj_atom @ than_p @ than_raise @ comp_adj @ comp_bare @ comp_attr @ adv_comp @ adj_deg @ adj_deg_than @ more_less @ very_adj @ adv_deg @ very_adv @ deg_attr @ very_w @ so_quite @ part_deg @ much_part @ be_atom @ be_pred @ be_nominal @ be_nominal_a @ be_nominal_pl @ pred_a @ be_eq @ holder_star @ holder_star_w @ holder_sg @ and_apred @ and_statp_cum @ holder_star_co @ holder_star_w_co @ transvp_recip))))) @ pass_part;;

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
