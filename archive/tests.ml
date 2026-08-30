(******************************************************************************)
(*Load Grammar*****************************************************************)


#use "/Users/davidvanbruwaene/Documents/versions/cornell_head/branches/cornell_phd_complete_working/externals/ocaml/grammars/grammatical_non_distributivity.ml";;



let in_production = [
(*0*)  "will have (perf) (v->y) (x)  (voice) (agro) relax  the friendly solipsist";
(*1*)  "(ip) (x) (agrs) (voice) relax the friendly solipsist";
(*2*) "meet (lapplio) (SubVoice) (subagrio) (with)  the girl the boy";
(*3*) " (agrs) (voice) relax the friendly solipsist";
(*4*) " (voice) relax the friendly solipsist";
(*5*) "(x) (agrs) (voice) relax the friendly solipsist";
(*6*) "(ip) (agrs) (voice) relax the friendly solipsist";
(*7*) 
(*8*) 
(*9*) 
(*10*)   
(*11*)
(*12*)
(*13*)
(*14*) 
(*15*) 
(*16*) 
(*17*) 
(*18*) 
(*19*) 
(*20*) 
(*21*) 
(*22*) 
(*23*) 
(*24*) 
(*25*) 
(*26*)
(*27*)
(*28*) 
(*29*) 
(*30*) 
(*31*) 
(*32*) 
(*33*) 
(*34*)
(*35*) 
];;

testall lexicon in_production "in_production";;

let te = List.hd (simp_logform lexicon "(ip) (agrs) (voice) relax the friendly solipsist");;

apply te (Lambda (E,function x -> T ("",[x])));;


