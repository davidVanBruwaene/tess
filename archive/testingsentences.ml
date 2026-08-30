
let test = fun grammar (sentence: string) filename -> 
print_endline "****************************************************************************";
print_endline ("Input: `"^sentence^"'.");
(try  writetree ("trees/"^filename^".dot") (List.hd (ndparser grammar sentence)); print_endline "Tree produced." with x-> print_endline ("No tree produced."))
;
(try  lftotex (ndinterpreter grammar sentence) ("texcode/"^filename^".tex"); print_endline "TeX code produced." with x-> print_endline ("No TeX code produced."))
;
(try lfofstringfromgrammar sentence grammar with x->
print_string "No LF produced.")
;
print_newline (); 
print_string "**********************************************************************************"
;;


let logform = fun grammar sentence -> lfofstringfromgrammar sentence grammar
;;
