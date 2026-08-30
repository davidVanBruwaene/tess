(* utility functions for computational linguistics class 2009 *)

(* the function range helps with getting lists of state names *)
(* i.e. List.fold_left (fun set elt -> IntSet.add elt set) IntSet.empty (range 0 10) *)
let range start finish = 
  let rec rangeAux current =
    match (finish-current) with
	0 -> [current]
      | _ -> current::(rangeAux (current+1))
  in
    if finish < start
    then []
    else  rangeAux start;;

(* back and forth from characters to string to char lists *)
let explode s =
  let rec explode s i = if i< String.length s
  then s.[i]::(explode s (i+1))
  else []
  in (explode s 0);;

(* 4.01 -> 5.x: strings became immutable in 4.06, so String.create/String.set are gone.
   Bytes is the mutable counterpart; behaviour is identical. *)
let implode l =
  begin
    let v = Bytes.create (List.length l) in
      for i = 0 to ((List.length l)-1) do
	Bytes.set v i (List.nth l i)
      done; Bytes.to_string v
  end;;

(* divides a string s into a list of substrings at the points where it finds any of the *)
(* characters on the `splitters' list *)
(* example: lex "hello out there"   --->    ["hello"; "out"; "there"] *)
let split_on splitters s =
  let rec tok remainingchars most_recent_word_accumulator = match remainingchars,most_recent_word_accumulator with
    [], w -> [implode (List.rev w)]
    | (c::cs), w ->
	if (List.mem c splitters)
	then (implode (List.rev w))::(tok cs [])
	else tok cs (c::w)
  in
  tok (explode s) [];;

let split x = List.map (String.make 1) (explode x)
;;
let split_ws = split_on [' ';'\t';'\n']
;;
let split_plus = split_on ['+']
;;
(* lex, a low-performance lexer *)
let lex = (fun y->List.filter (fun x-> not(x="")) (split_ws y));;

(*return string consisting of everything until the first space*)
let uptospace = fun s -> List.hd (lex s);;

(* adds a space between list items but not at beginning r end *)
let space x y = match (x,y) with
    "",y -> y
  | x,"" -> x
  | x,y -> x^" "^y;;

(*removes all spaces from a string*)
let no_space x = implode (List.filter (function x -> not (x = ' ')) (explode x));; 

(*string list to space-separated string*)
let collapsetostring = fun x -> List.fold_left space "" x;;

(*concatenate without adding spaces *)
let nspace x y = match (x,y) with
    "",y -> y
  | x,"" -> x
  | x,y -> x^y;;

(*concatenate with underscores spaces *)
let underspace x y = match (x,y) with
    "",y -> y
  | x,"" -> x
  | x,y -> x^"_"^y;;

(*string list to contiguous string*)
let joinstring = fun str -> List.fold_left nspace "" str;;

(*remove all spaces*)
let nospace = fun x -> joinstring (lex x);;

let concat x y = match (x,y) with
    "",y -> y
  | x,"" -> x
  | x,y -> x^y;;

(*remove punctuation and spaces*)
let  justletters = fun str ->
let punc = ['(';')';'[';']';',';'.';'-';':';' ';';';'*';'&';'^';'%';'$';'#';'@';'!';'+';'=';'`';'_';'"';'<';'>';'{';'}';'?';'|';'\'';'/'] in 
 implode (List.filter (function ch -> (not (List.mem ch punc))) (explode str));;
let underspacenopunc x y = match (x,y) with
    "",y -> (justletters y)
  | x,"" -> x
  | x,y -> x^"_"^(justletters y);;
let underscorejustletters = fun str ->
List.fold_left underspacenopunc "" (lex str);; 

(*for cycling through lists*)
let rotate_list lst = List.rev ((List.hd lst)::(List.rev (List.tl lst)));;


(*remove outside brackets*)
let stripbrac = fun str ->
  let brac = ['[';']'] in
  let checkbrac = fun s -> 
if List.mem (List.hd (explode s)) brac
then implode (List.tl (explode s))
else s in
implode (List.rev (explode (checkbrac (implode (List.rev (explode (checkbrac str)))))));;

(*remove outside punctuation*)
let stripunc = fun str ->
  let brac = ['(';')';'[';']';'{';'}';'<';'>';'|';'-';'^'] in
  let checkbrac = fun s -> 
if List.mem (List.hd (explode s)) brac
then implode (List.tl (explode s))
else s in
implode (List.rev (explode (checkbrac (implode (List.rev (explode (checkbrac str)))))));;

(* take the stuff before position k *)
let initial inputString k = 
  let rec initialAux sofar remaining k = match (k,remaining) with
      0,_ -> List.rev sofar
    | n,[] -> List.rev sofar (* ran out of sequence before k was zero *)
    | n,r::rs -> initialAux (r::sofar) rs (k-1)
  in initialAux [] inputString k;;
 
(* take the stuff following position k *)
let rec after inputString k = match (inputString,k) with
    ([],_) -> []
  | (blah,0) -> blah
  | (x::xs,n) -> after xs (n-1);;

(* apply the one-place function f to an argument x *)
(* as a side effect, print out the time it took *)
let time f x =
(*   let time0 = (Unix.times()).Unix.tms_utime in *)
  let time0 = Sys.time () in
  let result = f x in
  let time1 = Sys.time ()in
(*  let time1 = (Unix.times()).Unix.tms_utime in *)
  Printf.printf "%2.2f seconds\n" ((time1 -. time0));
  result;;

let write_file fname str =
  let oc = open_out fname in
    begin
      output_string oc str;
      close_out oc
    end;;

let fold_file filename f initial =

  (* return a pair with the property that if the first component is true *)
  (* then the second component is a good line of input. Otherwise, we ran out of lines *)
  let nextline channel =
    try
      true,(input_line channel)
    with End_of_file -> false,""  in
  let rec repeat chan opr sofar = match (nextline chan) with
      (true,line) -> repeat chan opr (opr line sofar)
    | (false,_) -> sofar   in
  let infile = open_in filename in
  let result = repeat infile f initial in
  let _ = close_in infile in
    result;;

let outputgrammar oc = List.map
  (function r ->
     begin
       output_string oc (Stdlib.fst r);
       output_string oc " & $\\rightarrow$ & ";
       (List.iter (function x -> output_string oc (x^" & ")) (Stdlib.snd r));
       output_string oc "\\\\ \n"
     end)

(*tree stuff*)
type tree =  Leaf of string | Node of string * tree list
;;

let rec listleaves = fun trls -> 
 match  trls with
Node (parent,children)::moretrees -> List.append (listleaves children)  (listleaves moretrees) |
Leaf child::rest->child::(listleaves rest) |
[]->[];;

(*from John Hale*)
let crossproduct l1 l2 = List.rev (List.fold_left (fun prev1 cur1 ->
				 List.fold_left (fun prev2 cur2 ->
						   (cur1,cur2)::prev2) prev1 l2) [] l1)
;;


(*For triples*)
let tr_fst = function 
| ( a , _ , _ ) -> a;;

let tr_snd = function
| ( _ , b , _ ) -> b;;

let tr_thrd = function
| ( _ , _ , c ) -> c;; 
