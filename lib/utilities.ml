let range start finish = 
  let rec rangeAux current =
    match (finish-current) with
	0 -> [current]
      | _ -> current::(rangeAux (current+1))
  in
    if finish < start
    then []
    else  rangeAux start;;

let explode s =
  let rec explode s i = if i< String.length s
  then s.[i]::(explode s (i+1))
  else []
  in (explode s 0);;

let implode l =
  begin
    let v = Bytes.create (List.length l) in
      for i = 0 to ((List.length l)-1) do
	Bytes.set v i (List.nth l i)
      done; Bytes.to_string v
  end;;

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
let lex = (fun y->List.filter (fun x-> not(x="")) (split_ws y));;

let uptospace = fun s -> List.hd (lex s);;

let space x y = match (x,y) with
    "",y -> y
  | x,"" -> x
  | x,y -> x^" "^y;;

let no_space x = implode (List.filter (function x -> not (x = ' ')) (explode x));; 

let collapsetostring = fun x -> List.fold_left space "" x;;

let nspace x y = match (x,y) with
    "",y -> y
  | x,"" -> x
  | x,y -> x^y;;

let underspace x y = match (x,y) with
    "",y -> y
  | x,"" -> x
  | x,y -> x^"_"^y;;

let joinstring = fun str -> List.fold_left nspace "" str;;

let nospace = fun x -> joinstring (lex x);;

let concat x y = match (x,y) with
    "",y -> y
  | x,"" -> x
  | x,y -> x^y;;

let  justletters = fun str ->
let punc = ['(';')';'[';']';',';'.';'-';':';' ';';';'*';'&';'^';'%';'$';'#';'@';'!';'+';'=';'`';'_';'"';'<';'>';'{';'}';'?';'|';'\'';'/'] in 
 implode (List.filter (function ch -> (not (List.mem ch punc))) (explode str));;
let underspacenopunc x y = match (x,y) with
    "",y -> (justletters y)
  | x,"" -> x
  | x,y -> x^"_"^(justletters y);;
let underscorejustletters = fun str ->
List.fold_left underspacenopunc "" (lex str);; 

let rotate_list lst = List.rev ((List.hd lst)::(List.rev (List.tl lst)));;

let stripbrac = fun str ->
  let brac = ['[';']'] in
  let checkbrac = fun s -> 
if List.mem (List.hd (explode s)) brac
then implode (List.tl (explode s))
else s in
implode (List.rev (explode (checkbrac (implode (List.rev (explode (checkbrac str)))))));;

let stripunc = fun str ->
  let brac = ['(';')';'[';']';'{';'}';'<';'>';'|';'-';'^'] in
  let checkbrac = fun s -> 
if List.mem (List.hd (explode s)) brac
then implode (List.tl (explode s))
else s in
implode (List.rev (explode (checkbrac (implode (List.rev (explode (checkbrac str)))))));;

let initial inputString k = 
  let rec initialAux sofar remaining k = match (k,remaining) with
      0,_ -> List.rev sofar
    | n,[] -> List.rev sofar
    | n,r::rs -> initialAux (r::sofar) rs (k-1)
  in initialAux [] inputString k;;
 
let rec after inputString k = match (inputString,k) with
    ([],_) -> []
  | (blah,0) -> blah
  | (x::xs,n) -> after xs (n-1);;

let time f x =
  let time0 = Sys.time () in
  let result = f x in
  let time1 = Sys.time ()in
  Printf.printf "%2.2f seconds\n" ((time1 -. time0));
  result;;

let write_file fname str =
  let oc = open_out fname in
    begin
      output_string oc str;
      close_out oc
    end;;

let fold_file filename f initial =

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

let tr_fst = function 
| ( a , _ , _ ) -> a;;

let tr_snd = function
| ( _ , b , _ ) -> b;;

let tr_thrd = function
| ( _ , _ , c ) -> c;; 
