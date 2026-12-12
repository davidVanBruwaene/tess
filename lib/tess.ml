(* TESS (Type-Evaluating Semantic System): minimalist parser and semantic interpreter with QR, asymmetric Davidsonian LF and Cooper storage after Kobele/Stabler *)
open Utilities

let outputfilex = try Sys.getenv "TESS_LATEX_DIR" with Not_found -> "lateximages/"
;;
let preamble = "\\documentclass[12pt,draft]{article}
\\usepackage{formalsemantics}
\\begin{document}
"
;;
let enddoc = "
\\end{document}"
;;

(*Categorical features/selectors*)
type selectee =  
  (* reciprocal DP: its own category so a preposition can select it without selecting every DP *)
  | RDP
  (* reciprocal licensor; not `R', which `expression' already uses for the restricted quantifier *)
  | RCP
  (* reflexive category and licensor: only object positions select RFL, so Principle A holds in the derivation; one reflexive per clause *)
  | RFL
  | RFLX
  (* plural reflexive licensor, checked only by the PE-typed Voice* (RFLX only by the E-typed Voice), so reflexive and binder agree in number *)
  | RFLXP
  (* mass noun: non-atomicity is stated by category, not in the model, where an atomless entity makes distributive predication vacuously true *)
  | Nmass
  (* perfect projection and participle licensee; PRF is separate from PST because regular participles are syncretic with the preterite (split_perfect) *)
  | PerfP
  | PRF
  (* modal projection below tense, relative to the VP event, so every modal is root (Hacquard 2010); there is no epistemic position *)
  | ModP
  (* bare-infinitive licensee, checked only by the modals; split_infinitive adds the twin entry *)
  | INF
  (* `was able to' (Hacquard 2009): infinitival `to', the projection of `able', and a perfective licensee checked only by the past modal tense head *)
  | ToP
  | AblP
  | PFV
  (* tensed clause headed by an auxiliary; only neg_aux selects it, so `not' follows only an overt auxiliary *)
  | TAux
  (* modals that outscope negation, and the low `not' they take instead (Iatridou & Zeijlstra 2013; D6) *)
  | ModPPI
  | NegL
  (* subject control (D8): control `to' denoting a property, PRO's licensee, and an attitude root checked only by singular Voice *)
  | ToC
  | PRO
  | ATT
  | CP
  (* stage-level stative chain: a predicative PP counts as stage-level and every adjective as individual-level, which is wrong for `busy' *)
  | APredSL
  | StatPsl
  (* plural noun with an adnominal numeral, selectable by the definite but not by the null bare-plural determiner *)
  | NplNum
  (* D305: an adjective as a plural human noun, `the weak', which only the definite selects *)
  | NplAdj
  (* D314: a postnominal AP's state predicate, and the same with a PP on it, which alone the noun adjoiner takes *)
  | ApN
  | ApNh
  (* D319: a main verb raised into a null tense, and the licensee it owes `not', which alone selects it *)
  | TAuxV
  | NTV
  (* D320: the imperative's raised verb, and the licensees a verb-raising adjunct twin owes `not', at two stacking levels *)
  | JAuxV
  | NTA
  | NTB
  (* atom predicates (Winter 1998/2011), true of a plurality as a whole rather than distributively *)
  | APredAtom
  | ThanP          (* the `than'-phrase of a comparative *)
  | ThanX          (* `than'+DP before the head raises back over its case-shifted object *)
  | AsP            (* D317: the standard `as'-phrase of an equative *)
  | AsX            (* D317: `as'+DP before the head raises back, as ThanX *)
  | AdjEqP         (* D317: an adjective with its as-phrase, awaiting the equative's first `as' *)
  | OfInq          (* D327: `of' + DP after `inquire', `hold' (D342) and `become' (D343), which only they select *)
  | InqC           (* D327: inquire's question, landed after the of-phrase *)
  | ToCst          (* D327: a controlled `to be AP', which only pretend selects *)
  | UnitP          (* an enumerated unit token: usd, bps, days -- the register's Unit enum *)
  | QtyP           (* a quantity: a predicate of degrees, so bounds and ranges compose over it *)
  | IdentP         (* an open-class identifier: a scale name or a Proportion's numerator/denominator ref *)
  | DenP           (* the comma-suffixed identifier that closes a Proportion's denominator *)
  | ShareP         (* `the share of X in Y,' awaiting its quantity *)
  | BoundP         (* `least'/`most' + quantity, before `at' closes it *)
  | InP            (* the register's `in <denominator>,' phrase *)
  | IdentX         (* an identifier that has taken its `in'-phrase *)
  | OfP            (* `of <identifier> in <denominator>,' *)
  | QtyPt          (* a point quantity: the only operand a strict order has a defined meaning over *)
  | CmpRel         (* a comparison relation awaiting the scale's degree *)
  | CmpWeak        (* the non-strict twin, reachable only through `at or' *)
  | CmpOr          (* `or above' / `or below', before `at' closes it *)
  | FromP          (* `from <quantity>', for `differs from' *)
  | MomP           (* `mean'/`median' + quantity, before `the' closes it *)
  | RangeLo        (* the low numeral of `between X and Y', heading its `and'-phrase *)
  | AndP           (* `and <quantity>' inside a range *)
  | NumBareLo      (* a unit-free numeral: the low bound states no unit of its own *)
  | ThanLo         (* `than <bare numeral> and ...' *)
  | LessLo         (* `less than X and ...' *)
  | AndHi          (* `and no more than <quantity>' *)
  | NoHi           (* `no more than <quantity>' *)
  | MoreP          (* `more than <quantity>' *)
  | ThanHi         (* `than <quantity>' *)
  | ThatP          (* a finite complement: `that' + clause, abstracting a world *)
  | ToF            (* the infinitival clause of `want NP to V', its subject still owing case *)
  | ForP           (* that clause with its subject's case checked by the null `for' *)
  | SLvPw          (* a stage-level stative clause with a weak subject: the there-pivot slot *)
  | SC             (* a small clause: weak pivot + stage-level predicate, before the copula *)
  | DPexpl         (* the expletive `there': the clause's case-bearer, semantically vacuous *)
  | DPpiv          (* the there-pivot: a weak DP whose quantifier scopes at the clause top *)
  | DPpivS         (* the singular/mass there-pivot, whose small clause has one state *)
  | QC             (* an interrogative clause: a partition of the worlds *)
  | QCemb          (* an embedded interrogative: same partition, uninverted, only embedders select it *)
  | VPQ            (* a clause whose head is an overt auxiliary, so inversion can reach it *)
  | CatP           (* `category <ident>': the categorical operand *)
  | CatQ           (* the same with its determiner *)
  | FromCatP       (* `from the category <ident>' *)
  | KS             (* subject case, for a wh-phrase: only a subject licensor checks it *)
  | WHQ            (* an interrogative wh-phrase, distinct from the relative operator's WH *)
  | BareC          (* a tenseless clause with its subject in place: `the lion relax' *)
  | WHQO           (* an interrogative wh-phrase in object position, which requires inversion *)
  | Ninst          (* an institutional common noun: newspaper, bank, committee *)
  | Ninstpl        (* D223: a plural institutional common noun: committees *)
  | ATTP           (* an attitude root with a plural controller; only the plural Voice checks it *)
  | APred          (* predicative adjective: a predicate of states *)
  | StatP          (* copula + APred; kept apart from CausP, which only Caus may produce *)
  | StatPco
  (* optional transitivity marker: only transvp_pl_trn carries it and only vstar_recip_obj checks it; an obligatory one would need every Voice* to check it *)
  | TRN
  (* participial licensee: -ing forms carry it and only prog_are checks it *)
  | PRG
  (* objective case, licensed by the verb, which lets an object's string return to complement position: this is what makes English SVO *)
  | KObj
  | ST
  | PhV (*verbal phase*)
  | PhN (*nominal phase*)
  | DP
  | Det
  | Ld (*introduces grammatical object*)
  | NP
  | N
  (* surface plural noun; number is categorial here because a number licensee would make the noun a mover *)
  | Npl
  | Nmbr
  | Sg (*singular*)
  | Pl (*plural*)
  | Col (*collective*)
  | EXPL
  (* predicative preposition before raising; apred_raise is its counterpart of pp_raise *)
  | PA
  | Adj
  | VP
  | VB
  | Lv
  (* causative projection; the semantics gives Caus no category, so the CausP label is this grammar's own *)
  | CausP
  | LvP
  (* stative counterpart of LvP, so tense can select eventive vs stative *)
  | SLvP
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
  (* verbal/adjunct PP; kept apart from the adnominal P route, which takes Det rather than DP *)
  | PP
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
  | DPbare (*caseless DP, selected only by the unfloated maximaliser, which carries the case licensee in its place*)
  | VBset (*set predicate (Winter): distinct from VB so the singular Voice route cannot select it*)
  | CausPset (*causative projection of a set predicate, selected only by the plural Voice entries*)
  | RC (*a relative clause, the category a relativizer projects and a noun adjoins to. *)
  | WH (*the relative-gap licensee, distinct from K so relativization and case movement are independent*)
  | RCpl (*D322: a subject relative in the present simple whose operator owes SG3R, which only plural heads select*)
  | WHpl (*D322: the licensee of that operator, which only relativizer_pl checks*)
  | SG3R (*D322: that operator's agreement, checked only by the present heads' tns_pres_rel twins*)
  | StatPr (*D351: the present `are' at a singular relative operator, selected only by holder_sg_rel*)
  | SLvPr (*D351: that Holder's projection, which only the SG3R-checking stative tense twin selects*)
  | PartPby (*D323: the particle `by', which only the intransitive particle sites select: no particle-object order, no passive participle*)
  | SLvPq (*D329: an existential clause whose copula has head-moved past `there', for inversion only*)
  | NowW (*D375: `now' as the specifier of `now that'*)
  | SoW (*D375: `so' as the specifier of `so that'*)
  | SoonW (*D375: `soon' in `as soon as'*)
  | AsSoonW (*D375: `as soon', the specifier of the second `as'*)
  | IngW (*D375: `while' + participle, which only the while twins of the free-participle sites select*)
  | IngNpl (*D479: `being' + plural noun, which only a plural subject's participle sites select*)
  | TAuxQ (*D329: an auxiliary raised for inversion only; agrs_q_only selects it and neg_aux does not*)
  | TAuxD (*D363: did/does/do in T, selected only by agrs_qd*)
  | VPQd (*D363: an inverted do-clause, selected only by the QT head over it*)
  | VPQt (*D363: an inverted clause whose QT quantifier has landed; c_q_closed selects it*)
  | GapR (*D362: a gapping remnant, subject plus one complement*)
  | GapL (*D362: the remnant's covert licensee, so the remnant head starves where no and/but occurs*)
  | PartDeg (*D152: a deverbal adjective as its scale's name, which much selects*)
  | MuchP (*D152: much with its participle, awaiting very*)
  | DegW (*D150: a degree word in an attributive adjective's specifier, supplying its relation to the scale*)
  | AdvDeg (*D149: a manner adverb as its scale's name, for a degree head to select*)
  | AdjDegP (*D147: an adjective with its than-phrase, awaiting the degree head that fixes the comparison's direction*)
  | AdjDeg (*D147: a gradable adjective as its scale's name, which a degree head such as `more' selects*)
  | TPco (*D144: two tensed clauses coordinated across the board, awaiting their shared subject's case*)
  | CausPco (*coordinated causative phrase: the lowest level at which a transitive VP is contiguous and mover-free*)
  (* tense projection: one head with a free interval index (D3), below negation and the progressive *)
  | TP
  | ProgP (*progressive projection, in NegP's slot above VoiceP and below the subject's case position*)
  | DPmax (*DP under an overt maximaliser; only the resolved Voice* selects it*)
  | NegP (*negation projection above VoiceP and below the subject's case position, so `didn't' precedes only verbal material*)
  (* past-form licensee: split_past puts it on the past-form twin and only tns_past checks it *)
  | PST
  (* clause-top quantifier licensee, checked by exactly one head; not Q, which would bring `will' and `was' into reach *)
  | QT
  (* existential bare plural, selected only at agentive subject sites: Diesing 1992's Mapping Principle (14) *)
  | DPsl
  | E1
  | E2
  | E3
  | E4
  | E5
  | E6
  | E7
  | E8
  | E9
  | None
  (* appended, not inserted: `let compare = compare' orders feature Sets and Maps by constructor tag *)
  | SG3
  | AdvP
  | PartP
  | NegD
  | AdvCl
  | OfPart
  | IngN
  | PassV
  | ByP
  | PassP
  | PSV
  | VBpass
  | CausPpass
  | NPred
  | KObj2
  | IMPS
  | JusP
  | VocDP
  | OCT
  | ToCO
  | BareCO  (* D276: a bare object-control infinitive, `let him go' *)
  | ToCn
  | ToCOn
  | NSG3
  | OrdC
  | NmT    (* D245: the second word of a two-word name, `air canada' *)
  | PossT  (* D245: a two-word name's possessive phrase, `canada's website' *)
  | BhfOf  (* D248: `of NP' inside `on behalf of NP' *)
  | BhfOfR (* D248: `of NP' with `of' raised back over its object *)
  | BhfN   (* D248: the noun `behalf', which only a possessor in `on X's behalf' selects *)
  | BhfC   (* D248: `behalf of NP' or `your behalf', which only `on' selects *)
  | FrqP   (* D251: `from time to time', the four-word frequency adverbial *)
  | FtT1   (* D251: `time to time' inside it *)
  | FtT2   (* D251: `to time' inside it *)
  | FtT3   (* D251: its last `time' *)
  | TmN    (* D251: a named interval, `2019', `january' *)
  | TmpS   (* D251: `until NP', `from NP' on a stative clause's runtime *)
  | DPn    (* D251: a proper name as a role-holder, which only the role-holder's standing Voice selects *)
  | ToCIO
  | TmpX
  | TmpY
  | QuoteF
  | QFy
  | QuoteP  (* D318: a phrase only a quotative selects, `you' + plural noun, `what' + DP *)
  | TmpN
  | TmpNm
  | TmpNe
  | TmpF
  | TmpFm
  | OwnN
  | OwnNpl
  | OwnNm
  | PrfN
  | VainX
  | StatPv
  | SLvPv
  | NegDv
  | StatPs
  | StatPpl
  | StatPsls
  | StatPslpl
  | StatPj
  | ResC
  | OrP     (* D177: a disjunction `either' selects *)
  | SCt     (* D177: the clause of `it is ADJ that S' *)
  | SLvPt   (* D177: its copula, before the expletive merges *)
  | SCr     (* D503: a there-pivot and its relative clause, which only the there-copula over it selects *)
  | AdvTmp  (* D177: a temporal adverb, the only kind an existential's state takes *)
  | AdvF  (* D271: a temporal frame adverbial, a condition on the runtime of the event the subject is agent of *)
  | AdvSt  (* D279: an adverb a state takes (again, why, where, degree), so no manner adverb reaches a state (D177) *)
  | VocS  (* D283: a root clause with a vocative or interjection before it; nothing selects it, so it never embeds *)
  | NplFew  (* D285: `few' over a plural noun, which only `a' selects *)
  | OtherR  (* D286: `other' after `each' *)
  | OneT  (* D420: `one' after `the' *)
  | TwoT  (* D420: `two' after `the', with no noun *)
  | AnotherR  (* D286: `another' after `one' *)
  | SuchN  (* D287: `a N' under `such' *)
  | BareCN  (* D291: a tenseless clause under do-support's low `not', which only the negated do-question selects *)
  | PStr  (* D291: a stranded preposition over a caseless DP, which only a prepositional passive participle selects *)
  | OfF  (* D291: `of' after `full' *)
  | OfG  (* D301: `of' over a gerund, which only listed nouns and adjectives select *)
  | IdmFor | IdmBy | IdmAt | IdmOn | IdmIn | IdmTo | IdmInto | IdmWith  (* D297: a bare noun of a listed P+N idiom, which only that preposition selects *)
  | IdmTake | IdmCatch  (* D342: the noun of a verb-noun idiom (take wing, catch hold of), which only that verb selects *)
  | IdmOf | IdmMake  (* D359: a bare noun under adnominal `of' (means of escape) or `make' (made answer), only that head selects *)
  | JustNowA  (* D288: `now' under `just', the frame site *)
  | JustNowF  (* D288: fronted `now S' under `just' *)
  | JustAs  (* D288: temporal `as S' under `just' *)
  | EnoughA  (* D288: postnominal `enough' *)
  | Nany  (* D289: `any N' under the null NPI existential, which only it selects *)
  | Nanypl  (* D289: the plural, `any Npl' *)
  | KNpi  (* D289: NPI any's case, which a verbal or prepositional head checks and a DP-internal one does not *)
  | NPI  (* D289: the NPI licensee on `any', checked only by negation and question heads *)
  | KPw  (* D292: placeholder without's case licensor, which checks K and never NPI any's KNpi *)
  | KNom  (* D348: a nominative pronoun's case, checked by a non-oblique K and never by KObj; as a licensor it lands as KObj does *)
  | KNom2  (* D348: a licensor checking only KNom, landing in the complement as KObj2 does *)
  | KGen  (* D501: the case of the general `a N' subject, checked only by agrs_gen *)
  | TPg  (* D501: the generic present's tense phrase, selected only by agrs_gen *)
  | TAuxg  (* D506: the copula raised for the general reading's `not' *)
  | KSneg  (* D292: a no-subject's case, checked only by the agrs twin that also licenses an NPI *)
  | PrtPost  (* D290: an additive particle after the verb phrase, also or too *)
  | LvPe  (* D296, D460: a passive participle's clause, agent closed and PSV checked, which only a coordinator selects *)
  | RecN  (* D485: `each other' as the complement of a noun's `to', which only that `to' selects *)
  | NplRec  (* D485: a plural noun with a reciprocal `to', `enemies to each other', a predicate of the plurality, which only the appositive head selects *)
  | IngNc  (* D461: two passive participles after a noun, which ing_adjoin_co selects phrasally *)
  | Vt  (* D462: a transitive verb without its object, which only and_v selects *)
  | LvPc  (* D460: two LvPe conjuncts, which only been, be and being select *)
  | TPpc  (* D460: D296's coordination as the right conjunct of a TP coordination *)
  | TPp  (* D296: a passive TP, the only left conjunct of a coordinated participle *)
  | EvenW  (* D293: `even' before a subordinator, which only the concessive twins select *)
  | AndW  (* D293: `and' before yet/still, which only the particle coordinators select *)
  | CausPq  (* D300: a CausP conjunct closed over its own event, where a quantified object takes scope *)
  | CausPa  (* D337: a right CausP conjunct with a frame adverb before it, which only the coordinator twins select *)
  | TmpAw  (* D337: `a while' under `after' *)
  | IdmKeep | IdmWage | IdmLet  (* D369: the noun of keep guard, wage war, let go of, which only that verb selects *)
  | IdmFind  (* D467: `out' + a that-clause, which only `find' selects *)
  | IdmGet | IdmGetOf | IdmGetIn | IdmOff | IdmPoint | IdmTry  (* D439: the particle of a particle idiom (get out, make off, point out), which only that verb selects *)
  | ToA | WithA  (* D441: `to' or `with' + DP after a listed adjective (useful to, luxuriant with), which only it selects *)
  | NThe  (* D456: the noun `deep', which only `the' selects *)
  | FeedG | FeedGpl  (* D456: `ground(s)' under `feeding', one noun *)
  | ToG  (* D457: `to' over a gerund, which only `accustomed' selects *)
  | SoAP  (* D458: `so A' with its at/by PP, under the result `that' *)
  | LvPw  (* D473: a verb phrase with a PP before it, which only an overt modal selects *)
  | ModPw  (* D473: a modal over LvPw, which only the declarative tense heads select *)
  | LitW  (* D475: `little' under the adverbial `a little' *)
  | MsrF | MsrT | AftW  (* D475: `few days', `a few days', and the `afterwards' or `later' a measure precedes *)
  | ApToP  (* D476: an adjective and its infinitive with a PP between them, before the adjective rises *)
  | AdvFP  (* D459: a frame adverb with the PP after it *)
  | WantN  (* D459: the idiom noun `want of N', which `great' and the adnominal `in' select *)
  | OfBc  (* D370: `of' + DP under `because' *)
  | WHfor  (* D354: the pied-piped `for xrel' operator's licensee, checked only by `for' over `whom' *)
  | WHw  (* D354: the same operator's first licensee, checked by `whom' *)
  | CleftL  (* D354: a cleft's small clause, checked in place by the cleft copula or the cleft `not' *)
  | WhomC  (* D354: `whom' over its clause, the operator still owed, which only `for' selects *)
  | SCn  (* D354: a cleft's small clause before `not', which only the cleft negation selects *)
  | NotOnly  (* D367: `not only', the outer specifier only the `but' coordinators' twins select *)
  | OnlyW  (* D367: `only' under that `not' *)
  | PossGer  (* D372: a possessive over a gerund, `his reaching', which only listed P heads and `of' select *)
  | OfGp  (* D372: `of' over a possessive gerund, which only listed nouns select *)
  | AtG  (* D372: `at' over a gerund, which only listed emotion nouns select *)
  | TPpp  (* D382: a TP with a PP before it, which only the right conjunct of a TP coordination selects *)
  | IngCO  (* D495: a participle on a perception verb's object, landing after it as ToCO does *)
  | MidO  (* D494: the goal, price or direction between a theme and its purpose infinitive *)
  | TPsc  (* D478: a closed TP with a subordinate clause or participle before it, which only the right conjunct of a TP coordination selects *)
  | VPing  (* D383: a VP with a free participle before it, which only `that' selects *)
  | VocQ  (* D384: a vocative and a root clause as a quote, which only the communicative verbs select *)
  | DPrw | Prw  (* D421: relative which/whom, which only the P twins select, and that P before the raise *)
  | BareCI | BareCIN  (* D481: BareC and BareCN with `I' as subject, which only a singular present `do' selects *)
  | ManyW  (* D484: `many N' under `how', which only that `how' selects *)
  | DPqw | Pqw  (* D483: an interrogative DP which only the question P twins select, and that P before the raise *)
  | RsnW | WhRsn  (* D483: `reason' and `what reason', which only that `for' selects *)
  | HVQ  (* D484: an adjunct twin inverted `have' has risen past, checked only by that `have's tense *)
  | WHpp  (* D421: a pied-piped PP's licensee, which only the null P-relativizer checks *)
  | ToCG | MidG | WHg  (* D511: a to-infinitive with a missing object, which only the verbs that supply it select; the `to DP' before it, whose DP is its subject; the null object operator's licensee, which only that `to' checks *)
  | WHc  (* D422: the contact relative's object operator's licensee, checked only by the null contact relativizer *)
  | SaidW | SaidIs  (* D426: `said' and `is/was said' inside the parenthetical `it is said' *)
  | SoA  (* D427: `so A' before a result that-clause, which only that `that' selects *)
  | IfQ  (* D428: an if-clause beside a question, which only the two conditional-question heads select *)
  | ToQh | ToQ | QTS  (* D449-D450: `to DP' before a quote (ToQh before its head raises), which only to_quote selects; a quote tag before a second quoted clause, which only tag_cont selects *)
  | QTagI | ThanB | BetPt | EmphA | AdvClO | STw  (* D429-D435: the tag before its quote, than + VP, better p than q, a VP-final emphatic reflexive, an open preposed when-clause and its clause *)
  | QTagP | QTG | LvPt  (* D408: a tag inside its quote, the covert licensee only split_tag_top checks, and the LvP it adjoins *)
  | NegTo  (* D308: the low `not' over a to-infinitive, which only the prohibition `be to' selects *)
  | AblC  (* D385: `able to V' with an open controller, which only the participle `being' selects *)
  | AbsP  (* D388: an absolute, DP + participle, which only the fronted absolute site selects *)
  | ApTo  (* D387: an adjective over a to-infinitive, `unable to V', which only the postnominal and fronted AP head selects *)
  | MuchV  (* D379: verbal `much' awaiting `very' *)
  | WellF  (* D379: `well' under `full' *)
  | FoaAll | FoaOf  (* D379: `all' under `of', and `of all' under `first' *)
  | NlaLong | NlaNot  (* D379: `long' under `not', and `not long' under fronted `afterwards' *)
  | OfDem | OfDemR  (* D380: `of DP' that only heavy-NP-shifted `demand' selects, before and after it raises *)
  | OfDep  (* D389: `of DP' that only `deprive' selects *)
  | NpiIn | NpiThe | NpiBy | NpiAny  (* D390: the first two words of `in the least', `by any means' *)
  | SudW | SudA | SudOf  (* D391: `sudden', `a sudden', `of a sudden' under `all' *)
  | HapTo | HapPass  (* D399: `to pass that S' and `pass that S' under `came' *)
  | NegI  (* D400: imperative `nothing', a licensee only the negative jussive twin checks *)
  | NextS  (* D400: `next S' under `when' *)
  | TPq  (* D436: a TP conjunct closed at its own world, where an object no/every takes scope *)
  | UsedTo | BetP | HadB | PRFB  (* D403: `to VP' under `used', `better VP' under `had', `had better VP', come's be-perfect participle *)
  | PvFor | PvForR | PvOf | PvOfR  (* D401: the P a verb selects, before and after it raises *)
  | RflC  (* D452: a reflexive denoting its controller, the object of a participle *)
  | PStrN | PvAt | PvAtR  (* D455: a stranded P whose DP is the noun a participle modifies; `at' under `get' *)
  | OboOne | OboBy | OboP | BabBy | BabAnd | MolOrW | MolOr  (* D409: `one by one', `by and by', `more or less' *)
  | OfMass | BitN  (* D410: `of' + mass noun under `bit', and `bit of N' under `a' *)
  | ModE | AsCl | AdvEqP  (* D411: `DP could' with the VP elided, `as DP could', `fast as DP could' *)
  | BeE | OfN | OfNs  (* D442: `DP be' with its predicate elided; D443: a property noun under `of', and its scale *)
  | OfNno | NoOf  (* D447: `no N' under `of', and the licensee its null negation checks *)
  | IdmSo | CompD  (* D444: the `so' of `do so'; D445: a comparative awaiting differential `much' *)
  | DPgm | AmtN | MoreNN | IdmCare  (* D468: a generic bare mass noun as a copular subject; D469: a noun counted by amount only, and `N than N'; D471: `care that S' *)
  | EXC | VeryN  (* D412: the exclamative wh licensee, and `very N' under `the' *)
  | TmpNpl | TmpD | TmpNr | RoundW  (* D416: a plural interval noun, `the N' under `all', `N round', and `round' *)
  | ByCop | CopAdv  (* D391: the noun of `by nature', and the PP that sits between the copula and its complement *)
  | AdjA  (* D315: an attributive adjective as a phrase, the left conjunct of and_attr *)
  | NA | NplA | NmassA  (* D315: an adjective over N, Npl, Nmass, the right conjunct of and_attr *)
  | NegPf  (* D356: the low `not' over the bare perfect, which only the negated modal perfect selects *)
  | DegAP  (* D489: `so great' before `a N' *)
  | QtyW  (* D293: quantity `much' under degree too *)
  | DPpivI  (* D179: an event pivot, whose event the existential's clause locates *)
  | NevPl | DPpivIs | Nst  (* D491: plural event nouns, and their pivot; a state noun only existentials select *)
  | Nev     (* D179: an event noun, a predicate of eventualities *)
  | ItThat  (* D180: `it that S' in `see to it that S' *)
  | ToIt    (* D180: `to it that S' *)
  | AdvPi   (* D183: `intentionally', a modifier of the verb phrase's description *)
  | CFM     (* D188: the counterfactual consequent's licensee, checked only by the counterfactual `if' *)
  | DPg   (* D201: a group-atom DP, the subject the constitutive Voice selects *)
  | VBg   (* D201: a verb on the constitutive path; none has an institutional entry *)
  | CausPg
  | DPev  (* D234: a definite event description, the object of causative `cause' *)
  | DPevP (* D237: an event property in object position, the object of `prevent' *)
  | InfC  (* D236: the that-clause of `inform y that S', landed after the object *);;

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
  (PA, "pa");
  (RFL, "RFL");
  (RFLX, "rflx");
  (RFLXP, "rflxp");
  (CP, "CP");
  (Nmass, "nmass");
  (PerfP, "PerfP");
  (PRF, "prf");
  (INF, "inf");
  (ToP, "ToP");
  (AblP, "AblP");
  (PFV, "pfv");
  (TAux, "TAux");
  (ModPPI, "ModPPI");
  (NegL, "NegL");
  (ToC, "ToC");
  (PRO, "pro");
  (ATT, "att");
  (SG3, "sg3");
  (AdvP, "AdvP");
  (PartP, "PartP");
  (NegD, "NegD");
  (AdvCl, "AdvCl");
  (OfPart, "OfPart");
  (IngN, "IngN");
  (PassV, "PassV");
  (ByP, "ByP");
  (PassP, "PassP");
  (PSV, "psv");
  (VBpass, "VBpass");
  (CausPpass, "CausPpass");
  (NPred, "NPred");
  (KObj2, "kobj2");
  (IMPS, "imps");
  (JusP, "JusP");
  (VocDP, "VocDP");
  (OCT, "oct");
  (ToCO, "ToCO"); (ToCG, "ToCG"); (MidG, "MidG"); (WHg, "WHg");
  (BareCO, "BareCO");
  (ToCn, "ToCn");
  (ToCOn, "ToCOn");
  (NSG3, "nsg3");
  (OrdC, "OrdC");
  (NmT, "NmT");
  (PossT, "PossT");
  (BhfOf, "BhfOf");
  (BhfOfR, "BhfOfR");
  (BhfN, "BhfN");
  (BhfC, "BhfC");
  (FrqP, "FrqP");
  (FtT1, "FtT1");
  (FtT2, "FtT2");
  (FtT3, "FtT3");
  (TmN, "TmN");
  (TmpS, "TmpS");
  (DPn, "DPn");
  (ToCIO, "ToCIO");
  (TmpX, "TmpX");
  (TmpY, "TmpY");
  (QuoteF, "QuoteF");
  (QFy, "QFy");
  (QuoteP, "QuoteP");
  (TmpN, "TmpN");
  (TmpNm, "TmpNm");
  (TmpNe, "TmpNe");
  (TmpF, "TmpF");
  (TmpFm, "TmpFm");
  (OwnN, "OwnN");
  (OwnNpl, "OwnNpl");
  (OwnNm, "OwnNm");
  (PrfN, "PrfN");
  (VainX, "VainX");
  (StatPv, "StatPv");
  (SLvPv, "SLvPv");
  (StatPj, "StatPj");
  (ResC, "ResC");
  (OrP, "OrP");
  (SCt, "SCt"); (SCr, "SCr");
  (SLvPt, "SLvPt");
  (AdvTmp, "AdvTmp");
  (DPgm, "DPgm"); (AmtN, "AmtN"); (MoreNN, "MoreNN"); (IdmCare, "IdmCare");
  (KGen, "KGen"); (TPg, "TPg"); (TAuxg, "TAuxg");
  (AdvF, "AdvF"); (AdvSt, "AdvSt"); (VocS, "VocS"); (NplFew, "NplFew"); (OtherR, "OtherR"); (OneT, "OneT"); (TwoT, "TwoT"); (AnotherR, "AnotherR"); (SuchN, "SuchN"); (BareCN, "BareCN"); (BareCI, "BareCI"); (HVQ, "HVQ"); (DPqw, "DPqw"); (Pqw, "Pqw"); (RsnW, "RsnW"); (WhRsn, "WhRsn"); (ManyW, "ManyW"); (BareCIN, "BareCIN"); (PStr, "PStr"); (OfF, "OfF"); (OfG, "OfG"); (IdmFor, "IdmFor"); (IdmBy, "IdmBy"); (IdmAt, "IdmAt"); (IdmOn, "IdmOn"); (IdmIn, "IdmIn"); (IdmTo, "IdmTo"); (IdmInto, "IdmInto"); (IdmWith, "IdmWith"); (IdmTake, "IdmTake"); (IdmCatch, "IdmCatch"); (JustNowA, "JustNowA"); (JustNowF, "JustNowF"); (JustAs, "JustAs"); (EnoughA, "EnoughA"); (Nany, "Nany"); (Nanypl, "Nanypl"); (NPI, "NPI"); (KNpi, "KNpi"); (KSneg, "KSneg"); (KPw, "KPw"); (KNom, "KNom"); (KNom2, "KNom2"); (PrtPost, "PrtPost"); (LvPe, "LvPe"); (LvPc, "LvPc"); (Vt, "Vt"); (IngNc, "IngNc"); (RecN, "RecN"); (NplRec, "NplRec"); (TPpc, "TPpc"); (TPp, "TPp"); (EvenW, "EvenW"); (AndW, "AndW"); (QtyW, "QtyW"); (CausPq, "CausPq"); (CausPa, "CausPa"); (TmpAw, "TmpAw"); (NegTo, "NegTo"); (AblC, "AblC"); (AbsP, "AbsP"); (ApTo, "ApTo"); (MuchV, "MuchV"); (WellF, "WellF"); (FoaAll, "FoaAll"); (FoaOf, "FoaOf"); (NlaLong, "NlaLong"); (NlaNot, "NlaNot"); (OfDem, "OfDem"); (OfDemR, "OfDemR"); (OfDep, "OfDep"); (NpiIn, "NpiIn"); (NpiThe, "NpiThe"); (NpiBy, "NpiBy"); (NpiAny, "NpiAny"); (SudW, "SudW"); (SudA, "SudA"); (SudOf, "SudOf"); (HapTo, "HapTo"); (HapPass, "HapPass"); (NegI, "NegI"); (NextS, "NextS"); (UsedTo, "UsedTo"); (BetP, "BetP"); (HadB, "HadB"); (PRFB, "prfb"); (PvFor, "PvFor"); (PvForR, "PvForR"); (PvOf, "PvOf"); (PvOfR, "PvOfR"); (RflC, "RflC"); (PStrN, "PStrN"); (PvAt, "PvAt"); (PvAtR, "PvAtR"); (OboOne, "OboOne"); (OboBy, "OboBy"); (OboP, "OboP"); (BabBy, "BabBy"); (BabAnd, "BabAnd"); (MolOrW, "MolOrW"); (MolOr, "MolOr"); (OfMass, "OfMass"); (BitN, "BitN"); (ModE, "ModE"); (AsCl, "AsCl"); (AdvEqP, "AdvEqP"); (BeE, "BeE"); (OfN, "OfN"); (OfNs, "OfNs"); (IdmSo, "IdmSo"); (CompD, "CompD"); (EXC, "EXC"); (VeryN, "VeryN"); (QTagP, "QTagP"); (QTG, "QTG"); (LvPt, "LvPt"); (TmpNpl, "TmpNpl"); (TmpD, "TmpD"); (TmpNr, "TmpNr"); (RoundW, "RoundW"); (ByCop, "ByCop"); (CopAdv, "CopAdv"); (AdjA, "AdjA"); (NA, "NA"); (NplA, "NplA"); (NmassA, "NmassA"); (WHfor, "WHfor"); (WhomC, "WhomC"); (WHw, "WHw"); (CleftL, "CleftL"); (SCn, "SCn"); (NotOnly, "NotOnly"); (OnlyW, "OnlyW"); (PossGer, "PossGer"); (OfGp, "OfGp"); (AtG, "AtG"); (TPpp, "TPpp"); (TPsc, "TPsc"); (IngNpl, "IngNpl"); (VPing, "VPing"); (IngCO, "IngCO"); (MidO, "MidO"); (VocQ, "VocQ"); (DPrw, "DPrw"); (Prw, "Prw"); (WHpp, "WHpp"); (WHc, "WHc");
  (IdmOf, "IdmOf"); (IdmMake, "IdmMake");
  (NegPf, "NegPf");
  (DPpivI, "DPpivI");
  (Nev, "Nev");
  (ItThat, "ItThat");
  (ToIt, "ToIt");
  (AdvPi, "AdvPi");
  (CFM, "cfm");
  (DPg, "DPg");
  (VBg, "VBg");
  (CausPg, "CausPg");
  (DPev, "DPev");
  (DPevP, "DPevP");
  (IdmKeep, "IdmKeep"); (IdmWage, "IdmWage"); (IdmLet, "IdmLet"); (OfBc, "OfBc"); (TPq, "TPq"); (OfNno, "OfNno"); (NoOf, "NoOf"); (DegAP, "DegAP"); (NevPl, "NevPl"); (Nst, "Nst"); (DPpivIs, "DPpivIs"); (IdmFind, "IdmFind"); (IdmGet, "IdmGet"); (IdmGetOf, "IdmGetOf"); (IdmGetIn, "IdmGetIn"); (IdmOff, "IdmOff"); (IdmPoint, "IdmPoint"); (IdmTry, "IdmTry"); (ToA, "ToA"); (WithA, "WithA");
  (NThe, "NThe"); (FeedG, "FeedG"); (FeedGpl, "FeedGpl"); (ToG, "ToG"); (SoAP, "SoAP"); (AdvFP, "AdvFP"); (LvPw, "LvPw"); (ModPw, "ModPw"); (LitW, "LitW"); (MsrF, "MsrF"); (MsrT, "MsrT"); (AftW, "AftW"); (ApToP, "ApToP"); (WantN, "WantN");
  (InfC, "InfC");
  (NegDv, "NegDv");
  (StatPs, "StatPs");
  (StatPpl, "StatPpl");
  (StatPsls, "StatPsls");
  (StatPslpl, "StatPslpl");
  (* every selectee needs a label here, or ftrtostr raises Not_found *)
  (RDP, "RDP");
  (RCP, "rcp");
  (ModP, "ModP");
  (NplNum, "NplNum");
  (NplAdj, "NplAdj");
  (ApN, "ApN");
  (ApNh, "ApNh");
  (TAuxV, "TAuxV");
  (NTV, "ntv");
  (JAuxV, "JAuxV");
  (NTA, "nta");
  (NTB, "ntb");
  (APredAtom, "APredAtom");
  (ThanP, "ThanP");
  (ThanX, "ThanX");
  (AsP, "AsP");
  (AsX, "AsX");
  (AdjEqP, "AdjEqP");
  (OfInq, "OfInq");
  (InqC, "InqC");
  (ToCst, "ToCst");
  (APred, "APred");
  (StatP, "StatP");
  (StatPco, "StatPco");
  (TRN, "trn");
  (PRG, "prg");
  (KObj, "kobj");
  (Npl, "Npl");
  (CausP, "CausP");
  (PP, "PP");
  (DPbare, "DPbare");
  (VBset, "VBset");
  (CausPset, "CausPset");
  (RC, "RC");
  (WH, "wh");
  (RCpl, "RCpl");
  (WHpl, "whpl");
  (SG3R, "sg3r");
  (StatPr, "StatPr");
  (SLvPr, "SLvPr");
  (PartPby, "PartPby");
  (SLvPq, "SLvPq");
  (SaidW, "SaidW"); (SaidIs, "SaidIs"); (SoA, "SoA"); (IfQ, "IfQ"); (QTagI, "QTagI"); (ToQh, "ToQh"); (ToQ, "ToQ"); (QTS, "QTS"); (ThanB, "ThanB"); (BetPt, "BetPt"); (EmphA, "EmphA"); (AdvClO, "AdvClO"); (STw, "STw");
  (NowW, "NowW"); (SoW, "SoW"); (SoonW, "SoonW"); (AsSoonW, "AsSoonW"); (IngW, "IngW");
  (TAuxQ, "TAuxQ");
  (TAuxD, "TAuxD");
  (VPQd, "VPQd");
  (VPQt, "VPQt");
  (GapR, "GapR");
  (GapL, "gapl");
  (CausPco, "CausPco");
  (TPco, "TPco");
  (AdjDeg, "AdjDeg");
  (AdjDegP, "AdjDegP");
  (AdvDeg, "AdvDeg");
  (DegW, "DegW");
  (PartDeg, "PartDeg");
  (MuchP, "MuchP");
  (TP, "TP");
  (ProgP, "ProgP");
  (DPmax, "DPmax");
  (NegP, "NegP");
  (PST, "pst");
  (QT, "qt");
  (DPsl, "DPsl");
  (APredSL, "apredSL");
  (StatPsl, "StatPsl");
  (Adj, "Adj");
  (VP, "VP");
  (VB,"V");
  (Lv, "v");
  (LvP, "Vactive"); (*active voice*)
  (SLvP, "Vstative"); (*stative spine: the Holder projection*)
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
  (UnitP, "UnitP");
  (QtyP, "QtyP");
  (IdentP, "IdentP");
  (DenP, "DenP");
  (ShareP, "ShareP");
  (BoundP, "BoundP");
  (InP, "InP");
  (IdentX, "IdentX");
  (OfP, "OfP");
  (QtyPt, "QtyPt");
  (CmpRel, "CmpRel");
  (CmpWeak, "CmpWeak");
  (CmpOr, "CmpOr");
  (FromP, "FromP");
  (MomP, "MomP");
  (RangeLo, "RangeLo");
  (AndP, "AndP");
  (NumBareLo, "NumBareLo");
  (ThanLo, "ThanLo");
  (LessLo, "LessLo");
  (AndHi, "AndHi");
  (NoHi, "NoHi");
  (MoreP, "MoreP");
  (ThanHi, "ThanHi");
  (ThatP, "ThatP");
  (ToF, "ToF");
  (ForP, "ForP");
  (SLvPw, "SLvPw");
  (SC, "SC");
  (DPexpl, "DPexpl");
  (DPpiv, "DPpiv");
  (DPpivS, "DPpivS");
  (QC, "QC");
  (QCemb, "QCemb");
  (VPQ, "VPQ");
  (CatP, "CatP");
  (CatQ, "CatQ");
  (FromCatP, "FromCatP");
  (KS, "KS");
  (WHQ, "WHQ");
  (BareC, "BareC");
  (WHQO, "WHQO");
  (Ninst, "Ninst");
  (Ninstpl, "Ninstpl");
  (ATTP, "ATTP");
  (None, "nil");
];;

type selector = 
  | Cat (*category item*)
  | Right (*merge on right*)
  | Left (*merge on left*) 
  | RightB (*merge on right, but only a complement with no pending movers: a barrier*)
  | RightO (*merge on right, but only a selectee whose string is not empty*)
  | RightATB (*the left conjunct, overt; its movers must match the right conjunct's and are dropped (D144)*)
  | RightQ (*merge on right, the selectee mentioned: the functor takes the name of its words (D318)*)
  | CRight (*copy to merge on right*)
  | CLeft (*copy to merge on left*)
  (* head movement that refuses a vacuous one: the selectee's head string must be overt *)
  | CLeftO
  | Minus (*available to be moved*)
  | SMinus (*available for covert movement*)
  | Pos (*trigger movement (merge with moved term)*)
  | SPos (*trigger silent/covert movement (replace subtree with moved term)*)
  | Join (*triggers conjunctive joining of sequences of mis-typed expressions*)
  | MinusJoin (*triggers conjunctive joining of sequences of mis-typed expressions*);;
 
type feature = selectee * selector;;

(*phonological units*)
type lexeme = string;;

type term = lexeme list * feature list;;

(*The primary syntactic type*)
type phrase = 
| Terminal of term 
| LNode of phrase * phrase  
| RNode of phrase * phrase;;

(* semantic types; PE/PS are plural individuals/events, I intervals, W worlds; Deg, since D is the determiner constructor *)
type value = E  | S  | TF | PE | PS | I | W | Deg | CF of value * value | EMPTY;;

(* type <1,1> quantifiers; Gen (Diesing 1992) has a structure but no published truth condition, so Eval refuses it *)
type gq = All | Some | The | Each | Most | With | Gen ;;

type variable = string;;

(*Major semantic type*)
type expression = 
  | Name of string (*Proper Names*)
  | LV of variable (*Lambda expression variable*)
  | V of variable (*Variables*)
  | PV of variable (*Plural Variables*)
  | Now (*the utterance interval, a term so it reads m.now; undefined, not false, where the model fixes none*)
  | T of string * expression list (*Relations*)   
  | RestrEx of variable * expression * expression (*restricted existential closure: an unsatisfied restriction gives 0, unlike Rex*)
  | Top (*the trivial presupposition, identity of AND in the pi coordinate; never a failure marker, which is Uncomposed*)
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
  | Iota of variable * expression (*definite description as a term; undefined (star, not 0) without a unique satisfier*)
  | PIota of variable * expression (*plural definite description as a term; undefined without a unique plurality*)
  | Sing of expression (*singleton shift on events: retypes v to V and leaves the denotation unchanged*)
  | Vcs of unit (*semantically empty element, the identity of composition*)
  | NoSemantics (*no semantics computed (the syntax-only mg builders): an absence, not an identity*)
  | Uncomposed  (*composition failed; not an identity, it propagates*)
  | Lambda of (value * (expression -> expression)) 
  | SClose of  expression
  | EClose of  expression;;

type stage = expression * phrase * expression;;

(*Inflective variants of root words*)
module  Inflctn =
struct
  type t = lexeme
  let compare = compare
end
module Inflection = Set.Make(Inflctn);;

(* beta^h of two-dimensional composition; Stage and Filter let a connective put psi^pi under phi^a, as the conditional's projection rule requires *)
type heritage_fn =
  | Trivial
  | Herit of (expression -> expression)
  | Stage of (expression -> heritage_fn)
  | Filter of (expression -> expression -> expression)
  (* D135: a fronting head holds its clause's <at-issue, pi> until the fronted phrase arrives *)
  | Defer
  | Held of expression * expression

module  Lxcn =
struct
  type t = {
    morphology: Inflection.t;
    syntactic_cat: term;
    (* the at-issue coordinate, alpha^a *)
    expression: expression;
    (* alpha^pi, the presupposition; the default Top presupposes nothing *)
    presup: expression;
    (* beta^h; a named variant, not an option, since None in this file is a selectee constructor *)
    heritage: heritage_fn;
    (* hard trigger: the presupposition may not be locally accommodated, a lexical stipulation *)
    no_accom: bool}  
  (* polymorphic compare raises if it reaches the closures in `expression' or `heritage' *)
  let compare = compare
end
module  Lexicon = Set.Make(Lxcn);;

(* closure-safe rendering of an expression, used only to order derivations; stops at a lambda *)
let rec render = function
  | Name x | V x | PV x | LV x -> x
  | Vcs () -> "#vac" | Uncomposed -> "#unc" | NoSemantics -> "#nosem"
  | Now -> "now"
  | PV x -> x
  | Lambda (_, _) -> "#lam"
  | T (n, l) -> n ^ "(" ^ String.concat "," (List.map render l) ^ ")"
  | Neg a -> "~" ^ render a
  | Conj (a,b) -> "(" ^ render a ^ "&" ^ render b ^ ")"
  | Disj (a,b) -> "(" ^ render a ^ "|" ^ render b ^ ")"
  | Impl (a,b) -> "(" ^ render a ^ "->" ^ render b ^ ")"
  | Bicond (a,b) -> "(" ^ render a ^ "<->" ^ render b ^ ")"
  | Plus (a,b) -> "(" ^ render a ^ "+" ^ render b ^ ")"
  | Ex (a,b) -> "E" ^ render a ^ render b
  | Un (a,b) -> "A" ^ render a ^ render b
  | _ -> "#other";;

module  Derivation =
struct
  type t = 
   | Lexical of stage
   | Move of stage * t
   | Merge of stage * t list
  (* polymorphic compare raises on Lambda closures, so compare syntax, then rendered semantics; meanings differing only inside a lambda collapse *)
  let syn = function
    | Lexical (_, t, _) -> t
    | Move ((_, t, _), _) -> t
    | Merge ((_, t, _), _) -> t
  let sem = function
    | Lexical (_, _, e) -> e
    | Move ((_, _, e), _) -> e
    | Merge ((_, _, e), _) -> e
  let compare a b =
    let c = Stdlib.compare (syn a) (syn b) in
    if c <> 0 then c
    else Stdlib.compare (render (sem a)) (render (sem b))
end
module  Derivation_set = Set.Make(Derivation);;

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

(* interval variables, prefix i_ (read_type sorts it as I); one index per tense head, so two clauses can differ in tense *)
let geninterval =
  let n = ref 0 in
  fun switch ->
    match switch with
    | 0 -> let x = "i_{"^(string_of_int !n)^"}" in  x
    | 1 -> n := (!n)+1; let x =  "i_{"^(string_of_int !n)^"}" in  x
    | 13 -> n := 0; "" (*reset*)
    | _ -> "i_{"^(string_of_int (!n+1))^"}";;

(* degree variables, prefix n_ (read_type sorts it as Deg); a new prefix must be free of the gensym prefixes too *)
let gendegree =
  let n = ref 0 in
  fun switch ->
    match switch with
    | 0 -> let x = "n_{"^(string_of_int !n)^"}" in  x
    | 1 -> n := (!n)+1; let x =  "n_{"^(string_of_int !n)^"}" in  x
    | 13 -> n := 0; "" (*reset*)
    | _ -> "n_{"^(string_of_int (!n+1))^"}";;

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

(* the resets must all stay inside this function: a stray `;;' runs them once at load and counters leak across parses *)
let reset_all_var = function () ->
ignore (abstraction#reset);
ignore (stage_index 13);
ignore (genabstracvar 13);
ignore (gensingular 13); 
ignore (genevent 13); 
ignore (geninterval 13);   (* every counter needs its reset, or reparsing a sentence changes its indices *)
ignore (gendegree 13);
ignore (genpredicate 13);
ignore (genplural 13); 
ignore (genplurevent 13);
();;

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

(* per-token entry generators for the open classes: arbitrary numerals and snake_case identifiers *)
let open_class : (string -> Lxcn.t list) list ref = ref []

(* presup, herit and no_accom default to inert; presup takes the same key as expr *)
let makelexcat = fun ?(presup = fun _ -> Top) ?(herit = Trivial) ?(no_accom = false) ftrs expr ->
  let rec makelex = fun  morph ->
  match morph with
    | ((word, logformword , inflc)::tl ) -> 
     {Lxcn.morphology = infl(inflc);
      Lxcn.syntactic_cat = ([word],ftrs);
      Lxcn.expression = expr logformword;
      Lxcn.presup = presup logformword;
      Lxcn.heritage = herit;
      Lxcn.no_accom = no_accom}::makelex tl 
    | []->[] in
function x -> makelex x;;

(*naive function application*)
let rec naiveapply = fun first second -> match first with
  | Lambda (_ , fnctn) -> fnctn second 
  |_-> first;;

let rec make_dummy = function tipe -> match tipe with
  | TF -> Vcs ()
  | E -> V ""
  (* the event dummy needs the s prefix, or read_type sorts it as an individual *)
  | S -> V "s"
  | PE -> PV ""
  | PS -> PV "s"         (* the 's' prefix marks it as eventive *)
  | Deg -> V "n"         (* the 'n' prefix is what read_type sorts back as Deg *)
  | I -> V "i"           (* the 'i' prefix is what read_type sorts back as I *)
  | CF ( lf , rt ) -> Lambda (lf , function x -> (make_dummy rt))
  | _ -> Vcs ();;

let rec read_type = function expr -> match expr with
  | Lambda (vl, _ ) -> CF (vl, read_type (naiveapply expr (make_dummy vl)))
  (* the sort is read off the first letter: s event, i interval, w world, n degree, otherwise individual *)
  | V str -> if not (str = "") then
               (match String.get str 0 with 's' -> S | 'i' -> I | 'w' -> W | 'n' -> Deg | _ -> E) else E 
  (* plural variables, with the same s prefix for events *)
  | PV str -> if not (str = "") then if String.get str 0 = 's' then PS else PE else PE
  (* Plus and Fu deliberately fall through to TF: typing either would commit to a reading *)
  | Name _ -> E
  (* listed rather than left to the catch-all: warnings are off (-w -a), so a missing case goes unreported *)
  | Now -> I
  | Iota (v, _) -> if not (v = "") then (match String.get v 0 with 's' -> S | 'i' -> I | _ -> E) else E
  (* v to V only; EMPTY elsewhere makes compose refuse an unstated coercion *)
  | Sing e -> (match read_type e with S -> PS | E -> PE | _ -> EMPTY)
  (* same s-prefix convention as PV: a plural event description is PS, a plural individual PE *)
  | PIota (v, _) -> if not (v = "") then if String.get v 0 = 's' then PS else PE else PE
  (* formulas, listed rather than left to the catch-all *)
  | Top -> TF
  | RestrEx _ -> TF
  | Vcs () -> EMPTY
  | Uncomposed -> EMPTY
  | NoSemantics -> EMPTY
  | _ -> TF;;

(* typed function application: Uncomposed on any mismatch, so a caller wanting pass-through must say so *)
let rec apply = fun first second -> match first with
  | Lambda (tipe , fnctn) -> if tipe = (read_type second) then fnctn second else Uncomposed
  | Uncomposed -> Uncomposed
  | NoSemantics -> NoSemantics
  |_-> Uncomposed;;

(* substitution into a formula, for the relative-clause gap; refuses on Lambda and unlisted constructors, and ignores capture, so nothing may bind xrel *)
let rec subst_var (target : expression) (repl : expression) (e : expression) : expression =
  let go = subst_var target repl in
  if e = target then repl else
  match e with
  (* the fallback is `_ -> Uncomposed', so a constructor added to `expression' must be listed here *)
  | Name _ | V _ | PV _ | LV _ | Top | Now | Vcs () | NoSemantics -> e
  | Uncomposed -> Uncomposed
  | T (n, args) -> T (n, List.map go args)
  | Neg a -> Neg (go a)
  | Impl (a,b) -> Impl (go a, go b)
  | Bicond (a,b) -> Bicond (go a, go b)
  | Conj (a,b) -> Conj (go a, go b)
  | Disj (a,b) -> Disj (go a, go b)
  | Plus (a,b) -> Plus (go a, go b)
  | Ex (v,b) -> Ex (v, go b)
  | Un (v,b) -> Un (v, go b)
  | RECIP (a,b) -> RECIP (go a, go b)
  | R (a,b) -> R (go a, go b)
  | Run (a,b,c) -> Run (go a, go b, go c)
  | Rex (a,b,c) -> Rex (go a, go b, go c)
  | RestrEx (v,psi,phi) -> RestrEx (v, go psi, go phi)
  | Fu a -> Fu (go a)
  | D (q,a,b,c) -> D (q, go a, go b, go c)
  | Com (q,a,b,c) -> Com (q, go a, go b, go c)
  | Num (n,a,b,c) -> Num (n, go a, go b, go c)
  | PQ (q,a,b) -> PQ (q, go a, go b)
  | PlurPart (a,b) -> PlurPart (go a, go b)
  | AtPlurPart (a,b) -> AtPlurPart (go a, go b)
  | Part (a,b) -> Part (go a, go b)
  | Identity (a,b) -> Identity (go a, go b)
  | NonIdentity (a,b) -> NonIdentity (go a, go b)
  | Iota (v,phi) -> Iota (v, go phi)
  | PIota (v,phi) -> PIota (v, go phi)
  | Sing a -> Sing (go a)
  | _ -> Uncomposed

(* D184: a bottom-up rewrite over every constructor `subst_var' visits; an unknown constructor is left as is *)
let rec map_bottom_up (f : expression -> expression) (e : expression) : expression =
  let go = map_bottom_up f in
  f (match e with
  | Name _ | V _ | PV _ | LV _ | Top | Now | Vcs () | NoSemantics -> e
  | Uncomposed -> Uncomposed
  | T (n, args) -> T (n, List.map go args)
  | Neg a -> Neg (go a)
  | Impl (a,b) -> Impl (go a, go b)
  | Bicond (a,b) -> Bicond (go a, go b)
  | Conj (a,b) -> Conj (go a, go b)
  | Disj (a,b) -> Disj (go a, go b)
  | Plus (a,b) -> Plus (go a, go b)
  | Ex (v,b) -> Ex (v, go b)
  | Un (v,b) -> Un (v, go b)
  | RECIP (a,b) -> RECIP (go a, go b)
  | R (a,b) -> R (go a, go b)
  | Run (a,b,c) -> Run (go a, go b, go c)
  | Rex (a,b,c) -> Rex (go a, go b, go c)
  | RestrEx (v,psi,phi) -> RestrEx (v, go psi, go phi)
  | Fu a -> Fu (go a)
  | D (q,a,b,c) -> D (q, go a, go b, go c)
  | Com (q,a,b,c) -> Com (q, go a, go b, go c)
  | Num (n,a,b,c) -> Num (n, go a, go b, go c)
  | PQ (q,a,b) -> PQ (q, go a, go b)
  | PlurPart (a,b) -> PlurPart (go a, go b)
  | AtPlurPart (a,b) -> AtPlurPart (go a, go b)
  | Part (a,b) -> Part (go a, go b)
  | Identity (a,b) -> Identity (go a, go b)
  | NonIdentity (a,b) -> NonIdentity (go a, go b)
  | Iota (v,phi) -> Iota (v, go phi)
  | PIota (v,phi) -> PIota (v, go phi)
  | Sing a -> Sing (go a)
  | other -> other)
let has_name e = let found = ref false in
  ignore (map_bottom_up (fun x -> (match x with Name _ -> found := true | _ -> ()); x) e); !found
(* D184: Opq changes only how names denote, so over a name-free content it is the identity *)
let drop_vacuous_opq e = map_bottom_up (function T ("Opq", [_; _; p]) when not (has_name p) -> p | x -> x) e


(* presuppositional half of application: (beta alpha)^pi = beta^pi & alpha^pi & beta^h(alpha^a); recognize.ml calls this one implementation *)

let andp x y = match x, y with
  (* a failure in the pi coordinate propagates; Top must never mean failed *)
  | Uncomposed, _ | _, Uncomposed -> Uncomposed
  | Top, _ -> y
  | _, Top -> x
  | _ -> Conj (x, y)

(* conjoin under any remaining abstraction; refuses when both sides are still functors *)
let rec andp_under x y = match x, y with
  (* both still functors: the binder pairing is ambiguous *)
  | Lambda _, Lambda _ -> Uncomposed
  | Lambda (t, f), _ -> Lambda (t, fun v -> andp_under (f v) y)
  (* functor's pi saturated, argument's still a function: push under the argument's binder *)
  | _, Lambda (t, g) -> Lambda (t, fun v -> andp_under x (g v))
  | _, _ -> andp x y

(* the pi coordinate of an application (bpi/bh the functor's, aa/api the argument's), with the heritage the result carries *)
let presup_of_application bpi bh aa api =
  let applied = match bpi with Lambda _ -> apply bpi aa | p -> p in
  match bh with
  | Trivial -> (andp_under applied api, Trivial)
  | Herit f -> (andp_under (andp_under applied api) (f aa), Trivial)
  | Stage f -> (andp_under applied api, f aa)
  (* alpha^pi is not conjoined here: f places it, e.g. under an implication *)
  | Filter f -> (andp_under applied (f aa api), Trivial)
  | Defer | Held _ -> (andp_under applied api, Trivial)

(* the whole rule, on pairs. Returns <at-issue, presuppositional>. *)
let apply2 (ba, bpi, bh) (aa, api) =
  let (pi, _) = presup_of_application bpi bh aa api in (apply ba aa, pi)

(* predicate modification: two one-place predicates over the same domain conjoin *)
let predicate_modification = fun lexp rexp ->
  match (read_type lexp), (read_type rexp) with
  | CF (a, TF), CF (b, TF) when a = b ->
      Lambda (a, function x -> Conj (naiveapply lexp x, naiveapply rexp x))
  | _ -> Uncomposed;;

(* plural event identification: alpha takes (xx,ee), beta takes (ee,e'); one direction only, and not vjoin *)
let plural_event_identification = fun lexp rexp ->
  match (read_type lexp), (read_type rexp) with
  | CF (PE, CF (PS, TF)), CF (PS, CF (S, TF)) ->
      Lambda (PE, function xx -> Lambda (PS, function ee -> Lambda (S, function e' ->
        Conj (naiveapply (naiveapply lexp xx) ee,
              naiveapply (naiveapply rexp ee) e'))))
  | _ -> Uncomposed;;

(* the rule set: FA both ways, predicate modification, plural event identification, singleton shift; function_application is its alias *)
let  compose  = fun lexp rexp -> 
(* a failure on either side propagates; this must precede the Vcs identity rules *)
if lexp = Uncomposed || rexp = Uncomposed then Uncomposed else
(* an absence of computation is not an empty meaning, so it does not compose either *)
if lexp = NoSemantics || rexp = NoSemantics then NoSemantics else
if lexp = Vcs () then rexp else
if rexp = Vcs () then lexp else
match (read_type lexp), (read_type rexp)
with
  (* function application first, in both directions *)
  | CF (a,b) ,c when a = c -> apply lexp rexp                    (*FA*)
  | a, CF (b,c) when a = b -> apply rexp lexp                    (*FA converse*)
  (* then predicate modification, which FA above has already declined *)
  | CF (a,TF), CF (b,TF) when a = b -> predicate_modification lexp rexp
  (* then plural event identification, reached only after FA, its converse and PM decline *)
  | CF (PE, CF (PS, TF)), CF (PS, CF (S, TF)) -> plural_event_identification lexp rexp
  (* D201: the same rule with an atomic agent; the agent is passed through, so only its type is generalised *)
  | CF (E, CF (PS, TF)), CF (PS, CF (S, TF)) ->
      Lambda (E, function x -> Lambda (PS, function ee -> Lambda (S, function e' ->
        Conj (naiveapply (naiveapply lexp x) ee, naiveapply (naiveapply rexp ee) e'))))
  (* u-agential route: plural event identification with the singleton shift on the shared event *)
  | CF (E, CF (S, TF)), CF (PS, CF (S, TF)) ->
      Lambda (E, function x -> Lambda (S, function e -> Lambda (S, function e' ->
        Conj (naiveapply (naiveapply lexp x) e,
              naiveapply (naiveapply rexp (Sing e)) e'))))
  (* singleton shift, last so a coercion cannot mask a real composition failure *)
  | CF (PS, _), S -> apply lexp (Sing rexp)
  | S, CF (PS, _) -> apply rexp (Sing lexp)
  | _ -> Uncomposed;;

let function_application = compose;; 

(* an object quantifier scopes under the event binder: lam x lam s. phi with Q gives lam s. Q(lam x. phi), leaving s for Caus and Voice *)
let quantify_in_under_event = fun q clause ->
  (* check q's type: naiveapply passes a non-functor through, so a term here would yield a vacuous event abstraction *)
  match read_type q, clause with
  | CF (CF ((E | PE) as qa, TF), TF), Lambda (ca, f) when qa = ca ->
      (* the body must be a single event abstraction; the Caus/Voice shape is refused here and closed by close_events_under_binder *)
      let probe = if ca = PE then PV "xxqz" else V "qz" in
      (match read_type (f probe) with
       | CF (S, TF) ->
           Lambda (S, function s ->
             naiveapply q (Lambda (ca, function x -> naiveapply (f x) s)))
       | _ -> Uncomposed)
  | _ -> Uncomposed

(* an adnominal quantifier scopes inside its modifier: lam y lam x. phi(x,y) with Q gives lam x. Q(lam y. phi(x,y)); same type guard as the event rule *)
let quantify_in_under_property = fun q clause ->
  match read_type q, clause with
  | CF (CF ((E | PE) as qa, TF), TF), Lambda (ca, f) when qa = ca ->
      (match read_type (f (if ca = PE then PV "xxqz" else V "qz")) with
       | CF (E, TF) -> Lambda (E, function x -> naiveapply q (Lambda (ca, function y -> naiveapply (f y) x)))
       | _ -> Uncomposed)
  | _ -> Uncomposed

(* lam y lam x lam s. phi with Q gives lam x lam s. Q(lam y. phi), for a participle's object or a recipient; x may be an object-control property (D112), no wider *)
let quantify_in_under_two = fun q clause ->
  match read_type q, clause with
  | CF (CF ((E | PE) as qa, TF), TF), Lambda (ca, f) when qa = ca ->
      let probe = if ca = PE then PV "xxqz" else V "qz" in
      (match read_type (f probe) with
       | CF ((E | PE | CF (E, CF (S, CF (S, TF))) | CF (PE, CF (PS, CF (S, TF)))
            (* D511: the infinitive with a missing object, over its subject and its object *)
            | CF (E, CF (E, CF (S, CF (S, TF)))) | CF (PE, CF (E, CF (PS, CF (S, TF))))) as xa, CF (S, TF)) ->
           Lambda (xa, function x -> Lambda (S, function s ->
             naiveapply q (Lambda (ca, function y -> naiveapply (naiveapply (f y) x) s))))
       (* D511: the quantified recipient of `gave a boy some water to drink', above the theme and that infinitive *)
       | CF ((E | PE) as ta, CF ((CF (E, CF (E, CF (S, CF (S, TF)))) | CF (PE, CF (E, CF (PS, CF (S, TF))))) as pa, CF (S, TF))) ->
           Lambda (ta, function t -> Lambda (pa, function p -> Lambda (S, function s ->
             naiveapply q (Lambda (ca, function y -> naiveapply (naiveapply (naiveapply (f y) t) p) s)))))
       | _ -> Uncomposed)
  | _ -> Uncomposed

(* D307: CoLoc(x,e) marks a coordinated conjunct's own event x as located as the clause event e *)
let coloc = "CoLoc"
let any_node p e = let f = ref false in ignore (map_bottom_up (fun x -> (if not !f && p x then f := true); x) e); !f
let is_coloc_to v = function T (n, [_; w]) -> n = coloc && w = v | _ -> false
let rec conj_leaves = function Conj (a, b) -> conj_leaves a @ conj_leaves b | x -> [x]
let conj_or dflt = function [] -> dflt | c :: cs -> List.fold_left (fun a b -> Conj (a, b)) c cs
(* at e's existential binder, every conjunct that mentions e and links nothing to it moves onto each CoLoc(x,e) with x for e; the binder, then vacuous, goes *)
let distribute_coloc e =
  if not (any_node (function T (n, _) -> n = coloc | _ -> false) e) then e else
  map_bottom_up (function
    | Ex (v, b) when any_node (is_coloc_to v) b ->
        let rec peel = function Ex (u, c) -> let (us, c') = peel c in (u :: us, c') | c -> ([], c) in
        let (us, c) = peel b in
        let mentions l = any_node (fun x -> x = v) l and links l = any_node (is_coloc_to v) l in
        let leaves = conj_leaves c in
        let conds = List.filter (fun l -> mentions l && not (links l)) leaves in
        let keep = List.filter (fun l -> links l || not (mentions l)) leaves in
        let at x = conj_or (Identity (x, x)) (List.map (map_bottom_up (fun y -> if y = v then x else y)) conds) in
        let place = map_bottom_up (function T (n, [x; w]) when n = coloc && w = v -> at x | y -> y) in
        let body = conj_or (Identity (v, v)) (List.map place keep) in
        let rebuilt = List.fold_right (fun u c -> Ex (u, c)) us body in
        if any_node (fun x -> x = v) rebuilt then Ex (v, rebuilt) else rebuilt
    (* D460: a coordination that closes its Voice events leaves the clause's Voice binder vacuous *)
    | Ex (((V _ | PV _) as v), b) when (match read_type v with S | PS -> true | _ -> false) && not (any_node (fun x -> x = v) b) -> b
    | y -> y) e

(* closes the events inside a quantificational subject's binder, so the subject scopes over <E,t> *)
let rec close_events_under_binder = fun expr ->
  match expr with
  | Lambda ((PE | E) as v, f) -> Lambda (v, function x -> existential_closure_top (f x))
  | e -> existential_closure_top e

(* existential closure over event lambdas at the top of the derivation; not restricted existential closure, and never a repair for a failed composition *)
and existential_closure_top = fun expr ->
  let rec go e = match e with
    | Lambda (PS, f) -> let v = PV (genplurevent 1) in Ex (v, go (f v))
    | Lambda (S,  f) -> let v = V  (genevent 1)     in Ex (v, go (f v))
    | _ -> e
  in distribute_coloc (go expr);;

(*Outputs ASCII symbols*)
let ftrtostr = function 
  | (slee,Cat) -> List.assoc slee selectee_index
  | (slee,Left) -> "="^(List.assoc slee selectee_index)^"(l)"
  | (slee,Right) -> "="^(List.assoc slee selectee_index)^"(r)"
  | (slee,RightB) -> "=|"^(List.assoc slee selectee_index)^"(r)"
  | (slee,RightO) -> "=o"^(List.assoc slee selectee_index)^"(r)"
  | (slee,RightATB) -> "=atb"^(List.assoc slee selectee_index)^"(r)"
  | (slee,RightQ) -> "=q"^(List.assoc slee selectee_index)^"(r)"
  | (slee,CLeftO) -> "=<o"^(List.assoc slee selectee_index)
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
  | (slee,RightB) -> "$=\\!|$"^(List.assoc slee selectee_index)^"$(\\textsf{r})$"
  | (slee,RightO) -> "$=_o$"^(List.assoc slee selectee_index)^"$(\\textsf{r})$"
  | (slee,RightATB) -> "$=_{atb}$"^(List.assoc slee selectee_index)^"$(\\textsf{r})$"
  | (slee,RightQ) -> "$=_q$"^(List.assoc slee selectee_index)^"$(\\textsf{r})$"
  | (slee,CLeftO) -> "$=\\!<_{o}$"^(List.assoc slee selectee_index)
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

(* must cover every `value' constructor: warnings are off (-w -a), so a missing case is a runtime Match_failure *)
let rec typetostring = fun tipe -> match tipe with
  | E-> "e"
  | S -> "s"
  | TF-> "t"
  | PE-> "E"
  | PS-> "V"
  | I -> "i"
  | W -> "w"
  | Deg -> "n"
  | CF(a,b)-> "<"^(typetostring( a))^","^(typetostring(b))^">"
  | EMPTY-> "Empty";;

(* text-mode LaTeX; like typetostring, must cover every `value' constructor *)
let  typetotex = fun tpe -> 
let rec totex = fun tipe -> match tipe with
  | E-> "\\mtt{e}"
  | S -> "\\mtt{s}"
  | TF-> "\\mtt{t}"
  | PE-> "\\mtt{E}"
  | PS-> "\\mtt{V}"
  | I -> "\\mtt{i}"
  | W -> "\\mtt{w}"
  | Deg -> "\\mtt{n}"
  | CF(a,b)-> "{\\<"^(totex a)^"\\text{,}"^(totex b)^">}"
  | EMPTY-> "\\mtt{EMPTY}" in
match tpe with
  | CF(a,b) -> "\\ensuremath{<}"^(totex a)^"\\text{,}"^(totex b)^"\\!\\!\\ensuremath{>}"
  | _ -> totex tpe;;

(* leaves of the derivation: every matching lexical entry, so the chart carries lexical ambiguity *)
let lexical lxcn = fun sym  -> 
  let matches = List.filter (function x -> Inflection.mem 
    (String.lowercase_ascii sym) (x.Lxcn.morphology)) lxcn in
  List.fold_left (fun acc lexent ->
      Derivation_set.add
        (Derivation.Lexical (Vcs (), Terminal lexent.Lxcn.syntactic_cat,
                             lexent.Lxcn.expression)) acc)
    Derivation_set.empty matches;;

(*Leaves of derivation process for syntax only*)
let mgleaves lxcn = fun sym  -> 
try 
  let lexent = List.find (function x-> Inflection.mem 
    (String.lowercase_ascii sym) (x.Lxcn.morphology)) lxcn in
  let trmnl =  Terminal lexent.Lxcn.syntactic_cat in
  Derivation_set.singleton (Derivation.Lexical (Vcs (), trmnl , NoSemantics))
with _ -> Derivation_set.empty;;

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

(* D348: heads whose (K,Pos) checks an object's case, so it never checks a nominative's KNom *)
let oblique_case_cats = [P; PA; BhfOf; ForP; AGRIO; LApplP; SubVP; ToQh]
let oblique_case_site rest = List.exists (fun c -> List.mem (c, Cat) rest) oblique_case_cats
(* licensor x checks licensee y, rest being the licensor's features after x; Recognize.move uses the same rule *)
let case_checks x y rest =
  y = x || ((x = KObj || x = KObj2 || x = KPw) && y = K)
  || (x = KNom2 && y = KNom) || (x = K && y = KNom && not (oblique_case_site rest))

(*Find unique matching maximal projection if available*)
let moving_term = fun tr selctr -> 
(* a KObj or KObj2 licensor matches a K licensee; Recognize.move and switch_to_minus need the same rule *)
let matchposmin = fun lftr rftr -> match (lftr,rftr) with
  | ((a,Minus)::_,(b,selctr)::rest) ->  case_checks b a rest
  | ((a,SMinus)::_,(b,selctr)::rest) ->  case_checks b a rest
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
  (* KObj licenses a DP's K; lib/recognize.ml carries the same rule, and a feature added to one parser must be added to both *)
  | (KObj,Pos) -> (K,Minus)
  | (KObj2,Pos) -> (K,Minus)
  | (KPw,Pos) -> (K,Minus)
  | (KNom2,Pos) -> (KNom,Minus)
  | (a,Pos) -> (a,Minus)
  | (a,SPos) -> (a,SMinus)
  |_-> raise FailedMove;;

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
  (* a parked daughter's child stage sits at its MinusJoin feature, one feature on, since recall_stage applies checkfeature itself *)
  let childs =
    let parked_left  = (fst !whjn) = 1 in
    let parked_right = (fst !whjn) = 2 in
    let l = if parked_left  then repl_syn_stage lstage (checkfeature (get_term lstage)) else lstage in
    let r = if (fst !whjn) = 11 then change_index rstage varb
            else if parked_right then repl_syn_stage rstage (checkfeature (get_term rstage))
            else rstage in
    [ l ; r ] in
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
(* EmptyFeatureList means the merge does not apply, as when two features are consumed and one is left; named, not a catch-all *)
with NoMerge | EmptyFeatureList  ->  Derivation_set.empty;;

let njoin = fun curexp conjs -> match conjs with
  | [] -> curexp
  | ls ->  (Lambda (E, function e -> (List.fold_left (fun prev cur -> Conj ((apply (get_expr cur) e),prev)) (apply curexp e) ls)));;

(* apply by type, not by assumed order; with a Voice head this is Kratzer's event identification, TESS's own rule *)
let apply_xs = fun e x s -> match read_type e with
  | CF (E, CF (S, _)) -> apply (apply e x) s      (* <e,<v,t>> : individual, then event *)
  | CF (S, CF (E, _)) -> apply (apply e s) x      (* <v,<e,t>> : event, then individual *)
  | CF (S, _)         -> apply e s                (* <v,t>     : event only *)
  | CF (E, _)         -> apply e x                (* <e,t>     : individual only *)
  | _                 -> e;;

let vjoin = fun curexp conjs -> match conjs with
  | [] -> curexp
  | ls ->  (Lambda (E, function x -> (Lambda (S, function s ->
      (List.fold_left (fun prev cur -> Conj ((apply_xs (get_expr cur) x s), prev))
         (apply_xs curexp x s) ls)))));;

let vpjoin = fun curexp conjs -> match conjs with
  | [] -> curexp
  | ls ->  (Lambda (S, function s -> (List.fold_left (fun prev cur -> Conj ((apply (get_expr cur) s),prev)) (apply curexp s) ls)));;

let join = fun stage ->
  let trm = (get_term stage) in
  let expr = (get_expr stage) in
  match (head trm) with
  |  ( _ , (NP, Join)::_) -> let newexpress = njoin expr (recall_stage (NP, MinusJoin) stage) in    
      (Derivation.Move ((get_stage stage,checkfeature trm, newexpress), check_all_features (NP, Join) stage ))
  |  ( _ , (VB, Join)::_)  ->  let newexpress = vjoin expr (recall_stage (VB, MinusJoin) stage) in     
      (Derivation.Move ((get_stage stage,checkfeature trm, newexpress), check_all_features (VB, Join) stage ))
  |  ( _ , (VBg, Join)::_)  ->  let newexpress = vjoin expr (recall_stage (VBg, MinusJoin) stage) in
      (Derivation.Move ((get_stage stage,checkfeature trm, newexpress), check_all_features (VBg, Join) stage ))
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
   (* the moved element scopes over the clause only if it is a functor over it; otherwise the movement only checks case *)
   let composed =
     (* explicit pass-through when the stage index does not apply to the clause *)
     let inner = (match (try apply eh x with _ -> Uncomposed) with
                  | Uncomposed | NoSemantics -> eh | r -> r) in
     (match (try read_type q with _ -> EMPTY) with
      | CF (a, _) when a = (try read_type inner with _ -> EMPTY) -> apply q inner
      | _ -> eh) in
   let tamper = snd_ft_check_all_features f stage   in
 if selector = SPos 
 then let newtrm = checkfeature (replstree tmr (moved_term) (checkfeature moved_term)) in
 Derivation.Move ( (stage_number,newtrm,  composed), tamper)
 else let newtrm = RNode ((replstree (get_term moved_stage) (Terminal (head (get_term moved_stage))) (Terminal (fst (head (get_term moved_stage)),[])    )), 
     checkfeature (replstree tmr (moved_term) (checkfeature moved_term))) in
  Derivation.Move ((stage_number,newtrm , composed), tamper) in
 Derivation_set.singleton try_move 
with _ ->  Derivation_set.empty ;;

(* a head is insertable only if its surface form is a null marker, never by inflection-list membership *)
let is_null_form w =
  w = "" || w = "\\emp" || w = "eemp" || w = "//eemp" || w = "(/)";;

let empty_heads lxcn =
  List.fold_left (fun acc (e : Lxcn.t) ->
      let w = match fst e.Lxcn.syntactic_cat with x :: _ -> x | [] -> "" in
      if is_null_form w
      then Derivation_set.add
             (Derivation.Lexical (Vcs (), Terminal e.Lxcn.syntactic_cat, e.Lxcn.expression)) acc
      else acc)
    Derivation_set.empty lxcn;;

let empty_rounds = ref 0;;   (* 0 takes annotated input as written; >0 also inserts null functional heads, adding unchecked readings *)

(*Generate phrase-structure chart*)
let populate_chart = fun lxcn sentence ->
let n = (List.length sentence) in
let chart = ref (Array.make_matrix (n+1) (n+1) Derivation_set.empty)  in
reset_all_var ();
let eh = empty_heads lxcn in
for i = 0 to n do !chart.(i).(i) <- eh done;
let absorb i j =
  let r = ref 0 and go = ref true in
  while !go && !r < !empty_rounds do
    let before = Derivation_set.cardinal !chart.(i).(j) in
    !chart.(i).(j) <- Derivation_set.union !chart.(i).(j)
        (allpairs merge !chart.(i).(i) !chart.(i).(j));
    !chart.(i).(j) <- Derivation_set.union !chart.(i).(j)
        (allpairs merge !chart.(i).(j) !chart.(j).(j));
    !chart.(i).(j) <- (allind move !chart.(i).(j));
    go := Derivation_set.cardinal !chart.(i).(j) > before;
    incr r
  done in
for j = 1 to n do
  !chart.(j-1).(j) <- lexical lxcn (List.nth sentence (j-1) ) ;
  absorb (j-1) j;
  for i = (j-2) downto 0 do
   for k = (i+1) to (j-1) do
 !chart.(i).(j) <- Derivation_set.union !chart.(i).(j)  (allpairs merge !chart.(i).(k)  !chart.(k).(j));
 !chart.(i).(j) <- (allind move !chart.(i).(j))
   done ;
   absorb i j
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

(* syntax-only merge and move: every meaning is NoSemantics *)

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
  ( whjn := (10,snd (head right)); (NoSemantics) )
  else if (snd ftr) = SMinus then 
  ( whjn := (11,[]); (NoSemantics) )
  else if (snd  ftl) = MinusJoin then (whjn := (1,[]);  (NoSemantics) )
  else if (snd ftr) = MinusJoin then (whjn := (2,[]);  (NoSemantics))
  else (whjn := (0,[]); (NoSemantics)) in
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
      (Derivation.Move ((get_stage stage,checkfeature trm, NoSemantics), check_all_features  (NP, Join) stage ))
  |  ( _ , (VB, Join)::_)  ->     
      (Derivation.Move ((get_stage stage,checkfeature trm, NoSemantics), check_all_features  (VB, Join) stage ))
  |  ( _ , (VP, Join)::_) ->
      (Derivation.Move ((get_stage stage,checkfeature trm, NoSemantics), check_all_features  (VP, Join) stage ))
 | _ -> stage;; 

let mgclose = fun stage ->
  let trm = (get_term stage) in
  match (head trm) with
  |  ( _ ,(PhV,Cat )::_) ->  
      (Derivation.Move  ((get_stage stage,checkfeature trm , (NoSemantics)), stage ))
  |  ( _ ,(PhN,Cat)::_) -> 
      (Derivation.Move  ((get_stage stage,checkfeature trm , (NoSemantics)), stage ))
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
   let composed =  NoSemantics  in
    let tamper = snd_ft_check_all_features f stage   in
 if selector = SPos 
then let newtrm = checkfeature (replstree tmr (moved_term) (checkfeature moved_term)) in
 Derivation.Move ( (stage_number,newtrm,  composed), tamper)
 else let newtrm = RNode ((replstree (get_term moved_stage) (Terminal (head (get_term moved_stage))) (Terminal (fst (head (get_term moved_stage)),[])    )), 
     checkfeature (replstree tmr (moved_term) (checkfeature moved_term))) in
  Derivation.Move ((stage_number,newtrm , composed), tamper) in
 Derivation_set.singleton try_move 
with _ ->  Derivation_set.empty ;;

(*Generate syntax-only phrase-structure tree*)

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

(* tree writer for the AT&T dot format, after John Hale *)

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
let writesynqtree sty name trlst =
  let oc = open_out name in
  output_string oc (preamble^"

\\begin{tikzpicture}["^sty^",scale=1] 
\\Tree "^(q_of_syn_tree trlst)^"  
  %\\draw[ dotted,thick,->] (t)..controls +(north east:5) and +(east:5) .. (det);
\\end{tikzpicture}

"^enddoc);
  close_out oc;;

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

let rec readableLF  = function lf -> match lf with
  | RestrEx (v, psi, phi) -> "E "^v^" : "^(readableLF psi)^" . "^(readableLF phi)
  | Top -> "T"   (*the trivial presupposition*)
  | V string -> string
  | PV string -> string
  | Name string -> string
  | Now -> "now"
  | Vcs () -> "!!!VACUOUS!!!"
  | Uncomposed -> "!!!UNCOMPOSED!!!"
  | NoSemantics -> "!!!NO-SEMANTICS!!!"
  | Iota (v, phi) -> "the "^v^"["^(readableLF phi)^"]"
  | Sing e -> "{"^(readableLF e)^"}" 
  | PIota (v, phi) -> "the-pl "^v^"["^(readableLF phi)^"]" 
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
  (* Gen prints although Eval refuses it, so its readings stay inspectable *)
  | D (Gen,string,lambda1,lambda2) -> "[Gen("^(readableLF string)^"): "^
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
  | Now -> "now"
  | Vcs () -> "!!!VACUOUS!!!"
  | Uncomposed -> "!!!UNCOMPOSED!!!"
  | NoSemantics -> "!!!NO-SEMANTICS!!!"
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
  | Sing e -> "\\{"^(tex_writer e)^"\\}"
  | PIota (v, phi) -> "\\iota_{pl} "^v^"["^(tex_writer phi)^"]"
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

(* constraint tests over a lexicon; better applied to the lexicon-deriving functions *)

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

(*Head-complement order or complement-head order test: returns a pair of lexicon lists containing any phrases with Left or Right initial features respectively (if any). Constraint is violated if both lists are nonempty. *)
let hdcmplmntordr = function (lang:Lxcn.t list) ->
 let islrmerge = function x -> match x with 
     (_,(_,Right)::_) -> ([],[x])
   | (_,(_,Left)::_)-> ([x],[])
   |_-> ([],[]) in
  match List.split (List.fold_left (fun prev cur -> (islrmerge (cur.Lxcn.syntactic_cat))::prev) [] lang) with
(l,r)->(List.flatten l,List.flatten r);;
