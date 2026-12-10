/-!
# Core model of an Italian legislative act

An act (`Atto`) is a list of articles; an article is a list of commi.  Article
and comma numbers are kept as Normattiva prints them (`"7-bis"`, `"15-bis.1"`).
Old acts (DPR 600, 602, 633 of 1972-73) do not number their commi: those are
counted from the line breaks of the official text and flagged `desunti`.

A cross-reference (`Rinvio`) names a target act, article and optionally a
comma.  `check` resolves a reference against a corpus and returns the fault,
if any.  Every fault reported in `FINDINGS.md` is restated as a theorem in
`LeanLeggi/Findings.lean` and proved by `decide` against this model.
-/
namespace LeanLeggi

inductive Vigenza where
  | vigente
  | abrogato
  deriving DecidableEq, Repr

structure Comma where
  num : String
  vig : Vigenza
  deriving DecidableEq, Repr

structure Articolo where
  num : String
  vig : Vigenza
  /-- `true` when the official text does not number the commi and they were
  counted from the line breaks of the Normattiva text (DPR 600/602/633). -/
  desunti : Bool
  commi : List Comma
  deriving DecidableEq, Repr

structure Atto where
  slug : String
  urn : String
  articoli : List Articolo
  deriving Repr

/-- Where a reference was found. -/
structure Sito where
  atto : String
  art : String
  comma : String
  deriving DecidableEq, Repr

inductive Origine where
  /-- Normattiva `<ref href=...>` markup. -/
  | marcato
  /-- Citation parsed from the text with no act designator: same act. -/
  | testuale
  /-- Bare "comma N": same article. -/
  | stessoArticolo
  /-- Citation parsed from the text and followed by the designator of
  another act of the corpus ("del decreto del Presidente della Repubblica
  22 dicembre 1986, n. 917"). -/
  | testualeEsterno
  deriving DecidableEq, Repr

structure Rinvio where
  sito : Sito
  atto : String
  art : String
  comma : Option String
  origine : Origine
  deriving DecidableEq, Repr

inductive Fault where
  /-- The cited article does not exist in the act. -/
  | articoloInesistente
  /-- The cited article exists but has been repealed. -/
  | articoloAbrogato
  /-- The cited article exists but has no such comma. -/
  | commaInesistente
  /-- The cited comma exists but has been repealed. -/
  | commaAbrogato
  deriving DecidableEq, Repr

abbrev Corpus := List Atto

def Atto.articolo? (a : Atto) (n : String) : Option Articolo :=
  a.articoli.find? (·.num == n)

def Articolo.comma? (a : Articolo) (n : String) : Option Comma :=
  a.commi.find? (·.num == n)

/-- An article whose commi are not numbered in the official text. -/
def Articolo.nonNumerato (a : Articolo) : Bool :=
  match a.commi with
  | [c] => c.num == ""
  | _ => false

def Corpus.atto? (c : Corpus) (slug : String) : Option Atto :=
  c.find? (·.slug == slug)

/-- Resolve a reference. `none` means the target exists and is in force
(or cannot be checked at comma level because the article is unnumbered). -/
def check (c : Corpus) (r : Rinvio) : Option Fault :=
  match c.atto? r.atto with
  | none => none  -- act outside the corpus: not checked
  | some atto =>
    match atto.articolo? r.art with
    | none => some .articoloInesistente
    | some a =>
      if a.vig = .abrogato then some .articoloAbrogato else
      match r.comma with
      | none => none
      | some n =>
        if a.nonNumerato then none else
        match a.comma? n with
        | none => some .commaInesistente
        | some cm => if cm.vig = .abrogato then some .commaAbrogato else none

/-- Structural well-formedness of an act: article numbers are unique and,
inside each article, comma numbers are unique. -/
def nodupB {α} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupB xs

def Atto.numerazioneUnivoca (a : Atto) : Bool :=
  nodupB (a.articoli.map (·.num)) && a.articoli.all (fun ar => nodupB (ar.commi.map (·.num)))

end LeanLeggi

namespace LeanLeggi

/-- The leading integer of a comma number: `"3-bis"` ↦ `3`, `"2.1"` ↦ `2`. -/
def baseNum (s : String) : Nat :=
  (s.takeWhile Char.isDigit).toNat!

/-- Plain comma numbers (`"1"`, `"2"`, …, no `-bis` or `.1` suffix). -/
def Articolo.numeriSemplici (a : Articolo) : List Nat :=
  (a.commi.filter fun c => c.num ≠ "" && !c.num.startsWith "0" && c.num.all Char.isDigit).map (baseNum ·.num)

/-- The plain commi of an article are numbered `1, 2, …, n` with no gaps.
Repealed commi keep their number in the consolidated text, so a gap means a
comma is missing from the text, or two commi were merged. -/
def Articolo.numerazioneConsecutiva (a : Articolo) : Bool :=
  let ns := a.numeriSemplici
  ns == (List.range ns.length).map (· + 1)

def Atto.lacuneNumerazione (a : Atto) : List String :=
  (a.articoli.filter fun ar => ar.vig = .vigente && !ar.desunti && !ar.numerazioneConsecutiva).map (·.num)

end LeanLeggi
