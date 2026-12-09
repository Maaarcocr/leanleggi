import LeanLeggi.Codice.Base
/-!
# TU giustizia tributaria (D.Lgs. 175/2024): shared vocabulary

Used by every file under `LeanLeggi/Codice/GiustiziaTributaria/`.
Dates are `Giorno` (days from an arbitrary origin); ages and seniority are in
whole years (`Nat`) unless stated; months are counted as `Nat`.
-/
namespace LeanLeggi.Codice.GiustiziaTributaria
open LeanLeggi.Codice

/-- Degree of the tax court. -/
inductive Grado
  | primo | secondo
  deriving DecidableEq, Repr

/-- Kinds of magistrate the act draws on (tributari and the four other
magistrature). -/
inductive Magistratura
  | tributaria | ordinaria | amministrativa | contabile | militare
  deriving DecidableEq, Repr

/-- Status of a member of a tax court: professional tax magistrate
(recruited by concorso, art. 5) or honorary tax judge of the ruolo unico
(art. 2 c. 2), or a magistrate of another order. -/
inductive Componente
  | magistratoTributario
  | giudiceTributario
  | altroMagistrato (m : Magistratura)
  deriving DecidableEq, Repr

/-- Kinship or relationship to another person. -/
inductive Rapporto
  | coniuge | convivente | parente (grado : Nat) | affine (grado : Nat) | nessuno
  deriving DecidableEq, Repr

/-- «parenti fino al secondo grado, gli affini in primo grado, il coniuge o il
convivente» (artt. 14 cc. 1, 3). -/
def rapportoStretto : Rapporto → Bool
  | .coniuge | .convivente => true
  | .parente g => decide (g ≤ 2)
  | .affine g => decide (g ≤ 1)
  | .nessuno => false

/-- Whether `d` falls within `n` days after `inizio` (inclusive). -/
def entroGiorni (inizio d : Giorno) (n : Int) : Bool := decide (d ≤ inizio + n)

/-- Months: 1 month counted as 30 days only where the act itself speaks of
days; elsewhere deadlines in months are kept as month counts. A date in
(year, month) form for month-denominated deadlines. -/
structure Mese where
  anno : Nat
  mese : Nat  -- 1..12
  deriving DecidableEq, Repr

/-- Add `n` months to a (year, month). -/
def Mese.piu (m : Mese) (n : Nat) : Mese :=
  let t := m.anno * 12 + (m.mese - 1) + n
  ⟨t / 12, t % 12 + 1⟩

/-- Total months index, for comparisons. -/
def Mese.indice (m : Mese) : Nat := m.anno * 12 + (m.mese - 1)

/-- Organs and authorities the act assigns competences to. -/
inductive Organo
  | consiglioPresidenza            -- Consiglio di presidenza della giustizia tributaria
  | presidenteConsiglioPresidenza
  | ministroEconomia               -- Ministro dell'economia e delle finanze
  | presidenteConsiglioMinistri
  | presidenteCorte (g : Grado)
  | presidenteSezione
  | dipartimentoGiustiziaTributaria
  | ufficioSegreteria
  | corte (g : Grado)
  | giudiceMonocratico
  | cassazione
  deriving DecidableEq, Repr

end LeanLeggi.Codice.GiustiziaTributaria
