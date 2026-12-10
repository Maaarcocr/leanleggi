import LeanLeggi.Codice.Sanzioni.CollegamentiA
import LeanLeggi.Codice.GiustiziaTributaria.CollegamentiA
import LeanLeggi.Codice.Versamenti.Art089_104
import LeanLeggi.Codice.Versamenti.Art105_120
import LeanLeggi.Codice.Adempimenti.Art291_294
import LeanLeggi.Codice.Adempimenti.Art348_363
import LeanLeggi.Codice.ImposteRedditi.Art081_093
/-!
# Links from the TU sanzioni and the TU giustizia tributaria to other testi unici

Inputs of the two acts that another testo unico computes:

* TU sanzioni art. 21 c. 2 (enforceable part of a judgment) ← TU giustizia
  tributaria art. 126, itself fed by TU versamenti art. 94 c. 1;
* TU giustizia art. 102 cc. 1, 3, 4 (conciliation) ← TU sanzioni artt.
  69-tricies and 69-triciesbis, TU adempimenti art. 353;
* TU giustizia artt. 96 c. 9, 106 c. 6, 117 c. 5 (interest during
  suspension) ← TU versamenti art. 118 c. 2;
* TU sanzioni art. 6 c. 7 (interest) ← TU versamenti art. 98;
* TU sanzioni art. 22 c. 1 (special term) ← TU adempimenti art. 293;
* TU sanzioni art. 69-triciessemel ← TU adempimenti art. 294 cc. 1–2;
* TU sanzioni art. 98 c. 2 ← TU giustizia artt. 119 and 124.

Each wired variant keeps the `@fonte` tags of the declaration it wires and
names its target with `@collega`; a theorem states it equals the original
applied to the target. The interactions found are proved at the end.
-/
namespace LeanLeggi.Codice.Collegamenti.SanzioniGiustizia
open LeanLeggi.Codice

/-! ## TU sanzioni art. 21 c. 2 ← TU giustizia art. 126 ← TU versamenti art. 94 -/

/-- @fonte tu_giustizia_trib 126 1
@fonte tu_giustizia_trib 126 5
@collega tu_versamenti 94 1
«l'ammontare dovuto nella pendenza del giudizio di primo grado» (letter d)
for the tax: the provisional roll entry of art. 94 c. 1 TU versamenti, «per
un terzo degli ammontari corrispondenti agli imponibili … accertati». -/
def importoDaVersareTributo (impostaAccertata giaVersato : Euro) (f : GiustiziaTributaria.Fase) : Euro :=
  GiustiziaTributaria.importoDaVersare impostaAccertata (Versamenti.iscrizioneProvvisoria impostaAccertata true)
    giaVersato f

theorem importoDaVersareTributo_eq (i g : Euro) (f : GiustiziaTributaria.Fase) :
    importoDaVersareTributo i g f =
      GiustiziaTributaria.importoDaVersare i (Versamenti.iscrizioneProvvisoria i true) g f := rfl

/-- After cassation with remand, a 90,000 euro tax: one third (30,000) is due
while the first degree is resumed. -/
theorem rinvio_un_terzo : importoDaVersareTributo 9000000 0 (.rinvioCassazione true) = 3000000 := by decide

/-- The amount decided by the latest judgment for the stage `f` (the act's
amount while no judgment has reduced it). -/
def importoDeciso (totaleAtto : Euro) : GiustiziaTributaria.Fase → Euro
  | .accoglimentoParzialePrimo d => d
  | .sentenzaSecondo d => d
  | _ => totaleAtto

/-- @fonte tu_sanzioni 21 2
@collega tu_giustizia_trib 126 1
@collega tu_giustizia_trib 126 5
«Le decisioni delle corti di giustizia tributaria sono immediatamente
esecutive nei limiti previsti dal capo IV del titolo II della parte II» of
the TU giustizia tributaria: for sanctions, art. 126 c. 5 applies the c. 1
schedule «anche nei casi in cui non e' prevista riscossione frazionata».
The amount due pending the first degree (letter d) is given: art. 94 c. 1
TU versamenti, to which it is tied for taxes, names only «imposte,
contributi e premi … nonche' i relativi interessi». -/
def esecutivaSentenzaC (sanzioniAtto dovutoPendenzaPrimo : Euro) (f : GiustiziaTributaria.Fase) : Euro :=
  Sanzioni.esecutivaSentenza (importoDeciso sanzioniAtto f)
    (GiustiziaTributaria.importoDaVersare sanzioniAtto dovutoPendenzaPrimo 0 f)

theorem esecutivaSentenzaC_eq (s p : Euro) (f : GiustiziaTributaria.Fase) :
    esecutivaSentenzaC s p f =
      Sanzioni.esecutivaSentenza (importoDeciso s f) (GiustiziaTributaria.importoDaVersare s p 0 f) := rfl

/-- 9,000 euro of sanctions: two thirds (6,000) after a first degree
rejection; a partial win at 7,000 still caps at 6,000; the second degree
amount in full. -/
theorem sanzioni_esecutive :
    esecutivaSentenzaC 900000 0 .rigettoPrimo = 600000 ∧
    esecutivaSentenzaC 900000 0 (.accoglimentoParzialePrimo 700000) = 600000 ∧
    esecutivaSentenzaC 900000 0 (.sentenzaSecondo 400000) = 400000 := by decide

/-- A chain through four provisions: the omitted-return sanction of art. 27
c. 1 TU sanzioni (120 % of 10,000 euro), contested alone (value of the
dispute = sanctions, art. 57 c. 2 TU giustizia), goes to a panel (above the
10,000 euro of art. 49), and after a first degree rejection two thirds of it
are enforceable (art. 126 c. 5). -/
theorem catena_omessa_dichiarazione :
    let s := (Sanzioni.omessaDichiarazioneRedditi (Sanzioni.euro 10000) false).min
    let atto : GiustiziaTributaria.AttoImpugnato := { tributo := 0, sanzioni := s, soloSanzioni := true }
    GiustiziaTributaria.valoreLite atto = 1200000 ∧
    GiustiziaTributaria.Collegamenti.composizioneAssegnataC .primo atto = .collegiale ∧
    esecutivaSentenzaC s 0 .rigettoPrimo = 800000 := by decide

/-! ## TU giustizia art. 102 ← TU sanzioni artt. 69-tricies, 69-triciesbis;
TU adempimenti art. 353 -/

/-- Instance of a conciliation in the terms of art. 69-tricies TU sanzioni,
from the organ before which it is perfected (art. 99 c. 5 TU giustizia
extends it to the Cassazione; the single judge sits in first degree). -/
def gradoConciliazione : GiustiziaTributaria.Organo → Option Sanzioni.GradoGiudizio
  | .corte .primo | .giudiceMonocratico => some .primo
  | .corte .secondo => some .secondo
  | .cassazione => some .cassazione
  | _ => none

/-- @fonte tu_giustizia_trib 102 1
@collega tu_sanzioni 69-tricies 1
«ferma restando la riduzione delle sanzioni prevista dall'articolo
69-trices» (sic, art. 69-tricies): the sum due with the sanctions reduced
to 40/50/60 % of the legal minimum by instance. -/
def sommaDovutaConciliazioneC (imposta interessi minimoSanzioni : Euro) (g : Sanzioni.GradoGiudizio) : Euro :=
  GiustiziaTributaria.sommaDovutaConciliazione imposta interessi (Sanzioni.sanzioneConciliazione minimoSanzioni g)

/-- @fonte tu_giustizia_trib 102 3
@collega tu_sanzioni 69-triciesbis 1
«nonche' della sanzione nella misura prevista dall'articolo 69-tricies bis»:
art. 38 c. 1 increased by half on the residual tax. -/
def importoIscrizioneRuoloC (residuoImpostaInteressiSanzioni residuoImposta : Euro) : Euro :=
  GiustiziaTributaria.importoIscrizioneRuolo residuoImpostaInteressiSanzioni
    (Sanzioni.mancatoPagamentoDefinizione residuoImposta)

/-- Equal instalments of `dovuto` in `n` parts (the last takes the
remainder). -/
def rateUguali (dovuto : Euro) (n : Nat) : List Euro :=
  if n = 0 then [] else
    let q := dovuto / n
    (List.replicate (n - 1) q) ++ [dovuto - q * (n - 1)]

/-- @fonte tu_giustizia_trib 102 4
@collega tu_adempimenti 353 2
@collega tu_adempimenti 353 3
Instalments «secondo le disposizioni previste per l'accertamento con
adesione dall'articolo 353»: «un massimo di otto rate trimestrali di pari
importo o … sedici rate trimestrali se le somme dovute superano i
cinquantamila euro» (`maxRateAdesione`). `none` when more instalments are
asked than allowed. -/
def rateizzazioneSecondoArt353C (dovuto : Euro) (rateRichieste : Nat) : Option (List Euro) :=
  if rateRichieste ≤ Adempimenti.ParteB.maxRateAdesione dovuto false then
    some (GiustiziaTributaria.rateizzazioneSecondoArt353 (rateUguali dovuto rateRichieste))
  else none

theorem sommaDovutaConciliazioneC_eq (i n m : Euro) (g : Sanzioni.GradoGiudizio) :
    sommaDovutaConciliazioneC i n m g =
      GiustiziaTributaria.sommaDovutaConciliazione i n (Sanzioni.sanzioneConciliazione m g) := rfl
theorem importoIscrizioneRuoloC_eq (r i : Euro) :
    importoIscrizioneRuoloC r i =
      GiustiziaTributaria.importoIscrizioneRuolo r (Sanzioni.mancatoPagamentoDefinizione i) := rfl

/-- 10,000 euro of tax, 500 of interest, minimum sanction 9,000: 14,100 euro
in first degree (sanction 40 % of 9,000 = 3,600), 15,900 in cassation (60 %
= 5,400). (Docstring figures corrected in review; the theorem was right.) -/
theorem conciliazione_per_grado :
    sommaDovutaConciliazioneC 1000000 50000 900000 .primo = 1410000 ∧
    sommaDovutaConciliazioneC 1000000 50000 900000 .cassazione = 1590000 ∧
    gradoConciliazione .cassazione = some .cassazione := by decide

theorem rate_conciliazione :
    rateizzazioneSecondoArt353C 6000000 16 = some (List.replicate 16 375000) ∧
    rateizzazioneSecondoArt353C 4000000 16 = none ∧
    rateizzazioneSecondoArt353C 100000 3 = some [33333, 33333, 33334] := by decide

/-- **Agreement: TU sanzioni art. 18 c. 3 and TU adempimenti art. 353 c. 2
give the same instalments.** Art. 18 c. 3: «in un massimo di otto rate
trimestrali di pari importo o in un massimo di sedici rate trimestrali se le
somme dovute superano i 50.000 euro»; art. 353 c. 2: «se le somme dovute
superano i cinquantamila euro». -/
theorem rate_art18_eq_art353 (d : Euro) :
    Sanzioni.rateMassimeDefinizione d = Adempimenti.ParteB.maxRateAdesione d false := rfl

/-- **Agreement: TU sanzioni art. 69-triciesbis and TU versamenti art. 96 c. 2
compute the same increased sanction** («la sanzione di cui all'articolo 38 …
aumentata della meta' e applicata sul residuo importo dovuto a titolo di
imposta»), save for rounding of cents; equal on whole multiples of 2 euro. -/
theorem triciesbis_eq_art96c2 :
    Sanzioni.mancatoPagamentoDefinizione 1000000 = Versamenti.sanzioneDecadenzaAdesione 1000000 25 ∧
    Sanzioni.mancatoPagamentoDefinizione 123400 = Versamenti.sanzioneDecadenzaAdesione 123400 25 ∧
    Sanzioni.mancatoPagamentoDefinizione 3 ≠ Versamenti.sanzioneDecadenzaAdesione 3 25 := by decide

/-- **TU giustizia art. 102 cc. 1, 3–4 vs TU adempimenti artt. 353–354 and TU
versamenti art. 96: the first instalment.** Art. 102 c. 1: «il versamento …
della prima rata, deve essere effettuato entro venti giorni»; c. 3: forfeiture
only for «mancato pagamento delle somme dovute o di una delle rate, compresa
la prima, entro il termine di pagamento della rata successiva»; c. 4: the
instalments follow art. 353 TU adempimenti «in quanto compatibili». For
adhesion the late first instalment means no settlement at all (art. 354:
«si perfeziona con il versamento … della prima rata»), with only a 7-day
tolerance (art. 96 c. 3 b TU versamenti). A first conciliation instalment
paid on day 30 (ten days late, before the second falls due on day 110)
breaks art. 102 c. 1, does not trigger art. 102 c. 3, and would have voided
an adhesion. -/
theorem prima_rata_conciliazione_vs_adesione :
    GiustiziaTributaria.pagamentoConciliazioneTempestivo 0 30 = false ∧
    GiustiziaTributaria.decadenzaRateale [20, 110] [some 30, some 110] = false ∧
    Versamenti.lieveInadempimento ⟨100000, 100000, 20, some 30⟩ true = false ∧
    Adempimenti.ParteB.definizionePerfezionata ⟨2027, 1, 1⟩ (some ⟨2027, 1, 31⟩) = false := by decide

/-- **TU sanzioni art. 7 c. 4 vs art. 69-tricies (and TU giustizia art. 102
c. 1): conciliating can cost more than losing.** Art. 7 c. 4: with manifest
disproportion the sanction «puo' essere ridotta fino ad un quarto della
misura prevista»; art. 69-tricies: on conciliation «Le sanzioni
amministrative si applicano nella misura del quaranta per cento del minimo
previsto dalla legge» (50 %, 60 % later). A sanction imposed at a quarter of
the minimum (2,500 on a 10,000 minimum) becomes 4,000 if the case is
conciliated in first degree. -/
theorem conciliazione_oltre_sanzione_ridotta :
    let f := Sanzioni.Forbice.euri 10000 20000
    (Sanzioni.forbiceArt7c4 f true false).min = Sanzioni.euro 2500 ∧
    Sanzioni.sanzioneConciliazione f.min .primo = Sanzioni.euro 4000 ∧
    sommaDovutaConciliazioneC 0 0 f.min .primo > (Sanzioni.forbiceArt7c4 f true false).min := by decide

/-! ## Interest: TU versamenti artt. 98 and 118 -/

/-- @fonte tu_giustizia_trib 96 9
@collega tu_versamenti 118 2
«gli interessi al tasso previsto per la sospensione amministrativa»: art.
118 TU versamenti («Sospensione amministrativa della riscossione»), c. 2,
«al tasso del 4,5 per cento annuo» (45 per mille). -/
def interessiSospensioneC (importo : Euro) (giorni : Nat) : Euro :=
  GiustiziaTributaria.interessiSospensione importo giorni 45

/-- @fonte tu_giustizia_trib 106 6
@collega tu_giustizia_trib 96 9
@collega tu_versamenti 118 2 -/
def interessiSospensioneAppelloC (importo : Euro) (giorni : Nat) : Euro :=
  GiustiziaTributaria.interessiSospensioneAppello importo giorni 45

/-- @fonte tu_giustizia_trib 117 5
@collega tu_giustizia_trib 96 9
@collega tu_versamenti 118 2 -/
def interessiSospensioneCassazioneC (importo : Euro) (giorni : Nat) : Euro :=
  GiustiziaTributaria.interessiSospensioneCassazione importo giorni 45

theorem interessiSospensioneC_eq (i : Euro) (g : Nat) :
    interessiSospensioneC i g = Versamenti.interessiSospensione i g := rfl
theorem interessiSospensioneAppelloC_eq (i : Euro) (g : Nat) :
    interessiSospensioneAppelloC i g = interessiSospensioneC i g := rfl
theorem interessiSospensioneCassazioneC_eq (i : Euro) (g : Nat) :
    interessiSospensioneCassazioneC i g = interessiSospensioneC i g := rfl

theorem sospensione_un_anno : interessiSospensioneC 100000 365 = 4500 := by decide

/-- @fonte tu_sanzioni 6 7
@collega tu_versamenti 98 1
«Sono dovuti gli interessi indicati dall'articolo 98 del testo unico in
materia di versamenti»: the DM rate of art. 98 c. 1 (basis points a year,
outside the testi unici) applied as `interessiDilazione`. -/
def interessiAgevolazioneC (tributo : Euro) (tassoBp : Int) (giorni : Nat) : Euro :=
  Sanzioni.interessiAgevolazione tributo (tassoBp, 10000) giorni

theorem interessiAgevolazioneC_eq (t b : Int) (g : Nat) :
    interessiAgevolazioneC t b g = Versamenti.interessiDilazione t b g := by
  simp [interessiAgevolazioneC, Sanzioni.interessiAgevolazione, Sanzioni.interessiGiornalieri,
    Versamenti.interessiDilazione, Int.mul_comm 10000 365]

/-! ## TU sanzioni art. 22 c. 1 ← TU adempimenti art. 293 -/

/-- Calendar date of the TU adempimenti as a date of the TU sanzioni. -/
def dataDaAdempimenti (d : Adempimenti.ParteB.Data) : Sanzioni.Data := ⟨d.anno.toNat, d.mese, d.giorno⟩

/-- @fonte tu_sanzioni 22 1
@collega tu_adempimenti 293 1
@collega tu_adempimenti 293 2
«o nel diverso termine previsto per l'accertamento dei singoli tributi»: for
income taxes, the term of art. 293 TU adempimenti. -/
def termineDecadenzaC (annoViolazione : Nat) (f : Adempimenti.ParteB.FattiTermine) : Sanzioni.Data :=
  Sanzioni.termineDecadenza annoViolazione (some (dataDaAdempimenti (Adempimenti.ParteB.termineAccertamento f)))

theorem termineDecadenzaC_eq (a : Nat) (f : Adempimenti.ParteB.FattiTermine) :
    termineDecadenzaC a f = Sanzioni.termineDecadenza a
      (some (dataDaAdempimenti (Adempimenti.ParteB.termineAccertamento f))) := rfl

/-- **Art. 22 c. 1 TU sanzioni vs art. 293 TU adempimenti: same term for an
unfaithful return, longer for an omitted one, shorter with traced
payments.** The general rule «entro il 31 dicembre del quinto anno
successivo a quello in cui e' avvenuta la violazione» coincides with art. 293
c. 1 for a return filed in 2026; art. 293 c. 2 (omitted return, «settimo
anno») gives two years more; art. 293 c. 7 («ridotti di due anni») two
years less, and the «diverso termine» prevails both ways. -/
theorem termine_sanzioni_vs_accertamento :
    Sanzioni.termineDecadenza 2026 none = ⟨2031, 12, 31⟩ ∧
    termineDecadenzaC 2026 { caso := .ordinario, annoDichiarazione := 2026 } = ⟨2031, 12, 31⟩ ∧
    termineDecadenzaC 2026 { caso := .omessaONulla, annoDichiarazione := 2026 } = ⟨2033, 12, 31⟩ ∧
    termineDecadenzaC 2026 { caso := .ordinario, annoDichiarazione := 2026, tracciabilitaOltre500 := true }
      = ⟨2029, 12, 31⟩ := by decide

/-! ## TU sanzioni artt. 27 c. 2, 28 c. 2 ← TU adempimenti art. 293 -/

/-- @fonte tu_sanzioni 27 2
@fonte tu_sanzioni 28 2
@collega tu_adempimenti 293 1
@collega tu_adempimenti 293 2
A late return «presentata con ritardo superiore a novanta giorni ma non oltre
i termini stabiliti dall'articolo 293» TU adempimenti: the term computed by
`termineAccertamento` for the omitted return, compared with the filing date. -/
def tardivitaC (giorniRitardo : Option Nat) (presentazione : Adempimenti.ParteB.Data)
    (f : Adempimenti.ParteB.FattiTermine) (conoscenzaAccessi : Bool) : Sanzioni.Tardivita :=
  ⟨giorniRitardo, Adempimenti.ParteB.Data.le presentazione (Adempimenti.ParteB.termineAccertamento f),
    conoscenzaAccessi⟩

/-- @fonte tu_sanzioni 27 2
@collega tu_adempimenti 293 2 -/
def dichiarazioneTardivaRedditiC (imposteDovute : Euro) (obbligatoScritture : Bool) (giorniRitardo : Option Nat)
    (presentazione : Adempimenti.ParteB.Data) (f : Adempimenti.ParteB.FattiTermine) (conoscenzaAccessi : Bool) :
    Sanzioni.Forbice :=
  Sanzioni.dichiarazioneTardivaRedditi imposteDovute obbligatoScritture
    (tardivitaC giorniRitardo presentazione f conoscenzaAccessi)

theorem dichiarazioneTardivaRedditiC_eq (i : Euro) (b : Bool) (g : Option Nat) (d : Adempimenti.ParteB.Data)
    (f : Adempimenti.ParteB.FattiTermine) (c : Bool) :
    dichiarazioneTardivaRedditiC i b g d f c =
      Sanzioni.dichiarazioneTardivaRedditi i b (tardivitaC g d f c) := rfl

/-- Return for 2026 due in 2027, filed in June 2028: within the seven-year
term of art. 293 c. 2, so art. 27 c. 2 applies (3 × 25 % of 10,000 euro);
filed in 2035 it is out of term and stays omitted (120 %). -/
theorem tardiva_entro_293 :
    dichiarazioneTardivaRedditiC (Sanzioni.euro 10000) false (some 400) ⟨2028, 6, 1⟩
      { caso := .omessaONulla, annoDichiarazione := 2027 } false = Sanzioni.Forbice.fissa (Sanzioni.euro 7500) ∧
    dichiarazioneTardivaRedditiC (Sanzioni.euro 10000) false (some 3000) ⟨2035, 6, 1⟩
      { caso := .omessaONulla, annoDichiarazione := 2027 } false = Sanzioni.Forbice.fissa (Sanzioni.euro 12000) := by
  decide

/-! ## TU sanzioni artt. 82–83 ← TU versamenti art. 96 c. 1 -/

/-- @fonte tu_sanzioni 82 1
@fonte tu_sanzioni 83 1
@collega tu_versamenti 96 1
@collega tu_versamenti 96 3
«decadenza dal beneficio della rateazione» (art. 96 TU versamenti): the
residual debt counts only once the instalment plan is lost under art. 96
c. 1, minor failures (c. 3) excluded. -/
def fattiOmessoVersamentoC (nonVersato residuo : Euro) (r : Versamenti.Rata) (prima : Bool)
    (scadenzaSuccessiva : Giorno) : Sanzioni.FattiOmessoVersamento :=
  ⟨nonVersato, true,
    if Versamenti.decadenzaRateazione292 r prima scadenzaSuccessiva then some residuo else none⟩

theorem fattiOmessoVersamentoC_eq (n res : Euro) (r : Versamenti.Rata) (p : Bool) (s : Giorno) :
    fattiOmessoVersamentoC n res r p s =
      ⟨n, true, if Versamenti.decadenzaRateazione292 r p s then some res else none⟩ := rfl

/-- 300,000 euro of VAT under instalments, residual 100,000: an instalment
missed by the next deadline loses the plan and the residual (above 75,000)
is a crime under art. 83; an instalment short by 2 % (art. 96 c. 3 a) keeps
the plan and there is no crime. -/
theorem iva_rateizzata_reato :
    Sanzioni.omessoVersamentoIva
      (fattiOmessoVersamentoC (Sanzioni.euro 300000) (Sanzioni.euro 100000) ⟨1000000, 0, 0, none⟩ false 90)
      = some ⟨6, 24⟩ ∧
    Sanzioni.omessoVersamentoIva
      (fattiOmessoVersamentoC (Sanzioni.euro 300000) (Sanzioni.euro 100000) ⟨1000000, 980000, 0, some 0⟩ false 90)
      = none := by decide

/-! ## Objective uncertainty: three provisions, one rule -/

/-- **Agreement: TU giustizia art. 53, TU sanzioni artt. 5 c. 2 and 92.** Art.
53 TU giustizia: the court declares non-criminal sanctions «non applicabili»
when the violation is justified by «obiettive condizioni di incertezza sulla
portata e sull'ambito di applicazione» of the rule; art. 5 c. 2 TU sanzioni:
«Non e' punibile l'autore della violazione quando essa e' determinata da
obiettive condizioni di incertezza»; art. 92: the same for the crimes of
artt. 74–85. The three encodings agree on every input. -/
theorem incertezza_tre_norme (x : Bool) :
    GiustiziaTributaria.sanzioneApplicabile false x = !Sanzioni.nonPunibileIncertezza x false ∧
    Sanzioni.punibilePenalmente 76 x = !Sanzioni.nonPunibileIncertezza x false := by
  cases x <;> decide

/-! ## TU sanzioni art. 10 c. 1 ← TU imposte sui redditi artt. 5 and 82 -/

/-- @fonte tu_sanzioni 10 1
@collega tu_imposte_redditi 82 1
@collega tu_imposte_redditi 5 1
«societa' o enti, con o senza personalita' giuridica di cui agli articoli 5 e
82 del testo unico delle disposizioni legislative in materia di imposte sui
redditi»: an IRES subject under art. 82 c. 1 (`A82.classifica`) or a
partnership of art. 5. -/
def caricoSanzioneEnteC (e : ImposteRedditi.ParteB.A82.Ente) (fittizioOInterposto : Bool) :
    Option Sanzioni.CaricoSanzione :=
  Sanzioni.caricoSanzioneEnte
    ((ImposteRedditi.ParteB.A82.classifica e).isSome || e.forma == .societaPersone) fittizioOInterposto

theorem caricoSanzioneEnteC_eq (e : ImposteRedditi.ParteB.A82.Ente) (b : Bool) :
    caricoSanzioneEnteC e b = Sanzioni.caricoSanzioneEnte
      ((ImposteRedditi.ParteB.A82.classifica e).isSome || e.forma == .societaPersone) b := rfl

theorem carico_srl_e_snc :
    caricoSanzioneEnteC ⟨.srl, true, true⟩ false = some .societaOEnte ∧
    caricoSanzioneEnteC ⟨.societaPersone, true, true⟩ true = some .personaFisicaCheHaAgito ∧
    caricoSanzioneEnteC ⟨.altro, true, false⟩ false = none := by decide

/-! ## TU sanzioni art. 69-triciessemel ← TU adempimenti art. 294 cc. 1–2 -/

/-- @fonte tu_sanzioni 69-triciessemel 1
@collega tu_adempimenti 294 1
@collega tu_adempimenti 294 2
«nei casi di cui all'articolo 294, comma 2»: the presumption that assets in
black-list States in breach of art. 58 were built with untaxed income. -/
def raddoppioParadisiC (f : Sanzioni.Forbice) (statoBlackList violazioneArt58 provaContraria : Bool) :
    Sanzioni.Forbice :=
  Sanzioni.raddoppioParadisi f (Adempimenti.ParteB.presuntoRedditoSottratto statoBlackList violazioneArt58 provaContraria)

theorem raddoppioParadisiC_eq (f : Sanzioni.Forbice) (a b c : Bool) :
    raddoppioParadisiC f a b c =
      Sanzioni.raddoppioParadisi f (Adempimenti.ParteB.presuntoRedditoSottratto a b c) := rfl

theorem raddoppio_paradisi :
    raddoppioParadisiC (Sanzioni.omessaDichiarazioneRedditi 0 false) true true false = Sanzioni.Forbice.euri 500 2000 ∧
    raddoppioParadisiC (Sanzioni.omessaDichiarazioneRedditi 0 false) true true true = Sanzioni.Forbice.euri 250 1000 := by
  decide

/-! ## TU sanzioni art. 98 c. 2 ↔ TU giustizia artt. 119 and 124 -/

/-- @fonte tu_sanzioni 98 2
@collega tu_sanzioni 96 2
@collega tu_giustizia_trib 124 1
«Resta fermo quanto previsto dagli articoli 119 e 124 del testo unico della
giustizia tributaria»: once enforceable, the sanction is reduced by those
already imposed definitively for the same fact (art. 124, as encoded:
deduction); not enforceable, nothing is collected. -/
def sanzioneEseguibileArt98 (sanzione giaIrrogataDefinitiva : Euro) (stessoFatto : Bool)
    (soggettoArt12c1 personaFisicaConcorrente enteArt98c3 : Bool) (e : Sanzioni.EsitoProcedimento) : Euro :=
  if Sanzioni.Collegamenti.eseguibileC soggettoArt12c1 personaFisicaConcorrente enteArt98c3 e then
    GiustiziaTributaria.sanzioneRidotta sanzione giaIrrogataDefinitiva stessoFatto
  else 0

theorem eseguibile_dopo_archiviazione :
    sanzioneEseguibileArt98 1000000 400000 true false true false .archiviazione = 600000 ∧
    sanzioneEseguibileArt98 1000000 400000 true false true false .pendente = 0 := by decide

/-- **TU sanzioni art. 98 c. 2 and TU giustizia art. 119 c. 1 pull in
opposite directions on the same acquittal.** Art. 98 c. 2: the sanctions
become enforceable when the criminal case ends with «sentenza irrevocabile di
assoluzione o di proscioglimento con formula che esclude la rilevanza penale
del fatto». Art. 119 c. 1: «La sentenza irrevocabile di assoluzione perche'
il fatto non sussiste … pronunciata in seguito a dibattimento … ha, in
questo [the tax process], efficacia di giudicato … quanto ai fatti
medesimi». An acquittal after trial «perche' il fatto non sussiste» both
unlocks the collection of the administrative sanction and binds the tax
judge to hold the fact non-existent: the sanction becomes enforceable at the
moment its factual basis is judicially denied. -/
theorem assoluzione_sblocca_e_travolge :
    Sanzioni.Collegamenti.eseguibileC true true false .assoluzioneProscioglimentoNonRilevante = true ∧
    GiustiziaTributaria.efficaciaGiudicatoPenale .fattoNonSussiste true true true .stessoSoggetto = true ∧
    Sanzioni.Collegamenti.eseguibileC true true false .pendente = false := by decide

end LeanLeggi.Codice.Collegamenti.SanzioniGiustizia
