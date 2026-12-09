import LeanLeggi.Codice.ImposteRedditi.CollegamentiC
import LeanLeggi.Codice.ImposteRedditi.Art290_300
import LeanLeggi.Codice.ImposteRedditi.Art173
import LeanLeggi.Codice.Versamenti.Art048_055
import LeanLeggi.Codice.Versamenti.Art056_071
import LeanLeggi.Codice.Iva.Art046_052
import LeanLeggi.Codice.Iva.Art126_135
import LeanLeggi.Codice.Adempimenti.Art109_119
import LeanLeggi.Codice.Adempimenti.Art160_172
import LeanLeggi.Codice.Adempimenti.Art253_258
/-!
# TU imposte sui redditi → other testi unici

Wired variants of the TU imposte sui redditi encodings that took as a
parameter the result of a provision of TU versamenti, TU IVA or TU
adempimenti. Conventions as in `ImposteRedditi/CollegamentiA.lean`; the
`@collega` line names the other act.
-/
namespace LeanLeggi.Codice.Collegamenti.Redditi
set_option linter.constructorNameAsVariable false
open LeanLeggi.Codice

/-! ## Art. 20 c. 1 ← TU versamenti artt. 55 c. 6, 63 c. 2 -/

/-- Foreign capital income for art. 20 c. 1. -/
inductive CapitaleEstero
  /-- bonds of a non-resident issuer (TU versamenti art. 63 c. 2), government-
  type if issued from 10 September 1992 -/
  | obbligazione (titoloPubblicoDal1992 : Bool)
  /-- profits from a non-resident issuer (TU versamenti art. 55 c. 6) -/
  | utili (paradisoFiscale dimostrazione162 quotato : Bool)
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 20 1
«con la stessa aliquota della ritenuta a titolo d'imposta»: the tax that TU
versamenti art. 63 c. 2 (bonds) or art. 55 c. 6 (profits) would levy in Italy;
the opt-out of the second period is barred for the art. 55 c. 6 profits
(third period). `none` = ordinary taxation with the foreign tax credit, or no
final Italian levy to mirror.
@collega tu_versamenti 63 2
@collega tu_versamenti 55 6 -/
def sostitutivaEsteraC (reddito : Euro) (k : CapitaleEstero) (opzioneOrdinaria : Bool) : Option Euro :=
  match k with
  | .obbligazione pubblico =>
      if opzioneOrdinaria then none else some (Versamenti.sostitutivaObbligazioniEstere reddito pubblico)
  | .utili par dim quot =>
      match Versamenti.ritenutaDividendiEsteri reddito par dim quot with
      | (r, .imposta) => some r
      | _ => none

/-- For ordinary bonds the wired tax is the original at the 26 % rate; the
12.50 % rate of art. 63 c. 2 for government-type bonds cannot be passed to the
original, whose rate is a whole percentage. -/
theorem sostitutivaEsteraC_obbligazioni (x : Euro) (o : Bool) :
    sostitutivaEsteraC x (.obbligazione false) o = ImposteRedditi.ParteA.sostitutivaEstera x 26 o false := by
  cases o <;> simp [sostitutivaEsteraC, ImposteRedditi.ParteA.sostitutivaEstera, Versamenti.sostitutivaObbligazioniEstere]

theorem sostitutivaEsteraC_titoliStato :
    sostitutivaEsteraC 100000 (.obbligazione true) false = some 12500 := by decide

/-- Art. 20 c. 1 mirrors only «la ritenuta a titolo di imposta o l'imposta
sostitutiva di cui all'articolo 63, comma 2». For profits, TU versamenti art.
55 c. 6 levies a final withholding only on unlisted, non-privileged issuers:
for listed issuers its third period («La disposizione del primo periodo non
si applica») sends them to the art. 57 substitute tax, which art. 20 c. 1
does not cite, and privileged issuers bear a withholding on account. In both
cases there is no rate for the art. 20 c. 1 substitute tax, and its third
period (no opt-out for «distribuzioni di utili di cui all'articolo 55, comma
6») bites only on the unlisted, non-privileged case. -/
theorem art20_art55c6_senza_aliquota :
    sostitutivaEsteraC 100000 (.utili false false false) false = some 26000 ∧
    sostitutivaEsteraC 100000 (.utili false false true) false = none ∧
    sostitutivaEsteraC 100000 (.utili true false false) false = none := by decide

/-! ## Art. 44 c. 2 d) ← TU IVA art. 133 c. 5 -/

/-- @fonte tu_imposte_redditi 44 2 d
«il limite massimo previsto per l'esonero dall'articolo 133» TU IVA: the
largest turnover for which art. 133 c. 5 grants the exemption (7,000 euro).
@collega tu_iva 133 5 -/
def limiteEsoneroArt133IVA : Euro := 700000

/-- The constant is the art. 133 c. 5 threshold: exempt at 7,000 euro of
turnover all from Table A sales, not one cent above. -/
theorem limiteEsoneroArt133IVA_soglia :
    Iva.ParteB.esoneroAgricolo ⟨limiteEsoneroArt133IVA, limiteEsoneroArt133IVA, false⟩ = true ∧
    Iva.ParteB.esoneroAgricolo ⟨limiteEsoneroArt133IVA + 1, limiteEsoneroArt133IVA + 1, false⟩ = false := by
  decide

/-! ## Art. 119 c. 8, art. 150 c. 3 ← TU adempimenti art. 116 -/

/-- @fonte tu_imposte_redditi 119 8
A decrease of income from transfer pricing «sulla base di quanto previsto
dall'articolo 116» TU adempimenti: after a MAP agreement or arbitration (a),
a shared cooperative audit (b), or on application after a definitive foreign
adjustment under a treaty with information exchange (c).
@collega tu_adempimenti 116 1 -/
def transferPricingC (redditoDichiarato redditoArmLength : Euro)
    (accordoAmichevole controlloCondiviso istanza rettificaEsteraDefinitiva trattatoConScambio : Bool) : Euro :=
  ImposteRedditi.ParteB.A119.transferPricing redditoDichiarato redditoArmLength
    (Adempimenti.rettificaInDiminuzione (Adempimenti.rettifica116a accordoAmichevole)
      (Adempimenti.rettifica116b controlloCondiviso)
      (Adempimenti.rettifica116c istanza rettificaEsteraDefinitiva trattatoConScambio))

/-- A downward adjustment asked without a definitive foreign adjustment is not
granted: the declared income stays. -/
theorem transferPricingC_esempio :
    transferPricingC 1000 800 false false true false true = 1000 ∧
    transferPricingC 1000 800 false false true true true = 800 := by decide

/-- @fonte tu_imposte_redditi 150 3
@collega tu_adempimenti 116 1 -/
def redditoConDealingC (redditoDichiarato redditoArmLength : Euro)
    (accordoAmichevole controlloCondiviso istanza rettificaEsteraDefinitiva trattatoConScambio : Bool) : Euro :=
  ImposteRedditi.ParteB.A150.redditoConDealing redditoDichiarato redditoArmLength
    (Adempimenti.rettificaInDiminuzione (Adempimenti.rettifica116a accordoAmichevole)
      (Adempimenti.rettifica116b controlloCondiviso)
      (Adempimenti.rettifica116c istanza rettificaEsteraDefinitiva trattatoConScambio))

/-- Art. 150 c. 3 and art. 119 c. 8 give the same result on the same facts. -/
theorem art150_art119_coerenti (d a : Euro) (p q r s t : Bool) :
    redditoConDealingC d a p q r s t = transferPricingC d a p q r s t := by
  simp only [redditoConDealingC, transferPricingC, ImposteRedditi.ParteB.A150.redditoConDealing,
    ImposteRedditi.ParteB.A119.transferPricing]
  by_cases h : a > d <;> simp [h]

/-! ## Art. 124 c. 10 ← TU adempimenti art. 256 c. 2 -/

/-- @fonte tu_imposte_redditi 124 10
«si applicano le disposizioni di cui all'articolo 256, comma 2»: one act for
the partners' taxes, with the c. 1 rules on business income (the branch of
snc, sas «ed equiparate»: the art. 124 subjects are art. 82 c. 1 a)
companies, which carry on a business).
@collega tu_adempimenti 256 2 -/
def regolaRettificaArt124 : Adempimenti.ParteB.RegolaRettifica :=
  Adempimenti.ParteB.regolaSocietaPersone .sncSasEquiparate

theorem regolaRettificaArt124_eq : regolaRettificaArt124 = .art254Impresa := rfl

/-! ## Art. 173 c. 14 ← TU adempimenti art. 161 cc. 5, 11 -/

/-- @fonte tu_imposte_redditi 173 14
The consequence: «si applicano le disposizioni del comma 5» of art. 161 TU
adempimenti: books not shown (no place indicated, no third-party
attestation, third party opposing) cannot be used in the taxpayer's favour.
Returns whether the books are usable in the company's favour.
@collega tu_adempimenti 161 5
@collega tu_adempimenti 161 11 -/
def scrittureUtilizzabiliScissione (indicaLuoghi attestazioneTerzi pressoTerzi terzoCollabora : Bool) : Bool :=
  Adempimenti.utilizzabileAFavoreContribuente
    (!ImposteRedditi.ParteB.A173.adempiuto indicaLuoghi attestazioneTerzi pressoTerzi
      || (pressoTerzi && Adempimenti.scritturePressoTerziInutilizzabili attestazioneTerzi terzoCollabora))

theorem scrittureUtilizzabiliScissione_esempio :
    scrittureUtilizzabiliScissione true true true true = true ∧
    scrittureUtilizzabiliScissione true true true false = false ∧
    scrittureUtilizzabiliScissione false false false true = false := by decide

/-! ## Art. 286 c. 9 ← TU versamenti art. 55 c. 4 -/

/-- @fonte tu_imposte_redditi 286 9
«soggetti indicati all'articolo 55, comma 4, secondo periodo»: the EU/EEA
white-list pension funds and PEPP sub-accounts (20 % withholding there).
@collega tu_versamenti 55 4 -/
def soggettoArt55c4 (n : Versamenti.NonResidente55) : Bool := n == .fondoPensioneUEseeOPEPP

/-- @fonte tu_imposte_redditi 286 9
@collega tu_versamenti 55 4 -/
def esenzioneRitenutaNonResidentiC (n : Versamenti.NonResidente55) (investimenti attivoEsPrec : Euro)
    (detenzioneC6 : Bool) (d : ImposteRedditi.ParteD.DocumentiNonResidente) : Bool :=
  ImposteRedditi.ParteD.esenzioneRitenutaNonResidenti (soggettoArt55c4 n) investimenti attivoEsPrec detenzioneC6 d

/-- Where art. 286 c. 9 applies, it removes the 20 % that art. 55 c. 4 would
withhold on those funds. -/
theorem art286_toglie_il_20 :
    (Versamenti.ritenutaDividendiNonResidenti .fondoPensioneUEseeOPEPP 10000 0).1 = 2000 ∧
    soggettoArt55c4 .fondoPensioneUEseeOPEPP = true ∧ soggettoArt55c4 .altro = false := by decide

/-! ## Art. 290 c. 1 ← TU IVA art. 48 c. 1 a) -/

/-- @fonte tu_imposte_redditi 290 1
«navi … di cui all'articolo 48, comma 1, lettera a)» TU IVA: ships used on the
high seas (more than 70 % of voyages, c. 3) for trade or fishing, or for
coastal fishing, rescue or demolition; not pleasure craft.
@collega tu_iva 48 1 a
@collega tu_iva 48 3 -/
def naveAmmissibileC (n : ImposteRedditi.ParteD.Nave) (iva : Iva.Nave) (tonnNoleggiato tonnTotale : Nat) : Bool :=
  ImposteRedditi.ParteD.naveAmmissibile { n with naveArt48TuIva := Iva.assimilataEsportazione (.a_navi iva) }
    tonnNoleggiato tonnTotale

/-- A cargo ship in the international register with 60 % of its voyages on
the high seas is not an art. 48 c. 1 a) ship, so it cannot enter the tonnage
tax; at 80 % it can. -/
theorem naveAmmissibileC_esempio :
    naveAmmissibileC ⟨false, true, true, 5000, false, false, true⟩ ⟨60, 100, true, false, false⟩ 0 1 = false ∧
    naveAmmissibileC ⟨false, true, true, 5000, false, false, true⟩ ⟨80, 100, true, false, false⟩ 0 1 = true := by
  decide

/-! ## Art. 303 c. 1 c), e) ← TU versamenti art. 55 cc. 1, 4, 5 -/

/-- @fonte tu_imposte_redditi 303 1
The rates «di cui all'articolo 55» TU versamenti, in basis points, read off
its c. 1 (residents: 26 %), c. 4 (non-residents: 26 %, 20 % for EU/EEA
pension funds and PEPP, nil for EU/EEA supervised UCITS and AIFs) and c. 5
(EU/EEA white-list companies: 1.20 %).
@collega tu_versamenti 55 1
@collega tu_versamenti 55 5 -/
def aliquota55 : Int := Versamenti.ritenutaDividendi 10000 false
def aliquota55c5 : Int := (Versamenti.ritenutaDividendiNonResidenti .societaUEseeWhiteList 10000 0).1

/-- @fonte tu_imposte_redditi 303 1 e
«una ritenuta nella misura prevista dal medesimo articolo 55»: for
non-residents that is the measure of art. 55 c. 4, which depends on the
recipient.
@collega tu_versamenti 55 4 -/
def aliquota55NR (n : Versamenti.NonResidente55) : Int :=
  (Versamenti.ritenutaDividendiNonResidenti n 10000 0).1

theorem aliquote55_eq : aliquota55 = 2600 ∧ aliquota55c5 = 120 := by decide

theorem aliquota55NR_eq :
    aliquota55NR .altro = 2600 ∧ aliquota55NR .fondoPensioneUEseeOPEPP = 2000 ∧
    aliquota55NR .oicrUEseeVigilato = 0 := by decide

/-- @fonte tu_imposte_redditi 303 1
Letter c) takes the art. 55 c. 1 rate; letter e) the art. 55 c. 4 rate of the
non-resident partner `nr` (default: the ordinary 26 %), or the c. 5 rate for
the companies of that comma.
@collega tu_versamenti 55 1
@collega tu_versamenti 55 4
@collega tu_versamenti 55 5 -/
def trattamentoDividendoSSC (s : ImposteRedditi.ParteD.SocioSS) (quota : Euro)
    (nr : Versamenti.NonResidente55 := .altro) : ImposteRedditi.ParteD.TrattamentoDividendo :=
  ImposteRedditi.ParteD.trattamentoDividendoSS s quota
    (match s with
     | .nonResidente _ => aliquota55NR nr
     | _ => aliquota55)
    aliquota55c5

theorem trattamentoDividendoSSC_eq (s : ImposteRedditi.ParteD.SocioSS) (q : Euro) :
    trattamentoDividendoSSC s q = ImposteRedditi.ParteD.trattamentoDividendoSS s q 2600 120 := by
  cases s <;> rfl

/-- A non-resident EU pension fund partner bears the 20 % of art. 55 c. 4, not
the 26 % of c. 1. -/
theorem trattamentoDividendoSSC_fondoPensione (q : Euro) :
    trattamentoDividendoSSC (.nonResidente false) q .fondoPensioneUEseeOPEPP = .ritenuta 2000 := rfl

/-! ## Art. 304 c. 4 ← TU versamenti art. 67 c. 1 -/

/-- @fonte tu_imposte_redditi 304 4
«soggetti residenti all'estero, di cui all'articolo 67, comma 1» TU
versamenti: white-list residents, international bodies, white-list
institutional investors, central banks.
@collega tu_versamenti 67 1 -/
def soggettoArt67c1 (n : Versamenti.NonResidente67) : Bool := n != .altro

/-- @fonte tu_imposte_redditi 304 4
@fonte tu_imposte_redditi 304 5
@collega tu_versamenti 67 1 -/
def esenteNonResidenteC (n : Versamenti.NonResidente67) (letteraEaH partecipazioneNonQuotata : Bool)
    (quotaImmobiliareMaxPct : Nat) : Bool :=
  ImposteRedditi.ParteD.esenteNonResidente (soggettoArt67c1 n) letteraEaH partecipazioneNonQuotata quotaImmobiliareMaxPct

/-- The subjects of art. 304 c. 4 are exactly those art. 67 c. 1 exempts on
art. 63 c. 1 bonds. -/
theorem soggettoArt67c1_esente (n : Versamenti.NonResidente67) :
    soggettoArt67c1 n = Versamenti.esente67 n := by
  cases n <;> rfl

end LeanLeggi.Codice.Collegamenti.Redditi
