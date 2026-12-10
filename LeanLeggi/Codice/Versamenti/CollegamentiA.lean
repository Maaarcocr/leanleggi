import LeanLeggi.Codice.Versamenti.Art105_120
/-!
# TU versamenti, artt. 1–120: links inside the act

Declarations that took the result of another article of TU versamenti as an
input, computed here from that article's encoding. Each wired variant keeps
the `@fonte` of the original and adds `@collega`; a theorem shows it is the
original applied to the target's result. Findings on how the linked
provisions interact are proved at the end of each section.
-/
namespace LeanLeggi.Codice.Versamenti.CollegamentiA
open LeanLeggi.Codice LeanLeggi.Codice.Versamenti

/-! ## Art. 7 — contracts -/

/-- @fonte tu_versamenti 7 1
@collega tu_versamenti 33 1
«il committente sostituto d'imposta di cui all'articolo 33, comma 1, residente
ai fini delle imposte sui redditi nello Stato»: the withholding agents listed
in art. 33 c. 1 (`sostitutoArt33`). -/
def regimeAppaltiC (s : Sostituto) (residente : Bool) (importoAnnuo : Euro)
    (prevalenteManodopera requisitiComma5 : Bool) : Bool :=
  regimeAppalti ⟨sostitutoArt33 s && residente, importoAnnuo, prevalenteManodopera, requisitiComma5⟩

theorem regimeAppaltiC_eq (s : Sostituto) (r : Bool) (i : Euro) (p q : Bool) :
    regimeAppaltiC s r i p q = regimeAppalti ⟨sostitutoArt33 s && r, i, p, q⟩ := rfl

/-- A State administration is not an art. 33 c. 1 agent: the art. 7 regime
never applies to its contracts. -/
theorem regimeAppaltiC_stato (r : Bool) (i : Euro) (p q : Bool) :
    regimeAppaltiC .amministrazioneStato r i p q = false := by
  simp [regimeAppaltiC, regimeAppalti, sostitutoArt33]

/-- **Art. 7 c. 9 second period has no effect.** Art. 7 c. 9: «Qualora il
volume di affari registrato dai predetti soggetti nell'anno precedente sia
costituito per almeno l'80 per cento da prestazioni rese in esecuzione di
contratti di subappalto, si applica il limite di cui all'articolo 3, comma
10, fissato in 2 milioni di euro.» Art. 3 c. 10: «il limite massimo dei
crediti di imposta e dei contributi compensabili … e' fissato in 2 milioni di
euro per ciascun anno solare» for everybody. Whatever the turnover, the
subcontractor's limit is the ordinary one (the period comes from a time when
the general limit was lower). -/
theorem art7c9_limite_uguale_ordinario (rc : Bool) (va ds : Euro) :
    (limiteSubappaltatore rc va ds).getD limiteAnnuoCompensazione = limiteAnnuoCompensazione := by
  unfold limiteSubappaltatore; split <;> rfl

/-! ## Artt. 8, 11, 32 — deadlines and the August deferral -/

/-- @fonte tu_versamenti 32 1 a
@collega tu_versamenti 11 1
The monthly withholding deadline of art. 32, moved to 20 August when it falls
between 1 and 20 August (art. 11: payments «previsti dagli articoli 3» —
withholdings are paid by the art. 3 F24). -/
def scadenzaRitenutaEffettiva (t : TipoRitenuta32) (anno mese : Nat) (accumulato : Euro) : Option Data :=
  (scadenzaRitenutaMensile t anno mese accumulato).map scadenzaDifferitaAgosto

theorem scadenzaRitenutaEffettiva_eq (t : TipoRitenuta32) (a m : Nat) (x : Euro) :
    scadenzaRitenutaEffettiva t a m x = (scadenzaRitenutaMensile t a m x).map scadenzaDifferitaAgosto := rfl

/-- July withholdings: due 16 August, payable by 20 August. -/
theorem ritenuteLuglio : scadenzaRitenutaEffettiva .ordinaria 2027 7 (euro 500) = some ⟨2027, 8, 20⟩ := by decide

/-- @fonte tu_versamenti 8 1
@collega tu_versamenti 11 1
The day-16 deadline of art. 8 c. 1 after the August deferral. -/
def scadenzaUnitariaEffettiva (anno mese : Nat) : Data := scadenzaDifferitaAgosto (scadenzaUnitaria anno mese)

theorem scadenzaUnitariaEffettiva_agosto : scadenzaUnitariaEffettiva 2027 8 = ⟨2027, 8, 20⟩ := by decide

/-! ## Art. 10 — instalments -/

/-- @fonte tu_versamenti 10 1
@collega tu_versamenti 10 1
The exclusion of the last period computed from the list of the same comma:
`ritenuta` = the article and comma of the withholding the sum comes from, or
`none` for a tax balance or acconto. -/
def pianoRatealeC (importo : Euro) (n meseScadenza : Nat) (accontoIvaDicembre : Bool)
    (ritenuta : Option (Nat × Nat)) : Option (List (Nat × Euro)) :=
  pianoRateale importo n meseScadenza accontoIvaDicembre
    (match ritenuta with | some (a, c) => esclusoDaRateazione a c | none => false)

theorem pianoRatealeC_ritenuteDipendenti : pianoRatealeC 1000 3 6 false (some (33, 1)) = none := by decide
theorem pianoRatealeC_saldo : pianoRatealeC 1000 3 6 false none = some [(6, 334), (7, 333), (8, 333)] := by decide
/-- Art. 43 c. 3 withholdings are not in the excluded list («43, commi 1 e 2»). -/
theorem pianoRatealeC_43c3 : (pianoRatealeC 1000 3 6 false (some (43, 3))).isSome = true := by decide

/-! ## Artt. 43, 45 — the 4 % rate -/

/-- @fonte tu_versamenti 45 7
@collega tu_versamenti 43 2
«la ritenuta … nella misura prevista dall'articolo 43, comma 2»: the 4 %
of the horse-racing prizes is the art. 43 c. 2 withholding on a business
contribution not for capital goods. -/
theorem premiIppici_aliquota_art43 (p : Euro) (ic : Bool) :
    (ritenutaPremiIppici p ic).1 = ritenutaContributi { importo := p, aImpresa := true, perBeniStrumentali := false } := by
  simp [ritenutaPremiIppici, ritenutaContributi]

/-! ## Art. 49 — banks' acconto -/

/-- @fonte tu_versamenti 49 3
@collega tu_versamenti 83 1
Excess acconto refunded «con gli interessi di cui all'articolo 83»: returns
(refund, interest) given the payment and payment-order days. -/
def rimborsoAccontoBanche (versato ritenuteOperate : Euro) (versamento ordinativo : Giorno) : Euro × Euro :=
  let e := eccedenzaAccontoBanche versato ritenuteOperate
  (e, interessiRitardatoRimborso e versamento ordinativo)

theorem rimborsoAccontoBanche_esempio : rimborsoAccontoBanche 100000 80000 0 730 = (20000, 600) := by decide

/-! ## Artt. 50, 58 — non-residents of art. 67 -/

/-- @fonte tu_versamenti 50 1
@collega tu_versamenti 67 1
«soggetti residenti all'estero, di cui all'articolo 67, comma 1»: the white-list
residents of its first period and the bodies a)–c) of its second period. -/
def esenteNonResidenteC (r : Rapporto46) (n : NonResidente67) : Bool :=
  esenteNonResidente r (n != .altro)

theorem esenteNonResidenteC_eq (r : Rapporto46) (n : NonResidente67) :
    esenteNonResidenteC r n = esenteNonResidente r (n != .altro) := rfl

/-- @fonte tu_versamenti 58 5
@collega tu_versamenti 67 1 -/
def esenteNonResidenteOICRC (n : NonResidente67) (depositoIntermediarioItaliano : Bool) : Bool :=
  esenteNonResidenteOICR (n != .altro) depositoIntermediarioItaliano

theorem esenteNonResidenteOICRC_eq (n : NonResidente67) (d : Bool) :
    esenteNonResidenteOICRC n d = esenteNonResidenteOICR (n != .altro) d := rfl

/-- The art. 67 c. 1 subjects exempt on bond interest (`esente67`, read with
any bond) are exactly those exempt under art. 50 c. 1 on the listed
relationships. -/
theorem art50_coerente_67 (n : NonResidente67) :
    esenteNonResidenteC .c n = esente67 n := by cases n <;> rfl

/-! ## Artt. 55, 55-bis, 57 — dividends -/

/-- Who receives profits, for artt. 55 and 57. -/
inductive PercettoreUtili
  | residente (relativoImpresa : Bool)
  | nonResidente (n : NonResidente55) (impostaEsteraDefinitiva : Euro)
  deriving DecidableEq, Repr

/-- Art. 55 withholding (cc. 1, 4, 5) due on `utili` paid to `p`. -/
def ritenutaArt55 (p : PercettoreUtili) (utili : Euro) : Euro :=
  match p with
  | .residente i => ritenutaDividendi utili i
  | .nonResidente n e => (ritenutaDividendiNonResidenti n utili e).1

/-- @fonte tu_versamenti 57 1
@collega tu_versamenti 55 1
@collega tu_versamenti 55 4
@collega tu_versamenti 55 5
«con le stesse aliquote e alle medesime condizioni previste dal predetto
articolo»: the Monte Titoli substitute tax is the art. 55 withholding the
payee would bear. -/
def sostitutivaMonteTitoliC (p : PercettoreUtili) (utili : Euro) : Euro :=
  sostitutivaMonteTitoli (ritenutaArt55 p utili)

theorem sostitutivaMonteTitoliC_eq (p : PercettoreUtili) (u : Euro) :
    sostitutivaMonteTitoliC p u = sostitutivaMonteTitoli (ritenutaArt55 p u) := rfl

/-- @fonte tu_versamenti 55-bis 4
@collega tu_versamenti 55 1
@collega tu_versamenti 57 1
39 % of the art. 55 and 57 taxes «che sarebbero dovute … tenendo conto della
natura dei soggetti aventi diritto»: payees with their share of the resolved
profits and a flag (third component) saying whether the shares are in the
art. 57 central depository regime (otherwise art. 55 applies). -/
def importoAnticipoC (aventiDiritto : List (PercettoreUtili × Euro × Bool)) : Euro :=
  importoAnticipo (somma (aventiDiritto.map fun (p, u, mt) =>
    if mt then sostitutivaMonteTitoliC p u else ritenutaArt55 p u))

/-- 1,000,000 euro to resident individuals and 1,000,000 to an EU company: 39 %
of (260,000 + 12,000) = 106,080 euro. -/
theorem importoAnticipoC_esempio :
    importoAnticipoC [(.residente false, euro 1000000, true),
      (.nonResidente .societaUEseeWhiteList 0, euro 1000000, true)] = euro 106080 := by decide

/-- @fonte tu_versamenti 57 6
@collega tu_versamenti 56 1
«Al ricorrere delle condizioni di cui all'articolo 56, comma 1»: the
parent–subsidiary requirements computed by `requisitiMadreFiglia` (threshold
of art. 56 c. 3 at the distribution date). -/
def esenzioneMadreFigliaMonteTitoliC (m : MadreUE) (distribuzione : Data)
    (documentazione certificazioneEstera : Bool) : Bool :=
  esenzioneMadreFigliaMonteTitoli (requisitiMadreFiglia m distribuzione) documentazione certificazioneEstera

theorem esenzioneMadreFigliaMonteTitoliC_eq (m : MadreUE) (d : Data) (a b : Bool) :
    esenzioneMadreFigliaMonteTitoliC m d a b = esenzioneMadreFigliaMonteTitoli (requisitiMadreFiglia m d) a b := rfl

/-! ## Art. 80 — automated refunds -/

/-- @fonte tu_versamenti 80 3
@collega tu_versamenti 84 1
The interest of each list item computed under art. 84. -/
def voceElencoConInteressiC (imposta : Euro) (scadenzaDichiarazione emissioneOrdinativo : Data) : Euro × Euro :=
  voceElencoConInteressi imposta (interessiAutomatizzati imposta scadenzaDichiarazione emissioneOrdinativo)

theorem voceElencoConInteressiC_esempio :
    voceElencoConInteressiC 10000 ⟨2027, 10, 31⟩ ⟨2029, 3, 1⟩ = (10000, 100) := by decide

end LeanLeggi.Codice.Versamenti.CollegamentiA
