import LeanLeggi.Codice.Registro.Art191_205
import LeanLeggi.Codice.Registro.Allegato1
import LeanLeggi.Codice.Registro.Allegato1Tabella
import LeanLeggi.Codice.Registro.Allegato2
import LeanLeggi.Codice.Registro.Allegato3
import LeanLeggi.Codice.Registro.Allegato4
/-!
# TU imposta di registro: links between its own provisions

The article encodings of `Codice/Registro/` take the result of another article
of the same testo unico as a parameter (`verbaleArt3`, `operazioneArt4`,
`riduzioniArt110`, `trasferimentoArt89`, `casoArt67e`, …). Here each such
parameter is computed from the encoding of the provision it stands for, over
the facts that provision needs. The original declarations are unchanged; every
wired variant ends in `C` and comes with a theorem that it is the original
applied to the target's result (`rfl`) and, where cheap, a `decide` example.

Links to the tariffs (allegati 1–4) were already made in the allegati files
(`impostaRegistroVoce`, `impostaPrincipaleVoce`, `valoreRenditaRegistro`, …);
links to other testi unici are in `Codice/Collegamenti/RegistroMinoriA.lean`.
-/
namespace LeanLeggi.Codice.Registro.Collegamenti
open LeanLeggi.Codice LeanLeggi.Codice.Registro

/-! ## Art. 2 ← artt. 3 e 4 -/

/-- Facts for art. 2 c. 1 with the verbal contract and the foreign operation
described, so that the art. 3 c. 1 and art. 4 c. 1 classifications are
computed rather than given. -/
structure FattiAtto2C where
  forma : FormaAtto
  indicatoInTariffa : Bool
  formatoInItalia : Bool
  /-- the verbal contract, classified under art. 3 c. 1 -/
  contratto : ContrattoVerbale := .altro
  /-- the foreign entity and its operation, classified under art. 4 c. 1 -/
  operazione : Option (EnteEstero × OperazioneEstera) := none
  esteroSuImmobiliAziendeItalia : Bool := false

/-- Art. 4 c. 1 applied to an optional foreign operation. -/
def operazioneArt4 : Option (EnteEstero × OperazioneEstera) → Bool
  | some (e, o) => operazioneEsteraSoggetta e o
  | none => false

/-- The art. 2 facts with lettere b) and c) computed by artt. 3 and 4. -/
def FattiAtto2C.fatti (f : FattiAtto2C) : FattiAtto2 :=
  { forma := f.forma, indicatoInTariffa := f.indicatoInTariffa, formatoInItalia := f.formatoInItalia
    verbaleArt3 := verbaleSoggetto f.contratto
    operazioneArt4 := operazioneArt4 f.operazione
    esteroSuImmobiliAziendeItalia := f.esteroSuImmobiliAziendeItalia }

/-- @fonte tu_registro 2 1
Art. 2 c. 1 b) («i contratti verbali di cui all'articolo 3, comma 1») and c)
(«le operazioni di cui all'articolo 4») with those articles applied.
@collega tu_registro 3 1
@collega tu_registro 4 1 -/
def soggettoARegistrazioneC (f : FattiAtto2C) : Bool := soggettoARegistrazione f.fatti

theorem soggettoARegistrazioneC_eq (f : FattiAtto2C) :
    soggettoARegistrazioneC f =
      soggettoARegistrazione { forma := f.forma, indicatoInTariffa := f.indicatoInTariffa
                               formatoInItalia := f.formatoInItalia
                               verbaleArt3 := verbaleSoggetto f.contratto
                               operazioneArt4 := operazioneArt4 f.operazione
                               esteroSuImmobiliAziendeItalia := f.esteroSuImmobiliAziendeItalia } := rfl

/-- A verbal lease of an Italian flat must be registered; another verbal
contract need not. -/
example : soggettoARegistrazioneC
      { forma := .contrattoVerbale, indicatoInTariffa := false, formatoInItalia := true
        contratto := .locazioneImmobileItalia } = true
    ∧ soggettoARegistrazioneC
      { forma := .contrattoVerbale, indicatoInTariffa := false, formatoInItalia := true } = false := by
  decide

/-- A foreign company setting up its seat of administration in Italy (art. 4
a)) must register the operation. -/
example : soggettoARegistrazioneC
    { forma := .operazioneSocietaEstera, indicatoInTariffa := false, formatoInItalia := false
      operazione := some ({ societa := true, oggettoCommercialeOAgricolo := true, costituitoAllEstero := true
                            sedeAmministrazioneUE := false, sedeLegaleUE := false },
                          .a_istituzioneSedeAmministrazione) } = true := by decide

/-! ## Art. 3 c. 2 ← art. 26 -/

/-- @fonte tu_registro 3 2
«Per gli altri contratti verbali si applicano le disposizioni dell'articolo
26»: the enunciation is taxed under art. 26 c. 1 (unregistered, same parties)
unless, the contract not being subject to fixed-term registration (it is not
in art. 3 c. 1), its effects have already ceased (art. 26 c. 2).
@collega tu_registro 26 1
@collega tu_registro 26 2 -/
def verbaleTassatoC (c : ContrattoVerbale) (nonRegistrato stesseParti effettiCessati : Bool) : Bool :=
  verbaleTassato c (enunciazioneVerbaleTassata nonRegistrato stesseParti (!verbaleSoggetto c) effettiCessati)

theorem verbaleTassatoC_eq (c : ContrattoVerbale) (n s e : Bool) :
    verbaleTassatoC c n s e = verbaleTassato c (enunciazioneVerbaleTassata n s (!verbaleSoggetto c) e) := rfl

example : verbaleTassatoC .altro true true false = true
    ∧ verbaleTassatoC .altro true true true = false
    ∧ verbaleTassatoC .altro true false false = false := by decide

/-! ## Art. 19 ← artt. 3, 4, 6 -/

/-- The art. 19 c. 1 facts with lettere c), d) and the case-of-use limb of e)
computed: c) «contratti verbali di cui all'articolo 3, comma 1, lettera a)» and
«operazioni di cui all'articolo 4»; d) «contratti verbali di cui all'articolo
3, comma 1, lettera b)»; e) acts deposited «a norma» of art. 6. -/
def collegaUfficio (f : FattiUfficio) (c : ContrattoVerbale)
    (op : Option (EnteEstero × OperazioneEstera)) (deposito : Option Deposito) : FattiUfficio :=
  { f with
    verbaleArt3aOOperazioneArt4 := c == .locazioneImmobileItalia || operazioneArt4 op
    verbaleArt3b := c == .aziendaItalia
    depositoCasoDUsoArt6 := match deposito with | some d => casoDUso d | none => false }

/-- @fonte tu_registro 19 1
Registration d'ufficio with the art. 3, 4 and 6 classifications computed.
@collega tu_registro 3 1
@collega tu_registro 4 1
@collega tu_registro 6 1 -/
def registrazioneDUfficioC (richiestaPresentata : Bool) (f : FattiUfficio) (c : ContrattoVerbale)
    (op : Option (EnteEstero × OperazioneEstera)) (deposito : Option Deposito) (impostaRiscossa : Bool) : Bool :=
  registrazioneDUfficioDaFatti richiestaPresentata (collegaUfficio f c op deposito) impostaRiscossa

theorem registrazioneDUfficioC_eq (r : Bool) (f : FattiUfficio) (c : ContrattoVerbale)
    (op : Option (EnteEstero × OperazioneEstera)) (d : Option Deposito) (i : Bool) :
    registrazioneDUfficioC r f c op d i = registrazioneDUfficio r (casoUfficio (collegaUfficio f c op d)) i := rfl

/-- A verbal business lease inferred from a change of sign in the same shop:
lettera d). -/
example : casoUfficio (collegaUfficio
    { forma := .contrattoVerbale, stessaAttivitaStessoLocale := true, cambioDittaInsegnaTitolarita := true }
    .aziendaItalia none none) = some .d_presunzioniAzienda := by decide

/-! ## Art. 66 c. 2 ← art. 67 c. 2 e) -/

/-- @fonte tu_registro 66 2
The ban on State and local employees, «salvo quanto previsto dall'articolo 67,
comma 2, lettera e)», with that exception read from art. 67.
@collega tu_registro 67 2 -/
def vietatoImpiegatoC (usatoTermineFisso registrato giudiziale : Bool)
    (eccezione : Option EccezioneRilascio) (u : Uso) : Bool :=
  vietatoImpiegato usatoTermineFisso registrato
    { giudiziale := giudiziale, casoArt67e := eccezione == some .e_depositoObbligatorio } u

theorem vietatoImpiegatoC_eq (t r g : Bool) (e : Option EccezioneRilascio) (u : Uso) :
    vietatoImpiegatoC t r g e u
      = vietatoImpiegato t r { giudiziale := g, casoArt67e := e == some .e_depositoObbligatorio } u := rfl

example : vietatoImpiegatoC true false false (some .e_depositoObbligatorio) .deposito = false
    ∧ vietatoImpiegatoC true false false (some .f_esecuzioneForzata) .deposito = true := by decide

/-! ## Art. 62 ← art. 61 -/

/-- @fonte tu_registro 62 1
Payment «in proprio» when «non abbiano osservato le disposizioni dell'articolo
61», with art. 61 applied to the mentions in the act.
@collega tu_registro 61 1 -/
def pagaInProprioC (indicazioneInteresse patrocinio estremiDecreto dUfficio menzioneDUfficio
    usoConforme : Bool) : Bool :=
  pagaInProprio (menzioniRegolari indicazioneInteresse patrocinio estremiDecreto dUfficio menzioneDUfficio)
    usoConforme

theorem pagaInProprioC_eq (a b c d e u : Bool) :
    pagaInProprioC a b c d e u = pagaInProprio (menzioniRegolari a b c d e) u := rfl

example : pagaInProprioC true true false false false true = true := by decide

/-! ## Artt. 93 e 133 ← artt. 110, 111 -/

/-- Facts for the reductions of art. 110 cc. 1–5 (each `none` when the case
does not arise). -/
structure FattiRiduzioni where
  /-- c. 1: whole years since the earlier succession or gift, value of the
  goods common to both, total value -/
  ravvicinata : Option (Nat × Euro × Euro) := none
  /-- c. 2: value of the undeclared cultural immovables, Ministry attestation -/
  beniCulturali : Option (Euro × Bool) := none
  /-- c. 3: value of the rural land, relation admitted, coltivatore diretto,
  direct-farming family, regional attestation -/
  fondiRustici : Option (Euro × Bool × Bool × Bool × Bool) := none
  /-- c. 4: value of the craft-business immovables, relation admitted, deed of
  TU redditi art. 5 c. 4 a) -/
  impresaArtigiana : Option (Euro × Bool × Bool) := none
  /-- c. 5: value of the mountain business goods, zone, relation admitted,
  years of continuation, proof within sixty days -/
  montana : Option (Euro × Bool × Bool × Nat × Bool) := none

/-- Total of the art. 110 reductions on a tax `imposta` of a beneficiary whose
quota is worth `valoreQuota`. The c. 5 reduction is lost when its conditions
fail later (`riduzioneMontana` reports the forfeiture). -/
def riduzioniArt110 (imposta valoreQuota : Euro) (r : FattiRiduzioni) : Euro :=
  (match r.ravvicinata with
    | some (anni, comune, totale) => riduzioneSuccessioneRavvicinata imposta anni comune totale
    | none => 0)
  + (match r.beniCulturali with
    | some (v, att) => riduzioneBeniCulturaliNonDichiarati imposta valoreQuota v att
    | none => 0)
  + (match r.fondiRustici with
    | some (v, rap, cd, fam, att) => riduzioneFondiRustici imposta valoreQuota v rap cd fam att
    | none => 0)
  + (match r.impresaArtigiana with
    | some (v, rap, atto) => riduzioneImpresaArtigiana imposta valoreQuota v rap atto
    | none => 0)
  + (match r.montana with
    | some (v, zona, rap, anni, prova) =>
        let (rid, decaduta) := riduzioneMontana imposta valoreQuota v zona rap anni prova
        if decaduta then 0 else rid
    | none => 0)

/-- The art. 111 deduction: foreign tax paid on goods abroad (value of those
goods, total value, foreign tax), if any. -/
def detrazioniArt111 (impostaItaliana : Euro) : Option (Euro × Euro × Euro) → Euro
  | some (esteri, totale, estera) => detrazioneImpostaEstera impostaItaliana esteri totale estera
  | none => 0

/-- @fonte tu_registro 93 3
«Sull'imposta determinata ai sensi dei commi 1 e 2 si applicano le riduzioni
e le detrazioni di cui agli articoli 110 e 111», computed from those articles.
@collega tu_registro 110 1
@collega tu_registro 110 2
@collega tu_registro 110 3
@collega tu_registro 110 4
@collega tu_registro 110 5
@collega tu_registro 111 1 -/
def impostaSuccessioneNettaC (r : Rapporto) (quotaNetta : Euro) (disabile : Bool) (rid : FattiRiduzioni)
    (estero : Option (Euro × Euro × Euro)) : Euro :=
  let lorda := impostaSuccessioneLorda r quotaNetta disabile
  impostaSuccessioneNetta lorda (riduzioniArt110 lorda quotaNetta rid) (detrazioniArt111 lorda estero)

theorem impostaSuccessioneNettaC_eq (r : Rapporto) (q : Euro) (d : Bool) (rid : FattiRiduzioni)
    (e : Option (Euro × Euro × Euro)) :
    impostaSuccessioneNettaC r q d rid e
      = impostaSuccessioneNetta (impostaSuccessioneLorda r q d)
          (riduzioniArt110 (impostaSuccessioneLorda r q d) q rid)
          (detrazioniArt111 (impostaSuccessioneLorda r q d) e) := rfl

/-- A spouse inheriting 1.2 million euro pays 4 % of 200,000 = 8,000 euro;
half the estate is abroad, where 1,000 euro of tax was paid: 7,000 euro. A
second succession two full years after the first on the same goods cuts the
tax by three tenths: 5,600 euro. -/
example : impostaSuccessioneNettaC .coniuge 120000000 false {} none = 800000
    ∧ impostaSuccessioneNettaC .coniuge 120000000 false {} (some (60000000, 120000000, 100000)) = 700000
    ∧ impostaSuccessioneNettaC .coniuge 120000000 false { ravvicinata := some (2, 1, 1) } none = 560000 := by
  decide

/-- @fonte tu_registro 133 4
Gift tax net of «le riduzioni di cui all'articolo 110» (computed from that
article) and of the IVA on the transfer if the invoice is attached.
@collega tu_registro 110 1
@collega tu_registro 110 2
@collega tu_registro 110 3
@collega tu_registro 110 4
@collega tu_registro 110 6 -/
def impostaDonazioneNettaC (r : Rapporto) (valoreNetto donazioniAnteriori : Euro) (disabile : Bool)
    (rid : FattiRiduzioni) (iva : Euro) (fatturaAllegata : Bool) : Euro :=
  let lorda := impostaDonazioneLorda r valoreNetto donazioniAnteriori disabile
  impostaDonazioneNetta lorda (riduzioniArt110 lorda valoreNetto rid) iva fatturaAllegata

theorem impostaDonazioneNettaC_eq (r : Rapporto) (v a : Euro) (d : Bool) (rid : FattiRiduzioni)
    (iva : Euro) (fa : Bool) :
    impostaDonazioneNettaC r v a d rid iva fa
      = impostaDonazioneNetta (impostaDonazioneLorda r v a d)
          (riduzioniArt110 (impostaDonazioneLorda r v a d) v rid) iva fa := rfl

/-- A gift of 150,000 euro to a brother: 6 % of 50,000 = 3,000 euro; the same
goods received by succession four full years earlier: one tenth less. -/
example : impostaDonazioneNettaC .fratelloSorella 15000000 0 false {} 0 false = 300000
    ∧ impostaDonazioneNettaC .fratelloSorella 15000000 0 false { ravvicinata := some (4, 1, 1) } 0 false
        = 270000 := by decide

/-! ## Artt. 71, 79, 132, 193 ← art. 89 -/

/-- Facts deciding whether a transfer is one of art. 89 and whether its c. 3
recapture applies. -/
structure FattiArt89 where
  beneficiario : Beneficiario89
  stabilimento : Stabilimento := .italia
  /-- c. 2: disposed for the purposes of c. 1 -/
  finalitaComma1 : Bool := false
  /-- c. 3: use for those purposes proved within five years -/
  impiegoDimostratoEntro5Anni : Bool := true

/-- A transfer «di cui all'articolo 89»: cc. 1, 2 or 5. -/
def trasferimentoArt89 (f : FattiArt89) : Bool :=
  esenteArt89c1 f.beneficiario f.stabilimento
    || esenteArt89c2 f.beneficiario f.stabilimento f.finalitaComma1
    || esenteArt89c5 f.beneficiario

/-- «salvo quanto disposto dal comma 3»: a c. 2 transfer whose use was not
proved, so that `recuperoArt89c3` claims the tax (with interest). -/
def salvoArt89c3 (f : FattiArt89) : Bool :=
  esenteArt89c2 f.beneficiario f.stabilimento f.finalitaComma1
    && (recuperoArt89c3 f.impiegoDimostratoEntro5Anni 1).2

/-- @fonte tu_registro 71 2
Mortgage tax exemption with the art. 89 classification computed.
@collega tu_registro 89 1
@collega tu_registro 89 2
@collega tu_registro 89 3
@collega tu_registro 89 5 -/
def esenteIpotecariaC (interesseStato : Bool) (f : Option FattiArt89) : Bool :=
  match f with
  | some g => esenteIpotecaria interesseStato (trasferimentoArt89 g) (salvoArt89c3 g)
  | none => esenteIpotecaria interesseStato false false

theorem esenteIpotecariaC_eq (s : Bool) (g : FattiArt89) :
    esenteIpotecariaC s (some g) = esenteIpotecaria s (trasferimentoArt89 g) (salvoArt89c3 g) := rfl

/-- @fonte tu_registro 79 3
Cadastral tax with the art. 89 classification computed.
@collega tu_registro 89 1
@collega tu_registro 89 2
@collega tu_registro 89 3
@collega tu_registro 89 5 -/
def impostaCatastaleC (v : FattiVoltura) (f : Option FattiArt89) (valore : Euro) : Euro :=
  match f with
  | some g => impostaCatastale { v with trasferimentoArt89 := trasferimentoArt89 g
                                        salvoArt89c3 := salvoArt89c3 g } valore
  | none => impostaCatastale { v with trasferimentoArt89 := false, salvoArt89c3 := false } valore

theorem impostaCatastaleC_eq (v : FattiVoltura) (g : FattiArt89) (x : Euro) :
    impostaCatastaleC v (some g) x
      = impostaCatastale { v with trasferimentoArt89 := trasferimentoArt89 g, salvoArt89c3 := salvoArt89c3 g } x :=
  rfl

/-- @fonte tu_registro 132 3
Free registration of the deeds of art. 89 transfers, «salvo quanto previsto
dal comma 3» of that article.
@collega tu_registro 89 1
@collega tu_registro 89 2
@collega tu_registro 89 3
@collega tu_registro 89 5 -/
def registrazioneGratuitaC (f : FattiArt89) : Bool :=
  registrazioneGratuita (trasferimentoArt89 f && !salvoArt89c3 f)

theorem registrazioneGratuitaC_eq (f : FattiArt89) :
    registrazioneGratuitaC f = registrazioneGratuita (trasferimentoArt89 f && !salvoArt89c3 f) := rfl

/-- A bequest to a comune: no cadastral tax, free registration; a bequest to a
recognized association for its public-utility aims whose use is not proved in
five years: the cadastral tax is due (100,000 euro at 1 % = 1,000 euro). -/
example : impostaCatastaleC {} (some { beneficiario := .statoRegioneProvinciaComune }) 10000000 = 0
    ∧ registrazioneGratuitaC { beneficiario := .statoRegioneProvinciaComune } = true
    ∧ impostaCatastaleC {} (some { beneficiario := .altroEnte, finalitaComma1 := true,
                                   impiegoDimostratoEntro5Anni := false }) 10000000 = 100000 := by
  decide

/-- @fonte tu_registro 193 1
«Si applicano le disposizioni dell'articolo 89» to transfers to social
cooperatives, treated as c. 1 entities.
@collega tu_registro 89 1
@collega tu_registro 89 4 -/
def esenteCooperativaSocialeC (s : Stabilimento) : Bool :=
  trasferimentoArt89 { beneficiario := beneficiarioCooperativaSociale, stabilimento := s }

example : esenteCooperativaSocialeC .italia = true ∧ esenteCooperativaSocialeC (.altroStato false) = false := by
  decide

/-! ## Art. 73 c. 2 ← art. 50 (with allegato 4) -/

/-- @fonte tu_registro 73 2
The base for a mortgage securing an annuity or pension is its art. 50 value,
here computed by art. 50 with the allegato 4 coefficients (`none` beyond the
prospetto).
@collega tu_registro 50 2
@collega tu_registro all.4 prospetto -/
def baseIscrizioneRenditaC (annualita : Euro) (saggioLegale : Aliquota) (r : Rendita) : Option Euro :=
  (Allegati.valoreRenditaRegistro annualita saggioLegale r).map baseIscrizioneRendita

theorem baseIscrizioneRenditaC_eq (a : Euro) (s : Aliquota) (r : Rendita) :
    baseIscrizioneRenditaC a s r = (Allegati.valoreRenditaRegistro a s r).map baseIscrizioneRendita := rfl

/-- A perpetual annuity of 1,000 euro secures 40,000 euro. -/
example : baseIscrizioneRenditaC 100000 (25, 1000) .perpetua = some 4000000 := by decide

/-! ## Art. 112 c. 1 ← art. 113 c. 8 -/

/-- @fonte tu_registro 112 1
The declaration is due unless exempt under art. 113 c. 8 (estate to spouse and
direct line, assets up to 100,000 euro, no immovables).
@collega tu_registro 113 8 -/
def dichiarazioneDovutaC (soloConiugeELineaRetta : Bool) (attivo : Euro) (immobili : Bool) : Bool :=
  dichiarazioneDovuta (esoneroDichiarazione soloConiugeELineaRetta attivo immobili)

theorem dichiarazioneDovutaC_eq (s : Bool) (a : Euro) (i : Bool) :
    dichiarazioneDovutaC s a i = dichiarazioneDovuta (esoneroDichiarazione s a i) := rfl

example : dichiarazioneDovutaC true 9000000 false = false ∧ dichiarazioneDovutaC true 9000000 true = true := by
  decide

/-! ## Art. 113 c. 6 ← art. 98 c. 4 -/

/-- An event of art. 98 c. 4 on a cultural good that was excluded at the
opening: the good falls back into the estate. -/
def eventoArt98c4 (b : BeneCulturale) : Bool :=
  b.tutelatoPrimaApertura && b.obblighiAssolti && !esclusoBeneCulturale b

/-- @fonte tu_registro 113 6
A later event requires a substitute or supplementary declaration «salvo che
si tratti di eventi di cui all'articolo 98, comma 4», with that event read
from art. 98 on the good concerned (if any).
@collega tu_registro 98 1
@collega tu_registro 98 4 -/
def dichiarazioneSostitutivaRichiestaC (bene : Option BeneCulturale) (rimborsoFiscale muta : Bool) : Bool :=
  dichiarazioneSostitutivaRichiesta ((bene.map eventoArt98c4).getD false) rimborsoFiscale muta

theorem dichiarazioneSostitutivaRichiestaC_eq (b : BeneCulturale) (r m : Bool) :
    dichiarazioneSostitutivaRichiestaC (some b) r m = dichiarazioneSostitutivaRichiesta (eventoArt98c4 b) r m :=
  rfl

/-- Selling a protected painting within five years is an art. 98 c. 4 event
(handled there), not a ground for a substitute declaration. -/
example : dichiarazioneSostitutivaRichiestaC
    (some { tutelatoPrimaApertura := true, obblighiAssolti := true, alienatoEntro5Anni := true }) false true
      = false := by decide

/-! ## Art. 129 c. 2 ← art. 108 -/

/-- @fonte tu_registro 129 2
A testamentary acknowledgment of debt is a legacy «salvo che il debito sia
provato a norma dell'articolo 108», with art. 108 applied to the documents
produced.
@collega tu_registro 108 1 -/
def riconoscimentoDebitoELegatoC (p : ProvaDebito) (docs : List Documento108) : Bool :=
  riconoscimentoDebitoELegato (docs.any (documentoIdoneo p))

theorem riconoscimentoDebitoELegatoC_eq (p : ProvaDebito) (docs : List Documento108) :
    riconoscimentoDebitoELegatoC p docs = riconoscimentoDebitoELegato (docs.any (documentoIdoneo p)) := rfl

example : riconoscimentoDebitoELegatoC .scrittureImpresa [.estrattoNotarileImpresa] = false
    ∧ riconoscimentoDebitoELegatoC .scrittureImpresa [] = true := by decide

/-! ## Art. 130 c. 3 ← art. 130 c. 4 -/

/-- @fonte tu_registro 130 3
Operations on securities without proof of the declaration are allowed only
within the release of c. 4 (sole heir aged 26 or less, immovables in the
estate, up to the taxes due on them).
@collega tu_registro 130 4 -/
def operazioneTitoliConsentitaC (p : ProvaSuccessione) (unicoErede : Bool) (eta : Nat) (immobili : Bool)
    (impostePerImmobili attivita importoOperazione : Euro) : Bool :=
  operazioneTitoliConsentita p
    (decide (0 < importoOperazione)
      && decide (importoOperazione ≤ svincoloGiovaneErede unicoErede eta immobili impostePerImmobili attivita))

example : operazioneTitoliConsentitaC ⟨false, false, false⟩ true 25 true 300000 1000000 200000 = true
    ∧ operazioneTitoliConsentitaC ⟨false, false, false⟩ true 30 true 300000 1000000 200000 = false := by
  decide

/-! ## Art. 167 c. 2 ← allegato 3, art. 9 c. 4 -/

/-- The duty of tariff parte I art. 9 c. 3 paid on the statements listed
(only the c. 3 voices count: `I_9_3_a`, natural-person client, and
`I_9_3_b`, other client). -/
def bolloArt9c3Pagato (estratti : List Allegati.VoceBollo) : Euro :=
  (estratti.map fun v => match v with
    | .I_9_3_a | .I_9_3_b _ => Allegati.impostaVoce v
    | _ => 0).foldl (· + ·) 0

/-- @fonte tu_registro 167 2
The special stamp duty of 4 per mille, net of «l'eventuale imposta di bollo
pagata ai sensi dell'articolo 9, commi 3 e 4, della parte I della tariffa»:
the c. 4 duty on the same assets (computed by the tariff for the year) when
it was paid, and the c. 3 duty on the statements listed in `estrattiArt9c3`.

Deepened (review): only the c. 4 duty was netted; c. 3 was missing.
@collega tu_registro all.3 tariffa.I.9.4
@collega tu_registro all.3 tariffa.I.9.3 -/
def bolloSpecialeNettoC (valore : Euro) (anno : Nat) (bolloArt9Corrisposto : Bool)
    (estrattiArt9c3 : List Allegati.VoceBollo := []) : Euro :=
  bolloSpecialeNetto valore
    ((if bolloArt9Corrisposto then Allegati.impostaVoce (.I_9_4 anno) { somma := valore } else 0)
      + bolloArt9c3Pagato estrattiArt9c3)

theorem bolloSpecialeNettoC_eq (v : Euro) (a : Nat) :
    bolloSpecialeNettoC v a true = bolloSpecialeNetto v (Allegati.impostaVoce (.I_9_4 a) { somma := v } + 0) :=
  rfl

/-- 100,000 euro disclosed on a natural person's current account: 400 euro,
less 200 euro (c. 4, 2 per mille) and 34.20 euro (c. 3 a)). -/
example : bolloSpecialeNettoC 10000000 2027 true [.I_9_3_a] = 40000 - 20000 - 3420 := by decide

/-- 10,000 euro of disclosed assets: 40 euro special duty, less the 20 euro
(2 per mille) ordinary duty paid in 2027: 20 euro. -/
example : bolloSpecialeNettoC 1000000 2027 true = 2000 ∧ bolloSpecialeNettoC 1000000 2027 false = 4000 := by
  decide

/-! ## Art. 136 c. 1 ← artt. 97, 98 -/

/-- @fonte tu_registro 136 1
Fixed registration tax for gifts of cultural goods of art. 97 c. 1 g) with the
art. 98 c. 2 declaration and of goods exempt by law other than the securities
of art. 97 c. 1 h) and i), with the class read from art. 97.
@collega tu_registro 97 1
@collega tu_registro 98 2 -/
def donazioneAMisuraFissaC (e : Option Esclusione97) (dichiarazioneArt98c2 esentePerLegge : Bool) : Bool :=
  donazioneAMisuraFissa (e == some .g_beniCulturaliArt98 && dichiarazioneArt98c2) esentePerLegge
    (e == some .h_titoliDebitoPubblico || e == some .i_titoliStatoEAltriEsenti)

example : donazioneAMisuraFissaC (some .g_beniCulturaliArt98) true false = true
    ∧ donazioneAMisuraFissaC (some .h_titoliDebitoPubblico) false true = false := by decide

/-- @fonte tu_registro 136 1 a
@collega tu_registro 98 3
@collega tu_registro 98 4
«salvo quanto stabilito nei commi 3, 4 e 5 dello stesso articolo»: the
declaration also counts when the refusal was overturned on appeal to the
Ministry (art. 98 c. 3, «decisione di accoglimento del ricorso»), and the
fixed measure is lost when the good is sold within five years, exported
without authorisation, changes use without authorisation or the State's
pre-emption duties are not met (art. 98 c. 4). Art. 98 c. 5 only names the
competent bodies in Sicily and Trento/Bolzano. -/
def donazioneAMisuraFissa98C (e : Option Esclusione97) (dichiarazioneArt98c2 ricorsoAccoltoArt98c3
    decadenzaArt98c4 esentePerLegge : Bool) : Bool :=
  if e == some .g_beniCulturaliArt98 && decadenzaArt98c4 then false
  else donazioneAMisuraFissaC e (dichiarazioneArt98c2 || ricorsoAccoltoArt98c3) esentePerLegge

theorem donazioneAMisuraFissa98C_eq (e : Option Esclusione97) (d b : Bool) :
    donazioneAMisuraFissa98C e d false false b = donazioneAMisuraFissaC e d b := by
  simp [donazioneAMisuraFissa98C]

example : donazioneAMisuraFissa98C (some .g_beniCulturaliArt98) false true false false = true
    ∧ donazioneAMisuraFissa98C (some .g_beniCulturaliArt98) true false true false = false := by decide

/-! ## Art. 95 c. 1 ← artt. 97, 98 -/

/-- A good of the estate with what artt. 97 and 98 need to decide its
exclusion. -/
structure BeneEreditario where
  valore : Euro
  /-- art. 97 c. 1 class, and whether the credit (d), e)) was recognized -/
  esclusione97 : Option (Esclusione97 × Bool) := none
  /-- art. 98 facts, for protected cultural goods -/
  culturale : Option BeneCulturale := none

/-- Whether artt. 97 or 98 exclude the good. -/
def esclusoArtt97_98 (b : BeneEreditario) : Bool :=
  (match b.esclusione97 with | some (e, r) => esclusoArt97 e r | none => false)
    || (match b.culturale with | some c => esclusoBeneCulturale c | none => false)

/-- @fonte tu_registro 95 1
The assets of the estate, with the exclusions of artt. 97 and 98 computed
(the territorial limit of art. 88 is applied by `baseTerritoriale`).
@collega tu_registro 97 1
@collega tu_registro 98 1 -/
def attivoEreditarioC (beni : List BeneEreditario) : Euro :=
  attivoEreditario (beni.map fun b => (b.valore, esclusoArtt97_98 b))

theorem attivoEreditarioC_eq (beni : List BeneEreditario) :
    attivoEreditarioC beni = attivoEreditario (beni.map fun b => (b.valore, esclusoArtt97_98 b)) := rfl

/-- A house (300,000), BTP (50,000, excluded by art. 97 h)) and a contested
credit (20,000, d), not yet recognized): 300,000. -/
example : attivoEreditarioC [{ valore := 30000000 },
    { valore := 5000000, esclusione97 := some (.h_titoliDebitoPubblico, false) },
    { valore := 2000000, esclusione97 := some (.d_creditiContestati, false) }] = 30000000 := by decide

/-! ## Art. 180 c. 1 ← allegato 2 art. 2, art. 79 c. 1 -/

/-- @fonte tu_registro 180 1
Mortgage and cadastral taxes on sales of business immovables to which closed
real-estate funds are a party: the rates of allegato 2 art. 2 and of art. 79
c. 1, «ridotte della meta'». Returns (mortgage tax, cadastral tax).
@collega tu_registro all.2 tariffa.2
@collega tu_registro 79 1 -/
def impostePerFondoChiusoC (base : Euro) (fondoChiusoParte strumentale : Bool) : Euro × Euro :=
  let aIpo := match Allegati.misuraIpotecaria .t2 with
    | .proporzionale a => a
    | _ => (0, 1)
  (applica base (aliquotaFondoChiuso aIpo fondoChiusoParte strumentale),
   applica base (aliquotaFondoChiuso aliquotaCatastale fondoChiusoParte strumentale))

/-- One million euro: 1.5 % and 0.5 % instead of 3 % and 1 %. -/
example : impostePerFondoChiusoC 100000000 true true = (1500000, 500000)
    ∧ impostePerFondoChiusoC 100000000 false true = (3000000, 1000000) := by decide

/-! ## Art. 167 c. 3 ← allegato 3, art. 9 c. 4 -/

/-- @fonte tu_registro 167 3
The pro-rata special duty when segregation ends during the year, net of the
tariff art. 9 cc. 3–4 duty as in c. 2.
@collega tu_registro all.3 tariffa.I.9.4
@collega tu_registro all.3 tariffa.I.9.3 -/
def bolloSpecialeProRataC (valore : Euro) (anno : Nat) (bolloArt9Corrisposto : Bool)
    (giorniSegretazione giorniAnno : Int) (estrattiArt9c3 : List Allegati.VoceBollo := []) : Euro :=
  bolloSpecialeProRata valore
    ((if bolloArt9Corrisposto then Allegati.impostaVoce (.I_9_4 anno) { somma := valore } else 0)
      + bolloArt9c3Pagato estrattiArt9c3)
    giorniSegretazione giorniAnno

theorem bolloSpecialeProRataC_eq (v : Euro) (a : Nat) (g n : Int) :
    bolloSpecialeProRataC v a true g n
      = bolloSpecialeProRata v (Allegati.impostaVoce (.I_9_4 a) { somma := v } + 0) g n := rfl

/-! ## Art. 20 c. 4 ← art. 31 -/

/-- @fonte tu_registro 20 4
Express mention is required when registration was made with the fixed tax
«a norma dell'articolo 31»: acts treated as under a suspensive condition
(art. 31 cc. 1 and 3).
@collega tu_registro 31 1
@collega tu_registro 31 3 -/
def menzioneArt31RichiestaC (c : Condizione) : Bool :=
  menzioneArt31Richiesta (trattataComeSospensiva c)

theorem menzioneArt31RichiestaC_eq (c : Condizione) :
    menzioneArt31RichiestaC c = menzioneArt31Richiesta (trattataComeSospensiva c) := rfl

example : menzioneArt31RichiestaC .meraVolontaVenditore = true
    ∧ menzioneArt31RichiestaC .riservaProprieta = false := by decide

/-! ## Allegato 3, tabella art. 4 ← art. 154 -/

/-- @fonte tu_registro all.3 tabella.4.1
Copies and extracts requested in the State's interest by public offices are
exempt «quando non ricorre l'ipotesi prevista dall'articolo 154». That
hypothesis is a judicial proceeding (executive ones included) where the duty
is due from the State or from a person admitted to legal aid, so it is
prenotata a debito.
@collega tu_registro 154 1 -/
def esenzioneCopieUfficioC (inProcedimentoGiurisdizionale statoOPatrocinio : Bool) : Allegati.EsenzioneBollo :=
  .e4_1 (inProcedimentoGiurisdizionale && bolloPrenotatoADebito statoOPatrocinio)

theorem esenzioneCopieUfficioC_eq (g s : Bool) :
    esenzioneCopieUfficioC g s = .e4_1 (g && bolloPrenotatoADebito s) := rfl

example : Allegati.esente (esenzioneCopieUfficioC false true) = true
    ∧ Allegati.esente (esenzioneCopieUfficioC true true) = false := by decide

end LeanLeggi.Codice.Registro.Collegamenti
