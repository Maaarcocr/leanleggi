import LeanLeggi.Codice.Registro.Art099_111
/-!
# TU imposta di registro, Parte III: dichiarazione della successione e
liquidazione (artt. 112–118)
-/
namespace LeanLeggi.Codice.Registro
open LeanLeggi.Codice

/-! ## Art. 112 — Procedimento e termini -/

/-- @fonte tu_registro 112 1
The succession is declared to the Agenzia under artt. 113–115 within the term
of art. 116 (see `scadenzaDichiarazione`). -/
def dichiarazioneDovuta (esoneroArt113c8 : Bool) : Bool := !esoneroArt113c8

/-- @fonte tu_registro 112 2
Tax is self-assessed by the liable persons on the declaration (art. 118) and
self-assessed again on a substitute or supplementary declaration (art. 113
c. 6). Returns the further payment due on re-assessment. -/
def riautoliquidazione (impostaNuova impostaGiaVersata : Euro) : Euro := max 0 (impostaNuova - impostaGiaVersata)

/-- @fonte tu_registro 112 3
The office checks the self-assessment under art. 118 (see `avvisoArt118`). -/
def controlloAutoliquidazione (autoliquidata dovutaSecondoDichiarazione : Euro) : Euro :=
  dovutaSecondoDichiarazione - autoliquidata

/-- @fonte tu_registro 112 4
For incomplete or unfaithful declarations (art. 117 cc. 2–3) the office
adjusts and assesses the higher tax (TU adempimenti art. 309); the notice must
be served «entro il termine di decadenza di due anni dal pagamento
dell'imposta principale». -/
def rettificaTempestiva (pagamentoPrincipale notifica : Giorno) (giorniDueAnni : Int) : Bool :=
  decide (notifica ≤ pagamentoPrincipale + giorniDueAnni)

/-- @fonte tu_registro 112 5
Omitted declaration: assessment d'ufficio (the text still cites art. 35 of
D.Lgs. 346/1990); omitted substitute or supplementary declaration: re-
assessment d'ufficio; notice within five years of the deadline of the omitted
declaration. -/
def accertamentoOmessaTempestivo (scadenzaDichiarazione notifica : Giorno) (giorniCinqueAnni : Int) : Bool :=
  decide (notifica ≤ scadenzaDichiarazione + giorniCinqueAnni)

/-- @fonte tu_registro 112 6
Errors in the liquidations of cc. 3–5 may be corrected, the notice served
within the decadence term of the liquidation corrected. -/
def correzioneTempestiva (scadenzaLiquidazioneOriginaria notifica : Giorno) : Bool :=
  decide (notifica ≤ scadenzaLiquidazioneOriginaria)

/-- @fonte tu_registro 112 7
Tax is due even if the declaration is filed after the c. 5 decadence term; cc.
2, 4 and 6 then apply to that declaration. -/
def dovutaAncheTardiva (dichiarazionePresentata : Bool) (imposta : Euro) : Euro :=
  if dichiarazionePresentata then imposta else 0

/-- Source of a succession-tax liquidation. -/
inductive OrigineLiquidazione | autoliquidazione | controlloAutoliquidazione | accertamentoDUfficio | rettifica
  deriving DecidableEq, Repr

/-- @fonte tu_registro 112 8
Principal: self-assessed tax and that liquidated on checking the
self-assessment; complementary: from assessment d'ufficio or adjustment. -/
def tipoImpostaSuccessione : OrigineLiquidazione → TipoImposta
  | .autoliquidazione | .controlloAutoliquidazione => .principale
  | .accertamentoDUfficio | .rettifica => .complementare

/-! @nonnormativo tu_registro 112 9 the Agenzia director may define simplified liquidation, payment and filing procedures -/

/-- @fonte tu_registro 112 10
«I termini di cui al presente articolo decorrono dalla regolarizzazione
spontanea degli errori od omissioni.» Returns the start day of the terms.
@parziale scope unclear: the text makes every term of the article run from a
spontaneous regularization, without saying when one has occurred -/
def decorrenzaTermini (ordinaria : Giorno) (regolarizzazioneSpontanea : Option Giorno) : Giorno :=
  regolarizzazioneSpontanea.getD ordinaria

/-! ## Art. 113 — Dichiarazione della successione -/

/-- @fonte tu_registro 113 1
Filed telematically; non-residents may send it by registered mail or
equivalent with certain date, and it «si intende presentata alla data di
spedizione». -/
def dataPresentazione (nonResidente : Bool) (spedizione ricezione : Giorno) : Giorno :=
  if nonResidente then spedizione else ricezione

/-- Persons obliged to declare. -/
inductive ObbligatoDichiarazione
  | chiamato | legatario | rappresentanteLegale | trusteeTestamentario
  | immessoPossessoAssente | amministratoreEredita | curatoreEreditaGiacente | esecutoreTestamentario
  deriving DecidableEq, Repr

/-- @fonte tu_registro 113 2
Obliged: called heirs and legatees (also on presumed death) or their legal
representatives, testamentary trustees, those in temporary possession of an
absent person's goods, administrators and curators of the estate, executors. -/
def obbligatiDichiarazione : List ObbligatoDichiarazione :=
  [.chiamato, .legatario, .rappresentanteLegale, .trusteeTestamentario, .immessoPossessoAssente,
   .amministratoreEredita, .curatoreEreditaGiacente, .esecutoreTestamentario]

/-- @fonte tu_registro 113 3
«a pena di nullita'» on the approved model, signed by at least one obliged
person or their agent. -/
def dichiarazioneValida (suModello sottoscrittaDaObbligato : Bool) : Bool := suModello && sottoscrittaDaObbligato

/-- @fonte tu_registro 113 4
With several obliged persons, the declaration is not omitted if filed by one. -/
def dichiarazioneOmessa (presentatePerObbligato : List Bool) : Bool := !presentatePerObbligato.any id

/-- @fonte tu_registro 113 5
Called heirs and legatees are exempt if, before the art. 116 term, they
renounced, or (not in possession) asked for a curator (art. 528 c.c.), and
informed the office with the documents. -/
def esonerato (rinunciaOCuratorePrimaScadenza informatoUfficio : Bool) : Bool :=
  rinunciaOCuratorePrimaScadenza && informatoUfficio

/-- @fonte tu_registro 113 6
An event after filing (other than art. 98 c. 4 and tax refunds) that changes
the devolution or raises the tax requires a substitute or supplementary
declaration (cc. 1, 3, 9 apply). -/
def dichiarazioneSostitutivaRichiesta (eventoArt98c4 rimborsoFiscale mutaDevoluzioneOAumentaImposta : Bool) : Bool :=
  !eventoArt98c4 && !rimborsoFiscale && mutaDevoluzioneOAumentaImposta

/-- @fonte tu_registro 113 7
Tax refunds due to the deceased are paid, unless otherwise communicated, to
the called heirs listed in a declaration showing devolution by law, pro rata
to their quotas; one who does not accept pays it back. -/
def rimborsoAlChiamato (rimborso : Euro) (quota : Aliquota) (devolutaPerLegge accetta : Bool) : Euro :=
  if devolutaPerLegge && accetta then applica rimborso quota else 0

/-- @fonte tu_registro 113 8
No declaration if the estate goes to spouse and direct-line relatives, assets
≤ 100,000 euro and no immovables or real rights on them (unless later
accruals change this). -/
def esoneroDichiarazione (soloConiugeELineaRetta : Bool) (attivo : Euro) (immobili : Bool) : Bool :=
  soloConiugeELineaRetta && decide (attivo ≤ 10000000) && !immobili

/-- @fonte tu_registro 113 9
«La dichiarazione nulla si considera omessa.» -/
def consideraOmessa (presentata valida : Bool) : Bool := !presentata || !valida

/-! ## Art. 114 — Contenuto della dichiarazione -/

/-- Required contents (art. 114 c. 1; letter e) suppressed). -/
inductive Contenuto114
  | a_defunto | b_chiamatiELegatari | c_beni | d_impiegoDebitiSeiMesi
  | f_creditiContestati | g_creditiVersoPA | h_passivita | i_domicilioEletto
  | l_valoreNetto | m_riduzioniDetrazioni | n_pagamentoIpoCatastali
  deriving DecidableEq, Repr

/-- @fonte tu_registro 114 1
«Dalla dichiarazione della successione devono risultare» a)–n). -/
def contenutoRichiesto : List Contenuto114 :=
  [.a_defunto, .b_chiamatiELegatari, .c_beni, .d_impiegoDebitiSeiMesi, .f_creditiContestati,
   .g_creditiVersoPA, .h_passivita, .i_domicilioEletto, .l_valoreNetto, .m_riduzioniDetrazioni,
   .n_pagamentoIpoCatastali]

/-- @fonte tu_registro 114 2
A legatee's declaration needs only a), b), and c), h), m), n) for the legacy,
e) for gifts to them (letter e) is suppressed: see findings) and i) for their
domicile. -/
def contenutoLegatario : List Contenuto114 :=
  [.a_defunto, .b_chiamatiELegatari, .c_beni, .h_passivita, .m_riduzioniDetrazioni,
   .n_pagamentoIpoCatastali, .i_domicilioEletto]

def contenutoRichiestoPer (legatario : Bool) : List Contenuto114 :=
  if legatario then contenutoLegatario else contenutoRichiesto

/-! @nonnormativo tu_registro 114 3 the Agenzia director may amend contents and attachments to remove information no longer relevant -/

/-- @fonte tu_registro 114 4
Sums and values are rounded to the euro (down below 50 cents, else up). -/
def arrotondaDichiarazione (x : Euro) : Euro := arrotondaEuro x

/-! ## Art. 115 — Allegati -/

/-- Attachments (art. 115 c. 1). -/
inductive Allegato115
  | a_certificazioneMorte | b_statoFamiglia | c_ultimaVolonta | d_accordoLegittima
  | e_bilancioInventario | f_altriInventari | g_provePassivitaRiduzioni | h_prospettoLiquidazione
  deriving DecidableEq, Repr

/-- @fonte tu_registro 115 1
Attachments a)–h); receipts for the taxes are kept by heirs and legatees until
the art. 112 c. 4 adjustment term expires. -/
def allegatiRichiesti : List Allegato115 :=
  [.a_certificazioneMorte, .b_statoFamiglia, .c_ultimaVolonta, .d_accordoLegittima,
   .e_bilancioInventario, .f_altriInventari, .g_provePassivitaRiduzioni, .h_prospettoLiquidazione]

/-- @fonte tu_registro 115 2
A legatee attaches only a), b), c) and the later ones limited to the legacy. -/
def allegatiLegatario (pertinentiAlLegato : List Allegato115) : List Allegato115 :=
  [.a_certificazioneMorte, .b_statoFamiglia, .c_ultimaVolonta]
    ++ (allegatiRichiesti.drop 3).filter pertinentiAlLegato.contains

/-- @fonte tu_registro 115 4
Documents c), d), e), f), g) may be replaced by plain copies with a sworn
statement (D.P.R. 445/2000 art. 47); the Agenzia may still ask originals. -/
def copiaSempliceAmmessa : Allegato115 → Bool
  | .c_ultimaVolonta | .d_accordoLegittima | .e_bilancioInventario | .f_altriInventari
  | .g_provePassivitaRiduzioni => true
  | _ => false

/-- @fonte tu_registro 115 5
Foreign-language attachments: art. 11 cc. 5 and 6. -/
def traduzioneAllegato (linguaStraniera linguaAmmessa : Bool) : Bool :=
  traduzioneNecessaria linguaStraniera linguaAmmessa

/-- @fonte tu_registro 115 6
If proof of liabilities or reductions is insufficient, the office invites the
declarant to integrate it; new documents «entro sei mesi dalla notificazione
dell'avviso». -/
def integrazioneTempestiva (notifica produzione : Giorno) (giorniSeiMesi : Int) : Bool :=
  decide (produzione ≤ notifica + giorniSeiMesi)

/-- @fonte tu_registro 115 7
Public documents not issued within the filing term (incl. the art. 98 c. 2
declaration and art. 110–111 attestations): art. 108 c. 4 applies if a copy
of the request is attached. -/
def provaDifferitaAmmessa (copiaDomandaAllegata : Bool) : Bool := copiaDomandaAllegata

/-! ## Art. 116 — Termine -/

/-- Start events of art. 116 c. 2. -/
inductive Decorrenza116
  | apertura
  /-- a) legal representatives, curators, executors, trustees: legal notice of appointment -/
  | a_notiziaNomina (d : Giorno)
  /-- b) liquidazione giudiziale pending or opened within six months: closure -/
  | b_chiusuraLiquidazione (d : Giorno)
  /-- c) absence or presumed death: possession, or enforceability of judgment -/
  | c_possessoOSentenza (d : Giorno)
  /-- d) acceptance with benefit of inventory: end of the inventory term -/
  | d_inventario (d : Giorno)
  /-- e) renunciation or art. 113 cc. 5–6 event, or later knowledge -/
  | e_rinunziaOEvento (d : Giorno)
  /-- f) art. 113 c. 8 later accruals -/
  | f_sopravvenienze (d : Giorno)

/-- @fonte tu_registro 116 1
«entro dodici mesi dalla data di apertura della successione». `piu12Mesi`
adds twelve months to a day. -/
def scadenzaDichiarazione (apertura : Giorno) (piu12Mesi : Giorno → Giorno) (d : Decorrenza116) : Giorno :=
  piu12Mesi <| match d with
    | .apertura => apertura
    | .a_notiziaNomina x | .b_chiusuraLiquidazione x | .c_possessoOSentenza x
    | .d_inventario x | .e_rinunziaOEvento x | .f_sopravvenienze x => x

/-- @fonte tu_registro 116 2
The term runs from the events a)–f) instead of the opening (see
`Decorrenza116`). -/
theorem decorrenzaSpeciale116 (a x : Giorno) (f : Giorno → Giorno) :
    scadenzaDichiarazione a f (.d_inventario x) = f x := rfl

/-- @fonte tu_registro 116 3
Until the term, the declaration may be amended under artt. 113–115. -/
def modificabile (oggi scadenza : Giorno) : Bool := decide (oggi ≤ scadenza)

/-- @fonte tu_registro 116 4
Filing with a wrong office counts on the day it reaches the competent one. -/
def dataEffettivaPresentazione (ufficioCompetente : Bool) (presentazione arrivoAlCompetente : Giorno) : Giorno :=
  if ufficioCompetente then presentazione else arrivoAlCompetente

/-! ## Art. 117 — Irregolarità, incompletezza, infedeltà -/

/-- @fonte tu_registro 117 1
Irregular: missing items a), b), c), n) of art. 114 c. 1 or attachments a), b)
(and c), d), f), h) when relevant). The office invites regularization within
sixty days; otherwise the declaration is deemed omitted. -/
def irregolare (contenuti : List Contenuto114) (allegati : List Allegato115) (allegatiPertinenti : List Allegato115) : Bool :=
  !([Contenuto114.a_defunto, .b_chiamatiELegatari, .c_beni, .n_pagamentoIpoCatastali].all contenuti.contains)
  || !([Allegato115.a_certificazioneMorte, .b_statoFamiglia].all allegati.contains)
  || !((allegatiPertinenti.filter fun a =>
        a == .c_ultimaVolonta || a == .d_accordoLegittima || a == .f_altriInventari
          || a == .h_prospettoLiquidazione).all allegati.contains)

def omessaPerIrregolarita (irreg : Bool) (avviso regolarizzazione : Option Giorno) : Bool :=
  irreg && match avviso, regolarizzazione with
    | some a, some r => !entro a 60 r
    | some _, none => true
    | none, _ => false

/-- @fonte tu_registro 117 2
Incomplete if not all goods and rights of the estate are listed. -/
def incompleta (beniEredita beniDichiarati : List String) : Bool :=
  !beniEredita.all beniDichiarati.contains

/-- @fonte tu_registro 117 3
Unfaithful if goods are stated below the artt. 99–104 values, or nonexistent
liabilities are claimed on untrue attestations or documents. -/
def infedele (valoriDichiarati valoriLegali : List Euro) (passivitaInesistenti : Bool) : Bool :=
  (valoriDichiarati.zip valoriLegali).any (fun (d, l) => decide (d < l)) || passivitaInesistenti

/-! ## Art. 118 — Liquidazione in base alla dichiarazione -/

/-- @fonte tu_registro 118 1
The liable persons self-assess on the declaration (even late, before notice of
assessment), taking account of supplementary declarations and of tax refunds
received; with immovables they also pay mortgage, cadastral, stamp taxes and
fees within the art. 116 terms. -/
def autoliquidazioneAmmessa (presentata accertamentoNotificato : Bool) : Bool :=
  presentata && !accertamentoNotificato

/-- Items the office excludes when checking (art. 118 c. 2 a)–c)). -/
structure VociControllo where
  passivitaNonDeducibili : Euro
  passivitaSenzaDocumenti : Euro
  riduzioniNonSpettanti : Euro
  erroriMateriali : Euro

/-- @fonte tu_registro 118 2
The office checks self-assessment and payments, corrects material errors and
excludes a) liabilities not meeting artt. 106–109 or charges barred by art. 94
c. 1; b) liabilities without documents; c) reductions not in artt. 110–111 or
undocumented. Returns the corrected base. -/
def baseCorretta (baseDichiarata : Euro) (v : VociControllo) : Euro :=
  baseDichiarata + v.passivitaNonDeducibili + v.passivitaSenzaDocumenti + v.erroriMateriali

/-- @fonte tu_registro 118 3
Higher tax: notice «nel termine di decadenza di due anni dalla data di
presentazione della dichiarazione», inviting payment within sixty days of the
tax, the TU sanzioni art. 48-bis sanction and interest. -/
def avvisoArt118Tempestivo (presentazione notifica : Giorno) (giorniDueAnni : Int) : Bool :=
  decide (notifica ≤ presentazione + giorniDueAnni)

def dovutoAvvisoArt118 (maggioreImposta sanzione48bis interessi : Euro) : Euro × Nat :=
  (maggioreImposta + sanzione48bis + interessi, 60)

/-- @fonte tu_registro 118 4
The article applies also to re-assessment on substitute declarations and to
higher tax on supplementary ones. -/
def ambitoArt118 (originaria sostitutiva integrativa : Bool) : Bool :=
  originaria || sostitutiva || integrativa

end LeanLeggi.Codice.Registro
