import LeanLeggi.Codice.Adempimenti.Art019_031
/-!
# TU adempimenti e accertamento, artt. 32–48: valutazioni nel prospetto,
opzioni, delega unica, servizi digitali

@nonnormativo tu_adempimenti 44 2 delegation: option exercised under D.P.R. 442/1997 modalities
@nonnormativo tu_adempimenti 46 5 delegation: implementing modalities set by provvedimento
@nonnormativo tu_adempimenti 47 2 delegation: technical and administrative rules set by provvedimento
@nonnormativo tu_adempimenti 48 3 delegation: technical and administrative rules set by provvedimento
-/
namespace LeanLeggi.Codice.Adempimenti
open LeanLeggi.Codice

/-! ## Art. 32 — Immobili e beni registrati -/

/-- @fonte tu_adempimenti 32 1
Valued singly at cost: «il valore definitivamente accertato ai fini delle
imposte di registro o di successione o, in mancanza, il prezzo indicato
nell'atto di acquisto, maggiorati degli oneri accessori», net of the part
attributed to movables. -/
def costoImmobile (valoreAccertato : Option Euro) (prezzoAtto oneriAccessori quotaMobili : Euro) : Euro :=
  valoreAccertato.getD prezzoAtto + oneriAccessori - quotaMobili

/-- @fonte tu_adempimenti 32 2
Self-built or contracted assets: documented or estimated production cost at
completion date. -/
def costoCostruzione (costoDocumentato : Option Euro) (stimaAUltimazione : Euro) : Euro :=
  costoDocumentato.getD stimaAUltimazione

/-- @fonte tu_adempimenti 32 3
Increase for improvements: «tre per cento per ciascun anno o frazione d'anno
superiore a sei mesi», or the higher documented amount. `anni`/`mesiResidui`
= time held. -/
def anniMaggiorazione (anni mesiResidui : Nat) : Nat := anni + (if mesiResidui > 6 then 1 else 0)

def valoreMaggiorato (valore : Euro) (anni mesiResidui : Nat) (speseDocumentate : Euro) : Euro :=
  valore + max (pct valore (3 * anniMaggiorazione anni mesiResidui) 100) speseDocumentate

theorem maggiorazione_esempio : valoreMaggiorato 100000 2 7 0 = 109000 := by decide

/-- @fonte tu_adempimenti 32 4
Assets under construction: costs incurred «fino al 31 dicembre dell'anno
precedente». -/
def costoInCorso (costi : List (Data × Euro)) (annoRiferimento : Nat) : Euro :=
  (costi.filter (fun c => c.1.leB ⟨annoRiferimento - 1, 12, 31⟩)).foldl (fun s c => s + c.2) 0

/-! ## Art. 33 — Mobili strumentali -/

/-- @fonte tu_adempimenti 33 1
Grouped by year and coefficient, valued at acquisition cost plus accessory
charges; art. 32 cc. 2–3 apply. -/
def valoreMobileStrumentale (costo oneri : Euro) (anni mesiResidui : Nat) (speseDoc : Euro) : Euro :=
  valoreMaggiorato (costo + oneri) anni mesiResidui speseDoc

/-- @fonte tu_adempimenti 33 2
No cost documentation: normal value at acquisition; unknown acquisition date:
deemed 31 December of the previous year. -/
def costoMobile (costoDocumentato : Option Euro) (valoreNormale : Euro) : Euro :=
  costoDocumentato.getD valoreNormale

def dataAcquisizione (nota : Option Data) (annoRiferimento : Nat) : Data :=
  nota.getD ⟨annoRiferimento - 1, 12, 31⟩

/-- @fonte tu_adempimenti 33 3
Movables under construction: art. 32 c. 4. -/
def costoMobileInCorso := costoInCorso

/-! ## Art. 34 — Merci e materie prime -/

/-- @fonte tu_adempimenti 34 1
Goods for resale and raw materials: average cost from purchase invoices
registered for VAT in the previous year. -/
def costoMedio (quantitaTotale : Nat) (costoTotale : Euro) : Option Euro :=
  if quantitaTotale = 0 then none else some (costoTotale / quantitaTotale)

/-- @fonte tu_adempimenti 34 2
Products for sale: average sale price registered in the previous year
«diminuito del trenta per cento». -/
def valoreProdotti (prezzoMedio : Euro) : Euro := pct prezzoMedio 70 100

/-- @fonte tu_adempimenti 34 3
Without such records: normal value in the last half of the previous year,
less 30 % for products for sale. -/
def valoreSenzaRegistrazioni (valoreNormaleSemestre : Euro) (prodottoPerVendita : Bool) : Euro :=
  if prodottoPerVendita then pct valoreNormaleSemestre 70 100 else valoreNormaleSemestre

/-- @fonte tu_adempimenti 34 4
Work in progress: costs up to 31 December of the previous year. -/
def valoreSemilavorati := costoInCorso

/-- @fonte tu_adempimenti 34 5
Goods at permanent establishments of 30.1 d) subjects not produced or bought
by the establishment: for production, customs value at import or else normal
value at import date; for (re)sale, cc. 2–3. -/
def valoreBeniSO (perProduzione : Bool) (valoreDogana : Option Euro) (valoreNormaleImport valoreCommi2_3 : Euro) : Euro :=
  if perProduzione then valoreDogana.getD valoreNormaleImport else valoreCommi2_3

/-- @fonte tu_adempimenti 34 6
Real estate for (re)sale: art. 32. -/
def valoreImmobileMerce := costoImmobile

/-! ## Artt. 35–39 -/

/-- @fonte tu_adempimenti 35 1
Listed securities: average settlement prices of the previous year. -/
def media (xs : List Euro) : Option Euro :=
  if xs.isEmpty then none else some (xs.foldl (· + ·) 0 / xs.length)

def valoreTitoloQuotato (prezziAnnoPrecedente : List Euro) : Option Euro := media prezziAnnoPrecedente

/-- @fonte tu_adempimenti 35 2
Unlisted shares: cost or, if undocumented, per the last balance sheet of the
issuer approved before 1 January of the reference year. -/
def valoreAzioneNonQuotata (costo : Option Euro) (valoreUltimoBilancio : Euro) : Euro :=
  costo.getD valoreUltimoBilancio

/-- @fonte tu_adempimenti 35 3
Unlisted bonds: average prices of comparable listed bonds (maturity and rate). -/
def valoreObbligazioneNonQuotata (prezziAnaloghi : List Euro) : Option Euro := media prezziAnaloghi

/-- @fonte tu_adempimenti 36 1
Receivables and payables at nominal value; receivables net of losses before
1 January of the reference year. -/
def valoreCredito (nominale perditeAnteriori : Euro) : Euro := nominale - perditeAnteriori

/-- @fonte tu_adempimenti 37 1
Other assets: acquisition cost. -/
def valoreAltreAttivita (costo : Euro) : Euro := costo

/-- @fonte tu_adempimenti 38 1
Accumulated depreciation = sum of the maximum ordinary quotas from
acquisition to 31 December of the previous year. -/
def ammortamentoPregresso (quoteMassimeAnnue : List Euro) : Euro := quoteMassimeAnnue.foldl (· + ·) 0

/-- @fonte tu_adempimenti 38 2
Quotas at the coefficients in force each year; for movables valued at normal
value with unknown date (art. 33 c. 2 second part), depreciation = 50 % of
their value. -/
def ammortamentoMobileDataIgnota (valore : Euro) : Euro := pct valore 50 100

def quotaAnno (costo : Euro) (coefficientePermille : Nat) : Euro := pct costo coefficientePermille 1000

/-- @fonte tu_adempimenti 39 1
Pension/severance provision for staff in service on 1 January: «non inferiore
al cinquanta per cento» of the amount due under law and contracts. -/
def accantonamentoMinimo (ammontareMaturato : Euro) : Euro := pct ammontareMaturato 50 100

def accantonamentoRegolare (accantonato ammontareMaturato : Euro) : Bool :=
  accantonato ≥ accantonamentoMinimo ammontareMaturato

/-! ## Artt. 40–43 — Prospetto -/

/-- @fonte tu_adempimenti 40 1
Values in the prospetto «si considerano riconosciuti ai fini delle imposte sui
redditi»: the tax value of an item is its prospetto value. -/
def valoreFiscale (valoreProspetto : Euro) : Euro := valoreProspetto

/-- @fonte tu_adempimenti 40 2
The net difference «non costituisce componente positiva o negativa del reddito
imponibile». -/
def componenteRedditoDaProspetto (_attivita _passivita : Euro) : Euro := 0

/-- @fonte tu_adempimenti 41 1
Items grouped per c.c. art. 2424; difference shown as net equity. -/
def patrimonioNetto (attivita passivita : Euro) : Euro := attivita - passivita

/-- @fonte tu_adempimenti 42 1
The prospetto and documents are kept under art. 29 c. 2. -/
def obbligoConservazioneProspetto (accertamentiDefiniti : Bool) : Bool := !accertamentiDefiniti

/-- @fonte tu_adempimenti 43 1
Failure to draw up the prospetto in time: income determined under art. 254
c. 2, TU sanzioni art. 34 c. 1-ter apart. -/
def determinazioneArt254c2 (prospettoRedattoInTermine : Bool) : Bool := !prospettoRedattoInTermine

/-- @fonte tu_adempimenti 43 2
Deadlines referred to the year of the prospetto. -/
def annoTermini (annoProspetto : Nat) : Nat := annoProspetto

/-- @fonte tu_adempimenti 43 3
The prospetto equals the inventory for art. 254 c. 2 c) and TU sanzioni
art. 34; art. 43 does not apply to 30.1 c) subjects (professionals). -/
def art43Applicabile (soggetto30c : Bool) : Bool := !soggetto30c

/-! ## Artt. 44–45 — Opzione per il regime ordinario -/

/-- @fonte tu_adempimenti 44 1 a
Subjects of TU redditi art. 75 cc. 1–3 may opt for ordinary bookkeeping. -/
def puoOptareOrdinaria (soggettoArt75c1_3 : Bool) : Bool := soggettoArt75c1_3

/-- @fonte tu_adempimenti 44 1
«Ai fini delle imposte sul reddito» (single lettera a)). -/
def opzioneArt44 := puoOptareOrdinaria

/-- @fonte tu_adempimenti 44 3
If within the three years revenues exceed the art. 23 c. 1 limits, the
ordinary regime applies for the following year. -/
def ordinarioAnnoSeguente (ricavi : Euro) (t : TipoAttivita) : Bool :=
  ricavi > sogliaSemplificata t

/-- @fonte tu_adempimenti 44 4
Revenues for the option: previous period, annualised; at start-up, expected
revenues, communicated «entro trenta giorni dall'inizio di attivita'». -/
def ragguaglioAnno (ricavi : Euro) (giorni : Nat) : Euro :=
  if giorni = 0 then 0 else ricavi * 365 / giorni

def comunicazioneInizioTempestiva (inizio comunicazione : Data) : Bool := entroGiorni inizio comunicazione 30

/-- @fonte tu_adempimenti 45 1
Options communicated with the return filed during the first period of the
regime: art. 344 c. 1 still applies (taken as input). -/
def opzioneValida (validaSecondoArt344c1 : Bool) : Bool := validaSecondoArt344c1

/-! ## Art. 46 — Delega unica -/

/-- @fonte tu_adempimenti 46 1
The taxpayer may delegate the intermediaries of D.P.R. 322/1998 art. 3 c. 3
to use the services of the Agency and of AdER «compilando un unico modello». -/
def delegabile (intermediarioArt3c3 : Bool) : Bool := intermediarioArt3c3

/-- @fonte tu_adempimenti 46 2
The services delegated must be identified «in modo puntuale». -/
def delegaValida (serviziIndividuati : List String) : Bool := !serviziIndividuati.isEmpty

/-- @fonte tu_adempimenti 46 3
«La delega scade il 31 dicembre del quarto anno successivo a quello in cui e'
conferita, salvo revoca.» -/
def scadenzaDelega (conferimento : Data) : Data := ⟨conferimento.anno + 4, 12, 31⟩

def delegaEfficace (conferimento oggi : Data) (revocata : Bool) : Bool :=
  !revocata && entro oggi (scadenzaDelega conferimento)

theorem delega_2026 : scadenzaDelega ⟨2026, 3, 1⟩ = ⟨2030, 12, 31⟩ := rfl

/-- @fonte tu_adempimenti 46 4
Renunciation by the intermediary «esclusivamente in via telematica». -/
def rinunciaValida (telematica : Bool) : Bool := telematica

/-! ## Artt. 47–48 — Servizi digitali e cassetto fiscale -/

/-- Digital services of art. 47 c. 1. -/
inductive ServizioDigitale
  | assistenzaDistanza | registrazioneScrittePrivate | certificati
  | contraddittorioDistanza | calcoloVersamento | ulterioriAdempimenti
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 47 1 a
Remote assistance. -/
def servizioA : ServizioDigitale := .assistenzaDistanza
/-- @fonte tu_adempimenti 47 1 b
Registration of private deeds. -/
def servizioB : ServizioDigitale := .registrazioneScrittePrivate
/-- @fonte tu_adempimenti 47 1 c
Request and issue of Agency certificates. -/
def servizioC : ServizioDigitale := .certificati
/-- @fonte tu_adempimenti 47 1 d
Remote dialogue with the offices and exchange of audit documents. -/
def servizioD : ServizioDigitale := .contraddittorioDistanza
/-- @fonte tu_adempimenti 47 1 e
Computation and payment of sums due after audits and liquidation. -/
def servizioE : ServizioDigitale := .calcoloVersamento
/-- @fonte tu_adempimenti 47 1 f
Further fulfilments. -/
def servizioF : ServizioDigitale := .ulterioriAdempimenti

/-- @fonte tu_adempimenti 47 1
The Agency makes these services available to taxpayers. -/
def serviziDigitali : List ServizioDigitale := [servizioA, servizioB, servizioC, servizioD, servizioE, servizioF]

/-- @fonte tu_adempimenti 48 1
Reserved area: data, acts and communications of the Agency concerning the
taxpayer, including AdER rolls on Agency acts. -/
def consultabileNelCassetto (riguardaContribuente gestitoDaAgenzia ruoloSuAttoAgenzia : Bool) : Bool :=
  riguardaContribuente && (gestitoDaAgenzia || ruoloSuAttoAgenzia)

/-- @fonte tu_adempimenti 48 2
Acquisition also via bulk structured-data transfer. -/
def modalitaAcquisizione : List String := ["consultazione", "trasferimento massivo strutturato"]

end LeanLeggi.Codice.Adempimenti
