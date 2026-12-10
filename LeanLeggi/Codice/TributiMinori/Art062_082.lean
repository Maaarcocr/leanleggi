import LeanLeggi.Codice.TributiMinori.VocabolarioA
/-!
# TU tributi erariali minori, Titolo VII: imposta sui servizi digitali, artt. 62–82

@nonnormativo tu_tributi_minori 78 1 mere delegation of implementing rules to provvedimenti
@nonnormativo tu_tributi_minori 80 1 financial neutrality clause
@nonnormativo tu_tributi_minori 81 1 annual report of the Minister to Parliament
@nonnormativo tu_tributi_minori 82 2 confirmation of the repeal of L. 205/2017 art. 1 cc. 1011-1019
-/
namespace LeanLeggi.Codice.TributiMinori
open LeanLeggi.Codice

/-! ## Artt. 62–64 — Istituzione, ambito, soggetti -/

/-- @fonte tu_tributi_minori 62 1
«E' istituita l'imposta sui servizi digitali a decorrere dal 1° gennaio
2020.» -/
def inizioDST : Data := ⟨2020, 1, 1⟩

/-- @fonte tu_tributi_minori 79 1
The provisions apply «a decorrere dal 1° gennaio 2020» (same date as art. 62). -/
def dstInVigore (d : Data) : Bool := inizioDST.le d

/-- The three taxable services, art. 65 c. 1. -/
inductive ServizioDigitale
  /-- @fonte tu_tributi_minori 65 1 a
  «veicolazione su un'interfaccia digitale di pubblicita' mirata agli utenti
  della medesima interfaccia» -/
  | pubblicitaMirata
  /-- @fonte tu_tributi_minori 65 1 b
  multi-sided digital interface letting users contact and interact, also to
  facilitate direct supplies of goods or services; `facilitaCessioni` tells
  the type of artt. 71 b) 1) and 73 b) 1) from the type of number 2) -/
  | interfacciaMultilaterale (facilitaCessioni : Bool)
  /-- @fonte tu_tributi_minori 65 1 c
  «trasmissione di dati raccolti da utenti e generati dall'utilizzo di
  un'interfaccia digitale» -/
  | trasmissioneDati
  deriving DecidableEq, Repr

/-- Excluded supplies, art. 66. -/
inductive Esclusione66
  /-- @fonte tu_tributi_minori 66 1 a
  direct supply of goods and services within a digital intermediation service -/
  | fornituraDiretta
  /-- @fonte tu_tributi_minori 66 1 b
  goods or services ordered on the supplier's own website when it does not act
  as intermediary -/
  | sitoFornitore
  /-- @fonte tu_tributi_minori 66 1 c
  interface whose exclusive or main purpose is supplying digital content,
  communication or payment services by the operator -/
  | contenutiComunicazionePagamento
  /-- @fonte tu_tributi_minori 66 1 d
  interface used to manage: 1) interbank settlement or securities settlement
  and delivery systems; 2) trading platforms or systematic internalisers'
  systems; 3) crowdfunding investment consultation and lending
  intermediation; 4) wholesale trading venues; 5) central counterparties;
  6) central depositories; 7) other authorised and supervised connection
  systems for financial instruments. `numero` = 1..7 -/
  | infrastrutturaFinanziaria (numero : Nat)
  /-- @fonte tu_tributi_minori 66 1 e
  sale of data by the providers of the services of lettera d) -/
  | datiInfrastrutture
  /-- @fonte tu_tributi_minori 66 1 f
  electricity, gas, environmental certificates and fuel exchange platforms,
  their data and every connected activity -/
  | piattaformeEnergia
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori 66 1
«Non si considerano servizi digitali» the supplies a)–f) (lettera d) only
for its numbers 1–7). -/
def esclusoArt66 : Option Esclusione66 → Bool
  | some (.infrastrutturaFinanziaria n) => 1 ≤ n && n ≤ 7
  | some _ => true
  | none => false

/-- One revenue item of a taxpayer. -/
structure RicavoDigitale where
  servizio : ServizioDigitale
  esclusione : Option Esclusione66 := none
  /-- @fonte tu_tributi_minori 67 1
  the customer is controlled, controlling or under common control (art. 2359
  c.c.): «Non sono tassabili» -/
  infragruppo : Bool := false
  /-- @fonte tu_tributi_minori 70 1
  consideration for an interface facilitating sale of excise goods (dir.
  2020/262 art. 1(1)) directly and inseparably linked to the volume or value
  of those sales: «Non sono considerati» -/
  accisaCollegata : Bool := false
  /-- @fonte tu_tributi_minori 69 1
  for b) services, paid for supplies economically independent of access to
  and use of the taxable service: excluded from the consideration -/
  operazioneIndipendente : Bool := false
  lordo : Euro
  ivaEAltreIndirette : Euro

/-- @fonte tu_tributi_minori 68 1
Taxable revenues «sono assunti al lordo dei costi e al netto dell'imposta sul
valore aggiunto e di altre imposte indirette». -/
def ricavoAssunto (r : RicavoDigitale) : Euro := r.lordo - r.ivaEAltreIndirette

/-- @fonte tu_tributi_minori 69 1
Consideration for b) services is all that the interface users pay, except
consideration for supplies independent of access and use. -/
def compresoCorrispettivoB (r : RicavoDigitale) : Bool :=
  match r.servizio with
  | .interfacciaMultilaterale _ => !r.operazioneIndipendente
  | _ => true

/-- @fonte tu_tributi_minori 67 1
Intragroup revenues are not taxable (art. 2359 c.c.). -/
def tassabileNonInfragruppo (r : RicavoDigitale) : Bool := !r.infragruppo

/-- @fonte tu_tributi_minori 70 1
Excise-goods facilitation linked to sales volume or value is not counted. -/
def consideratoAccise (r : RicavoDigitale) : Bool := !r.accisaCollegata

/-- Revenue item that enters the worldwide digital revenues (artt. 65–70). -/
def ricavoRilevante (r : RicavoDigitale) : Bool :=
  !esclusoArt66 r.esclusione && tassabileNonInfragruppo r && consideratoAccise r && compresoCorrispettivoB r

/-- @fonte tu_tributi_minori 64 1
Taxpayers: businesses with revenues from art. 65 services in Italy which,
alone or as a group, in the previous calendar year had worldwide revenues
«non inferiore a 750 milioni di euro». -/
def soggettoDST (esercitaImpresa ricaviServiziInItalia : Bool) (ricaviMondialiAnnoPrecedente : Euro) : Bool :=
  esercitaImpresa && ricaviServiziInItalia && ricaviMondialiAnnoPrecedente ≥ 75000000000

/-- @fonte tu_tributi_minori 63 1
The tax applies to revenues from art. 65 services realised by art. 64
subjects «nel corso dell'anno solare». Revenues of the year that enter the
computation. -/
def ricaviAnno (ricavi : List RicavoDigitale) : Euro :=
  somma ((ricavi.filter ricavoRilevante).map ricavoAssunto)

/-! ## Artt. 71–73 — Localizzazione e territorialità -/

/-- Facts about a user in a tax period. -/
structure Utente where
  /-- a) the ad appeared on the device while used in Italy to access the interface -/
  pubblicitaSuDispositivoInItalia : Bool := false
  /-- b) 1) used a device in Italy to access and concluded a corresponding operation -/
  operazioneConclusaDaItalia : Bool := false
  /-- b) 2) holds an account for all or part of the period, opened from a device in Italy -/
  contoApertoInItalia : Bool := false
  /-- c) data generated using a device in Italy (this or an earlier period) transmitted in this period -/
  datiGeneratiInItaliaTrasmessi : Bool := false

/-- @fonte tu_tributi_minori 71 1
The tax period is the calendar year; a revenue is taxable in a period if the
user is located in Italy in that period, under a), b) 1)–2), c). -/
def utenteLocalizzato : ServizioDigitale → Utente → Bool
  | .pubblicitaMirata, u => u.pubblicitaSuDispositivoInItalia
  | .interfacciaMultilaterale true, u => u.operazioneConclusaDaItalia
  | .interfacciaMultilaterale false, u => u.contoApertoInItalia
  | .trasmissioneDati, u => u.datiGeneratiInItaliaTrasmessi

/-- @fonte tu_tributi_minori 72 1
A device is located in Italy «con riferimento principalmente all'indirizzo
di protocollo Internet (IP)» or another geolocation system. -/
def dispositivoInItalia (ipInItalia : Option Bool) (altraGeolocalizzazione : Bool) : Bool :=
  ipInItalia.getD altraGeolocalizzazione

/-- Quantities for the Italian share of each service, art. 73. -/
structure Proporzioni where
  /-- a) ads placed using data of a user located in Italy / all ads -/
  messaggiItalia : Nat
  messaggiTotali : Nat
  /-- b) 1) operations with a user located in Italy / all operations -/
  operazioniItalia : Nat
  operazioniTotali : Nat
  /-- b) 2) users with an account opened in Italy who used the interface in the year / all users -/
  utentiContoItalia : Nat
  utentiTotali : Nat
  /-- c) users whose sold data were generated or collected while in Italy / all users -/
  utentiDatiItalia : Nat
  utentiDatiTotali : Nat

/-- @fonte tu_tributi_minori 73 1
Taxable revenues = worldwide revenues from the service × the Italian share:
a) ads, b) 1) operations, b) 2) users with accounts, c) users whose data were
sold. -/
def ricaviTassabiliServizio (s : ServizioDigitale) (p : Proporzioni) (ricaviMondiali : Euro) : Euro :=
  let (n, d) : Nat × Nat := match s with
    | .pubblicitaMirata => (p.messaggiItalia, p.messaggiTotali)
    | .interfacciaMultilaterale true => (p.operazioniItalia, p.operazioniTotali)
    | .interfacciaMultilaterale false => (p.utentiContoItalia, p.utentiTotali)
    | .trasmissioneDati => (p.utentiDatiItalia, p.utentiDatiTotali)
  if d = 0 then 0 else ricaviMondiali * n / d

/-! ## Art. 74 — Aliquota -/

/-- @fonte tu_tributi_minori 74 1
«applicando l'aliquota del 3 per cento all'ammontare dei ricavi tassabili». -/
def impostaDST (ricaviTassabili : Euro) : Euro := applicaPB ricaviTassabili 300

theorem dst_es : impostaDST 100000000 = 3000000 := by decide

/-! ## Art. 75 — Dichiarazione e versamenti -/

/-- @fonte tu_tributi_minori 75 1
Advance «pari al 30 per cento» of the previous year's tax by 30 November of
the year; balance by 16 May of the following year; annual return by 30 June
«dello stesso anno» (read as the year of the balance); one group company is
appointed for all group companies. Returns (advance deadline, advance,
balance deadline, balance, return deadline). -/
def scadenzeDST (anno : Nat) (impostaAnnoPrec impostaAnno : Euro) : Data × Euro × Data × Euro × Data :=
  let acc := applicaPB impostaAnnoPrec 3000
  (⟨anno, 11, 30⟩, acc, ⟨anno + 1, 5, 16⟩, impostaAnno - acc, ⟨anno + 1, 6, 30⟩)

/-! ## Art. 76 — Identificazione -/

/-- Facts about a non-resident DST taxpayer. -/
structure NonResidenteDST where
  stabileOrganizzazione : Bool
  partitaIVA : Bool
  /-- established in a non-EU/EEA state without an Italian administrative
  cooperation agreement and recovery-assistance agreement -/
  statoNonCooperativo : Bool

/-- @fonte tu_tributi_minori 76 1
Non-residents without PE and VAT number meeting art. 64 ask for a DST
identification number; those in non-cooperative non-EU/EEA states appoint a
fiscal representative; resident group companies are jointly liable. Returns
(identification number required, representative required). -/
def obblighiNonResidente (n : NonResidenteDST) (soggetto : Bool) : Bool × Bool :=
  let senza := soggetto && !n.stabileOrganizzazione && !n.partitaIVA
  (senza, !n.stabileOrganizzazione && soggetto && n.statoNonCooperativo)

def solidaleGruppoResidente (residente stessoGruppo : Bool) : Bool := residente && stessoGruppo

/-! ## Art. 77 — Contabilità -/

/-- @fonte tu_tributi_minori 77 1
Monthly accounts of revenues and of the quantities for the art. 73 shares;
amounts in other currencies converted at «l'ultimo tasso di cambio
pubblicato nella Gazzetta Ufficiale dell'Unione europea, noto il primo giorno
del mese» of collection. `tassi` = (publication date, units of the currency
per euro × 10^6), oldest first; amounts in minor units. -/
def tassoApplicabile (tassi : List (Data × Int)) (meseIncasso anno : Nat) : Option Int :=
  (tassi.filter fun (d, _) => d.le ⟨anno, meseIncasso, 1⟩).getLast?.map (·.2)

def importoConvertito (importoValuta : Int) (tasso : Int) : Euro :=
  if tasso = 0 then 0 else importoValuta * 1000000 / tasso

/-! ## Art. 82 — Abrogazione futura -/

/-- @fonte tu_tributi_minori 82 1
The DST rules «sono abrogate dalla data di entrata in vigore delle
disposizioni» deriving from international agreements on digital taxation. -/
def dstVigente (d : Data) (entrataInVigoreAccordo : Option Data) : Bool :=
  dstInVigore d && match entrataInVigoreAccordo with
    | some a => d.lt a
    | none => true

end LeanLeggi.Codice.TributiMinori
