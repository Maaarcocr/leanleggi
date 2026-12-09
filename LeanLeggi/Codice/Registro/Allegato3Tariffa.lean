import LeanLeggi.Codice.Registro.Allegato1
import LeanLeggi.Codice.Registro.Art132_151
/-!
# TU imposta di registro — Allegato 3: tariffa dell'imposta di bollo

Parte I («Atti, documenti e registri soggetti all'imposta di bollo fin
dall'origine», artt. 1–16) and parte II («… in caso d'uso», artt. 17–27). The
Normattiva export shows the tariff only as an image; the text is taken from
the Gazzetta Ufficiale publication of D.Lgs. 1° agosto 2025, n. 123 (S.O.
n. 29/L to G.U. n. 186 of 12 August 2025, pp. 70–107), file
`data/allegati/gu/tu_registro__Allegato_3.gu.txt`.

The GU text is the original one. The amendments quoted in the AGGIORNAMENTO
notes of the consolidated text are applied:
* (1) D.Lgs. 192/2025 art. 18 c. 5 b) replaces nota 3 to art. 6
  (`bolloDelegazionePagamento`);
* (2) L. 199/2025 art. 1 cc. 145–146 inserts the exclusions into nota 3 to
  art. 2, for contracts from 20 November 2026 (`esclusoDaNota3Art2`);
* (4) D.L. 38/2026 art. 12 raises art. 9 c. 3 b) from «euro 100,00» to «euro
  118,00» for statements issued from its entry into force
  (`importoArt9c3b`, `VoceBollo.I_9_3_b`);
* (7) D.Lgs. 141/2026 art. 4 c. 1: ddd) in art. 1 c. 3 a) «comma 1-bis»
  becomes «comma 2»; eee) in art. 9 c. 3 nota 2 and c. 4 the reference to TUIR
  art. 67 c. 1 c-sexies) becomes TU redditi art. 76 c. 1 i) (crypto-assets);
  fff) nota 3 to art. 15 is repealed.

Every tariff item is a constructor of `VoceBollo`; `misuraVoce` gives the
measure (fixed per act, per sheet, per copy, per hundred pages, or a rate on
the sum), `parteVoce` the part, `modiVoce` the payment modes of the «Modo di
pagamento» column, `momentoVoce` when the duty is due. `impostaVoce` computes
the duty on the facts of a document (`FattiBollo`), applying TU art. 141 cc. 3
and 4 (rounding and minimum) to proportional duties. The notes that carry
their own rules are functions next to their article. Money in euro cents.
-/
namespace LeanLeggi.Codice.Registro.Allegati
open LeanLeggi.Codice LeanLeggi.Codice.Registro

/-! ## Measures, modes, items -/

/-- How a tariff item measures the stamp duty. -/
inductive MisuraBollo
  /-- once per act, request, certificate, contract or formality -/
  | fissa (importo : Euro)
  /-- «per ogni esemplare» (each copy pays) -/
  | perEsemplare (importo : Euro)
  /-- «per ogni foglio» (art. 143: a sheet is four faces) -/
  | perFoglio (importo : Euro)
  /-- «per ogni foglio o esemplare»: each sheet of each copy -/
  | perFoglioOEsemplare (importo : Euro)
  /-- «per ogni cento pagine o frazione di cento pagine» -/
  | perCentoPagine (importo : Euro)
  /-- an amount in thousandths of a euro, per copy (art. 7 c. 1 a): «euro
  0,258») -/
  | millesimiPerEsemplare (millesimi : Int)
  /-- a rate on the sum or value of the document -/
  | proporzionale (aliquota : Aliquota)
  /-- the brackets of art. 10 -/
  | scaglioniArt10
  deriving DecidableEq, Repr

/-- The facts of a document the measures need. -/
structure FattiBollo where
  /-- sheets (TU art. 143) -/
  fogli : Nat := 1
  /-- copies -/
  esemplari : Nat := 1
  /-- pages of a register (art. 11 nota 1: a page is a face) -/
  pagine : Nat := 0
  /-- the sum (bills, receipts) or value (financial products) -/
  somma : Euro := 0
  deriving Repr

/-- The «Modo di pagamento» column. -/
inductive ModoTariffaBollo
  /-- «Contrassegno telematico» (TU art. 141 c. 1 a)) -/
  | contrassegno
  /-- «in modo virtuale» (TU art. 141 c. 1 b), art. 150) -/
  | virtuale
  /-- «con le modalità di cui all'articolo 3 del testo unico in materia di
  versamenti e di riscossione» -/
  | versamentoTUVersamenti
  /-- «mediante versamento da eseguire con le stesse modalità previste per il
  pagamento degli altri tributi dovuti per l'esecuzione delle formalità per via
  telematica» -/
  | conTributiFormalita
  /-- «con le stesse modalità previste per gli altri tributi liquidati
  dall'obbligato» (art. 4 c. 2) -/
  | conAltriTributiLiquidati
  /-- «disposizione di pagamento per via telematica ovvero … pagamento a
  intermediario convenzionato» -/
  | dispPagamentoTelematica
  /-- «in modo virtuale tramite le Camere di commercio» (art. 1 c. 5) -/
  | virtualeCamereCommercio
  /-- versamento su conto corrente postale -/
  | contoCorrentePostale
  /-- «Contrassegni emessi ai sensi dell'articolo 141, comma 1, lettera a) …
  aventi data di emissione non successiva a quella riportata sulla cambiale»
  (art. 5) -/
  | contrassegniCambiali
  /-- paid at the offices that issue the act (dogane) -/
  | riscossaDagliUffici
  /-- with the imposta di registro (art. 15 c. 1 modo 4) -/
  | conImpostaRegistro
  deriving DecidableEq, Repr

/-- One item of the tariff, with the facts that select its amount. -/
inductive VoceBollo
  /-- I.1.1 notarial and public-officer acts, certificates, extracts and
  conforming copies -/
  | I_1_1
  /-- I.1.2 a)–f) notarial acts on immovables registered telematically,
  including copies, transcription notes, volture and art. 2678 c.c. -/
  | I_1_2_a | I_1_2_b | I_1_2_c | I_1_2_d | I_1_2_e | I_1_2_f
  /-- I.1.3 a)–d) other notarial acts registered telematically -/
  | I_1_3_a | I_1_3_b | I_1_3_c | I_1_3_d
  /-- I.1.4 a)–c) filings with the registro delle imprese -/
  | I_1_4_a | I_1_4_b | I_1_4_c
  /-- I.1.5 a)–e) industrial-property filings -/
  | I_1_5_a | I_1_5_b | I_1_5_c | I_1_5_d | I_1_5_e
  /-- I.2.1 private writings, per sheet -/
  | I_2_1
  /-- I.2 nota 3 banking, financial and consumer-credit contracts, per
  contract -/
  | I_2_nota3
  /-- I.2 nota 4 utility contracts, per contract -/
  | I_2_nota4
  /-- I.3.1–3.4 petitions to public administrations, telematic petitions,
  transcription notes, telematic real-estate notes -/
  | I_3_1 | I_3_2 | I_3_3 | I_3_4
  /-- I.3.5 a)–b) telematic formalities for unregistered acts -/
  | I_3_5_a | I_3_5_b
  /-- I.4.1–4.6 acts of public administrations, succession certificates,
  cadastral certificates, telematic acts, acts of notoriety, religious
  certificates -/
  | I_4_1 | I_4_2 | I_4_3 | I_4_4 | I_4_5 | I_4_6
  /-- I.5 bills of exchange -/
  | I_5_1_a | I_5_1_b | I_5_2 | I_5_3 | I_5_4 | I_5_5 | I_5_6 | I_5_7_a | I_5_7_b | I_5_8
  /-- I.6.1 pledge notes, delegations, credit instruments: as bills
  (`pagabileEstero` selects the 5.1 a) or b) rate) -/
  | I_6_1 (pagabileEstero : Bool)
  /-- I.7.1 a) bank cheques with the requisites -/
  | I_7_1_a
  /-- I.7.1 b) cheques lacking a requisite or with another date: as bills -/
  | I_7_1_b (pagabileEstero : Bool)
  /-- I.8.1 a) cashier's cheques conforming to R.D. 1736/1933 -/
  | I_8_1_a
  /-- I.8.1 b) non-conforming cashier's cheques: as bills -/
  | I_8_1_b (pagabileEstero : Bool)
  /-- I.8.2 Banca d'Italia drafts -/
  | I_8_2
  /-- I.9.1 invoices, receipts and quittances -/
  | I_9_1
  /-- I.9.2 statements of account and debit/credit letters above 77,47 euro -/
  | I_9_2
  /-- I.9.3 a) bank statements, natural-person client -/
  | I_9_3_a
  /-- I.9.3 b) bank statements, other client; `dalDL38`: issued from the entry
  into force of D.L. 38/2026 -/
  | I_9_3_b (dalDL38 : Bool)
  /-- I.9.4 periodic communications on financial products, by year -/
  | I_9_4 (anno : Nat)
  /-- I.10.1 commercial receipts negotiated at banks -/
  | I_10_1
  /-- I.11.1 a) books and registers -/
  | I_11_1_a
  /-- I.12.1 judicial notices in the Gazzetta; I.13.1 copies of company acts
  (art. 2435 c.c.); I.14.1 certificates of judicial bodies -/
  | I_12_1 | I_13_1 | I_14_1
  /-- I.15 judicial acts: civil and administrative proceedings, telematic tax
  appeals, summons of witnesses, exequatur of awards -/
  | I_15_1 | I_15_2 | I_15_3 | I_15_4
  /-- I.16 criminal matters -/
  | I_16_1_a | I_16_1_b | I_16_2
  /-- II.17–II.23 acts subject in case of use -/
  | II_17_1 | II_18_1 | II_18_2 | II_19_1 | II_20_1 | II_21_1 | II_22_1 | II_23_1
  /-- II.24.1 a) foreign bills; `assoggettataEstero`: already subject to a
  stamp or similar duty abroad (halved, modo 2) -/
  | II_24_1_a (pagabileEstero assoggettataEstero : Bool)
  /-- II.24.1 b) foreign L. 227/1977 bills -/
  | II_24_1_b
  /-- II.25.1 foreign acts: as the similar act made in Italy -/
  | II_25_1 (similare : VoceBollo)
  /-- II.26.1 lottery tickets; II.27.1 a)–b) residual acts and registers -/
  | II_26_1 | II_27_1_a | II_27_1_b
  deriving DecidableEq, Repr

/-- «Le stesse imposte stabilite per le cambiali»: art. 5 c. 1 a) (payable in
Italy, 12 per mille) or b) (payable abroad, 9 per mille). -/
def misuraCambiale (pagabileEstero : Bool) : MisuraBollo :=
  .proporzionale (if pagabileEstero then (9, 1000) else (12, 1000))

/-- Rate of art. 9 c. 4 by year: «1 per mille annuo per il 2012, 1,5 per mille
per l'anno 2013, 2 per mille a decorrere dall'anno 2014». -/
def aliquotaArt9c4 (anno : Nat) : Aliquota :=
  if anno ≤ 2012 then (1, 1000) else if anno == 2013 then (15, 10000) else (2, 1000)

/-- Art. 10 brackets: «quando la somma non supera euro 129,11 — euro 2,00;
oltre euro 129,11 fino a euro 258,23 — euro 2,58; oltre euro 258,23 fino a euro
516,64 — euro 4,65; oltre euro 516,64 — euro 6,80». -/
def scaglioneArt10 (somma : Euro) : Euro :=
  if somma ≤ 12911 then 200 else if somma ≤ 25823 then 258 else if somma ≤ 51664 then 465 else 680

/-- @fonte tu_registro all.3 tariffa.I.1.1
@fonte tu_registro all.3 tariffa.I.1.2.a
@fonte tu_registro all.3 tariffa.I.1.2.b
@fonte tu_registro all.3 tariffa.I.1.2.c
@fonte tu_registro all.3 tariffa.I.1.2.d
@fonte tu_registro all.3 tariffa.I.1.2.e
@fonte tu_registro all.3 tariffa.I.1.2.f
@fonte tu_registro all.3 tariffa.I.1.3
@fonte tu_registro all.3 tariffa.I.1.3.a
@fonte tu_registro all.3 tariffa.I.1.3.b
@fonte tu_registro all.3 tariffa.I.1.3.c
@fonte tu_registro all.3 tariffa.I.1.3.d
@fonte tu_registro all.3 tariffa.I.1.4.a
@fonte tu_registro all.3 tariffa.I.1.4.b
@fonte tu_registro all.3 tariffa.I.1.4.c
@fonte tu_registro all.3 tariffa.I.1.5.a
@fonte tu_registro all.3 tariffa.I.1.5.b
@fonte tu_registro all.3 tariffa.I.1.5.c
@fonte tu_registro all.3 tariffa.I.1.5.d
@fonte tu_registro all.3 tariffa.I.1.5.e
@fonte tu_registro all.3 tariffa.I.2.1
@fonte tu_registro all.3 tariffa.I.2.nota4
@fonte tu_registro all.3 tariffa.I.3.1
@fonte tu_registro all.3 tariffa.I.3.2
@fonte tu_registro all.3 tariffa.I.3.nota4
@fonte tu_registro all.3 tariffa.I.3.3
@fonte tu_registro all.3 tariffa.I.3.4
@fonte tu_registro all.3 tariffa.I.3.5.a
@fonte tu_registro all.3 tariffa.I.3.5.b
@fonte tu_registro all.3 tariffa.I.4.1
@fonte tu_registro all.3 tariffa.I.4.2
@fonte tu_registro all.3 tariffa.I.4.3
@fonte tu_registro all.3 tariffa.I.4.4
@fonte tu_registro all.3 tariffa.I.4.nota5
@fonte tu_registro all.3 tariffa.I.4.5
@fonte tu_registro all.3 tariffa.I.4.6
@fonte tu_registro all.3 tariffa.I.5.1.a
@fonte tu_registro all.3 tariffa.I.5.1.b
@fonte tu_registro all.3 tariffa.I.5.2
@fonte tu_registro all.3 tariffa.I.5.3
@fonte tu_registro all.3 tariffa.I.5.4
@fonte tu_registro all.3 tariffa.I.5.5
@fonte tu_registro all.3 tariffa.I.5.6
@fonte tu_registro all.3 tariffa.I.5.7.a
@fonte tu_registro all.3 tariffa.I.5.7.b
@fonte tu_registro all.3 tariffa.I.5.8
@fonte tu_registro all.3 tariffa.I.6.1
@fonte tu_registro all.3 tariffa.I.7.1.a
@fonte tu_registro all.3 tariffa.I.7.1.b
@fonte tu_registro all.3 tariffa.I.8.1.a
@fonte tu_registro all.3 tariffa.I.8.1.b
@fonte tu_registro all.3 tariffa.I.8.2
@fonte tu_registro all.3 tariffa.I.9.1
@fonte tu_registro all.3 tariffa.I.9.2
@fonte tu_registro all.3 tariffa.I.9.3.a
@fonte tu_registro all.3 tariffa.I.9.3.b
@fonte tu_registro all.3 tariffa.I.9.4
@fonte tu_registro all.3 tariffa.I.10.1
@fonte tu_registro all.3 tariffa.I.11.1.a
@fonte tu_registro all.3 tariffa.I.12.1
@fonte tu_registro all.3 tariffa.I.13.1
@fonte tu_registro all.3 tariffa.I.14.1
@fonte tu_registro all.3 tariffa.I.15.1
@fonte tu_registro all.3 tariffa.I.15.2
@fonte tu_registro all.3 tariffa.I.15.3
@fonte tu_registro all.3 tariffa.I.15.4
@fonte tu_registro all.3 tariffa.I.16.1.a
@fonte tu_registro all.3 tariffa.I.16.1.b
@fonte tu_registro all.3 tariffa.I.16.2
@fonte tu_registro all.3 tariffa.II.17.1
@fonte tu_registro all.3 tariffa.II.18.1
@fonte tu_registro all.3 tariffa.II.18.2
@fonte tu_registro all.3 tariffa.II.19.1
@fonte tu_registro all.3 tariffa.II.20.1
@fonte tu_registro all.3 tariffa.II.21.1
@fonte tu_registro all.3 tariffa.II.22.1
@fonte tu_registro all.3 tariffa.II.23.1
@fonte tu_registro all.3 tariffa.II.24.1.a
@fonte tu_registro all.3 tariffa.II.24.1.modo2
@fonte tu_registro all.3 tariffa.II.24.1.b
@fonte tu_registro all.3 tariffa.II.25.1
@fonte tu_registro all.3 tariffa.II.26.1
@fonte tu_registro all.3 tariffa.II.27.1.a
@fonte tu_registro all.3 tariffa.II.27.1.b
The «Imposte dovute» column, item by item (fixed amounts in the «Fisse»
column, rates in the «Proporzionali» column):
* art. 1: c. 1 notarial acts, certificates, extracts and conforming copies
  «per ogni foglio euro 16,00»; c. 2 notarial acts on immovables registered
  telematically, including copies for registration and mortgage formalities,
  notes, volture and the art. 2678 c.c. register: a) transfers or creation of
  real rights of enjoyment «euro 230,00», b) the same with registro delle
  imprese formalities «euro 300,00», c) all other acts with real-estate
  formalities «euro 155,00», d) c) with registro delle imprese «euro 225,00»,
  e) immovables only in libro fondiario territories «euro 125,00», f) e) with
  registro delle imprese «euro 195,00»; c. 3 other acts registered
  telematically and their copies: a) company acts «non ricompresi nel comma
  2» (D.Lgs. 141/2026 replaced «comma 1-bis») with the copy and the registro
  delle imprese application «euro 156,00», b) «procure, deleghe e simili euro
  30,00», c) «atti di cessione di quote sociali euro 15,00», d) «tutti gli
  altri atti euro 45,00»; c. 4 telematic filings with the registro delle
  imprese, «per ciascuna domanda, denuncia o atto»: a) «ditte individuali euro
  17,50», b) «società di persone euro 59,00», c) «società di capitali euro
  65,00»; c. 5 industrial-property filings: a) trademarks, plant varieties,
  supplementary certificates, topographies «euro 48,00», b) patents, utility
  models, designs with the attachments 1)–3) «euro 16,00», c) transcription
  «euro 80,00», d) annotation «euro 16,00», e) other requests «euro 16,00»;
* art. 2: c. 1 private writings «per ogni foglio euro 16,00»; nota 4 utility
  contracts «per ogni contratto, indipendentemente dal numero di copie e di
  fogli … euro 16,00»;
* art. 3: c. 1 petitions to public administrations «per ogni foglio euro
  16,00»; c. 2 telematic petitions «euro 16,00», nota 4: «a prescindere dalla
  dimensione del documento»; c. 3 transcription and inscription notes «per ogni
  foglio euro 16,00»; c. 4 telematic real-estate notes «euro 59,00»; c. 5
  telematic formalities for acts registered under art. 1 c. 3 a) and d) or not
  registrable: a) «euro 108,00», b) volture «euro 15,00»;
* art. 4: c. 1 acts of public administrations issued on request «per ogni
  foglio Euro 16,00»; c. 2 succession certificates «per ogni certificato euro
  85,00»; c. 3 cadastral certificates from the databases «euro 28,00»; c. 4
  telematic acts «euro 16,00», nota 5: «a prescindere dalla dimensione del
  documento»; c. 5 «Atti di notorietà e pubblicazioni di matrimonio, per ogni
  foglio euro 16,00»; c. 6 religious certificates for civil use «per ogni
  foglio euro 16,00»;
* art. 5 (bills): c. 1 a) «emesse e pagabili nello Stato 12 per mille», b)
  «pagabili all'estero 9 per mille»; c. 2 bank drafts «11 per mille»; cc. 3–8
  (export bills, bills accepted by banks and cambiali finanziarie, agrarian
  bills, D.P.R. 601/1973 bills, L. 227/1977 bills a) and b), BEI and Council of
  Europe bills) «0,1 per mille»;
* art. 6 c. 1, art. 7 c. 1 b), art. 8 c. 1 b): «Le stesse imposte stabilite per
  le cambiali»; art. 7 c. 1 a) «per ogni assegno euro 0,258»; art. 8 c. 1 a)
  «6 per mille per ogni anno»; c. 2 «4 per mille per ogni anno»;
* art. 9: c. 1 invoices, receipts, quittances «per ogni esemplare euro
  2,00»; c. 2 statements and debit/credit letters «quando la somma supera euro
  77,47, per ogni esemplare euro 2,00»; c. 3 bank statements «per ogni
  esemplare con periodicità annuale: a) se il cliente è persona fisica euro
  34,20; b) se il cliente è soggetto diverso da persona fisica» «euro 118,00»
  (D.L. 38/2026 replaced «euro 100,00»); c. 4 communications on financial
  products «1 per mille annuo per il 2012, 1,5 per mille per l'anno 2013, 2 per
  mille a decorrere dall'anno 2014» on the market (or nominal/redemption) value,
  «non è dovuta per le comunicazioni ricevute ed emesse dai fondi pensione»,
  PEPP and health funds (crypto-assets: TU redditi art. 76 c. 1 i), D.Lgs.
  141/2026);
* art. 10: the `scaglioneArt10` brackets «per ogni esemplare»;
* art. 11: c. 1 a) books and registers «per ogni cento pagine o frazione di
  cento pagine euro 16,00»;
* artt. 12, 13, 15 c. 1, 15 c. 3, 16 cc. 1 a), 1 b), 2: «per ogni foglio euro
  16,00»; art. 14 «euro 16,00»; art. 15 c. 2 «per ciascun atto euro 24,00»,
  c. 4 «euro 54,00»;
* parte II: art. 17 «per ogni foglio euro 16,00»; art. 18 cc. 1, 2 «per ogni
  ricevuta / per ogni documento euro 16,00»; artt. 19–22 «per ogni foglio o
  esemplare euro 16,00»; art. 23 «per ogni foglio o esemplare euro 0,52»; art.
  24 c. 1 a) foreign bills «Nella stessa misura stabilita per le cambiali
  emesse nello Stato», modo 2: «Per le cambiali assoggettate all'imposta di
  bollo o a imposta a questa assimilabile da parte di stati esteri, l'imposta
  è ridotta alla metà», b) «0,1 per mille»; art. 25 «Nella stessa misura degli
  atti similari compiuti nello Stato»; art. 26 «per ogni esemplare euro
  16,00»; art. 27 a) «per ogni esemplare … euro 16,00», b) «per ogni cento
  pagine o frazione … euro 16,00». -/
def misuraVoce : VoceBollo → MisuraBollo
  | .I_1_1 => .perFoglio (euro 16)
  | .I_1_2_a => .fissa (euro 230)
  | .I_1_2_b => .fissa (euro 300)
  | .I_1_2_c => .fissa (euro 155)
  | .I_1_2_d => .fissa (euro 225)
  | .I_1_2_e => .fissa (euro 125)
  | .I_1_2_f => .fissa (euro 195)
  | .I_1_3_a => .fissa (euro 156)
  | .I_1_3_b => .fissa (euro 30)
  | .I_1_3_c => .fissa (euro 15)
  | .I_1_3_d => .fissa (euro 45)
  | .I_1_4_a => .fissa 1750
  | .I_1_4_b => .fissa (euro 59)
  | .I_1_4_c => .fissa (euro 65)
  | .I_1_5_a => .fissa (euro 48)
  | .I_1_5_b | .I_1_5_d | .I_1_5_e => .fissa (euro 16)
  | .I_1_5_c => .fissa (euro 80)
  | .I_2_1 => .perFoglio (euro 16)
  | .I_2_nota3 | .I_2_nota4 => .fissa (euro 16)
  | .I_3_1 | .I_3_3 => .perFoglio (euro 16)
  | .I_3_2 => .fissa (euro 16)
  | .I_3_4 => .fissa (euro 59)
  | .I_3_5_a => .fissa (euro 108)
  | .I_3_5_b => .fissa (euro 15)
  | .I_4_1 | .I_4_5 | .I_4_6 => .perFoglio (euro 16)
  | .I_4_2 => .fissa (euro 85)
  | .I_4_3 => .fissa (euro 28)
  | .I_4_4 => .fissa (euro 16)
  | .I_5_1_a => .proporzionale (12, 1000)
  | .I_5_1_b => .proporzionale (9, 1000)
  | .I_5_2 => .proporzionale (11, 1000)
  | .I_5_3 | .I_5_4 | .I_5_5 | .I_5_6 | .I_5_7_a | .I_5_7_b | .I_5_8 => .proporzionale (1, 10000)
  | .I_6_1 e | .I_7_1_b e | .I_8_1_b e => misuraCambiale e
  | .I_7_1_a => .millesimiPerEsemplare 258
  | .I_8_1_a => .proporzionale (6, 1000)
  | .I_8_2 => .proporzionale (4, 1000)
  | .I_9_1 | .I_9_2 => .perEsemplare (euro 2)
  | .I_9_3_a => .fissa 3420
  | .I_9_3_b dl38 => .fissa (if dl38 then euro 118 else euro 100)
  | .I_9_4 anno => .proporzionale (aliquotaArt9c4 anno)
  | .I_10_1 => .scaglioniArt10
  | .I_11_1_a => .perCentoPagine (euro 16)
  | .I_12_1 | .I_13_1 => .perFoglio (euro 16)
  | .I_14_1 => .fissa (euro 16)
  | .I_15_1 | .I_15_3 => .perFoglio (euro 16)
  | .I_15_2 => .fissa (euro 24)
  | .I_15_4 => .fissa (euro 54)
  | .I_16_1_a | .I_16_1_b | .I_16_2 => .perFoglio (euro 16)
  | .II_17_1 => .perFoglio (euro 16)
  | .II_18_1 | .II_18_2 => .fissa (euro 16)
  | .II_19_1 | .II_20_1 | .II_21_1 | .II_22_1 => .perFoglioOEsemplare (euro 16)
  | .II_23_1 => .perFoglioOEsemplare 52
  | .II_24_1_a e estero =>
      .proporzionale (if e then 9 else 12, if estero then 2000 else 1000)
  | .II_24_1_b => .proporzionale (1, 10000)
  | .II_25_1 v => misuraVoce v
  | .II_26_1 | .II_27_1_a => .perEsemplare (euro 16)
  | .II_27_1_b => .perCentoPagine (euro 16)

/-- Parte I (from the outset) or parte II (in case of use): TU art. 140. A
foreign act (parte II art. 25) is in parte II whatever its similar act. -/
def parteVoce : VoceBollo → ParteTariffa
  | .II_17_1 | .II_18_1 | .II_18_2 | .II_19_1 | .II_20_1 | .II_21_1 | .II_22_1 | .II_23_1
  | .II_24_1_a _ _ | .II_24_1_b | .II_25_1 _ | .II_26_1 | .II_27_1_a | .II_27_1_b => .parteII
  | _ => .parteI

/-- Bills and drafts for which TU art. 141 c. 4 sets the 0,50 euro minimum:
«le cambiali e i vaglia cambiari di cui, rispettivamente, all'articolo 5,
commi 1, lettere a) e b), e 2, della tariffa». -/
def cambialeOVagliaArt141 : VoceBollo → Bool
  | .I_5_1_a | .I_5_1_b | .I_5_2 => true
  | _ => false

/-- Amount of a measure on the facts. The art. 7 c. 1 a) amount (0,258 euro per
cheque) is multiplied by the copies and truncated to the cent: the tariff
gives no rounding for it. -/
def impostaMisura (f : FattiBollo) : MisuraBollo → Euro
  | .fissa i => i
  | .perEsemplare i => i * (f.esemplari : Int)
  | .perFoglio i => i * (f.fogli : Int)
  | .perFoglioOEsemplare i => i * (f.fogli : Int) * (f.esemplari : Int)
  | .perCentoPagine i => i * (((f.pagine + 99) / 100 : Nat) : Int)
  | .millesimiPerEsemplare m => m * (f.esemplari : Int) / 10
  | .proporzionale a => applica f.somma a
  | .scaglioniArt10 => scaglioneArt10 f.somma * (f.esemplari : Int)

/-- The duty on an item: the measure on the facts; proportional duties are
rounded to 0,10 euro and raised to the minimum of TU art. 141 cc. 3–4 (1 euro,
or 0,50 euro for art. 5 cc. 1 a), b) and 2); art. 9 c. 2 applies only «quando
la somma supera euro 77,47». -/
def impostaVoce (v : VoceBollo) (f : FattiBollo := {}) : Euro :=
  match v, misuraVoce v with
  | .I_9_2, _ => if f.somma > 7747 then impostaMisura f (misuraVoce v) else 0
  | _, .proporzionale a => bolloProporzionale (applica f.somma a) (cambialeOVagliaArt141 v)
  | _, m => impostaMisura f m

/-- @fonte tu_registro all.3 tariffa.I.5.modo1
@fonte tu_registro all.3 tariffa.I.5.5.modo
@fonte tu_registro all.3 tariffa.I.11.modo2
The «Modo di pagamento» column, per item. Where a row of the column is empty
(art. 1 c. 3, art. 4 c. 4, art. 5 cc. 2–4, 6, 7, art. 9 cc. 3–4) the list is
empty: the tariff names no mode and TU art. 141 applies. Modes that depend on
the issuing office are in `modiVoceUfficio`. -/
def modiVoce : VoceBollo → List ModoTariffaBollo
  | .I_1_1 => [.contrassegno]
  | .I_1_2_a | .I_1_2_b | .I_1_2_c | .I_1_2_d | .I_1_2_e | .I_1_2_f => [.conTributiFormalita]
  | .I_1_3_a | .I_1_3_b | .I_1_3_c | .I_1_3_d => []
  | .I_1_4_a | .I_1_4_b | .I_1_4_c => [.virtuale]
  | .I_1_5_a | .I_1_5_b | .I_1_5_c | .I_1_5_d | .I_1_5_e => [.virtualeCamereCommercio]
  | .I_2_1 | .I_2_nota3 | .I_2_nota4 => [.contrassegno]
  | .I_3_1 | .I_3_2 => [.contrassegno]
  | .I_3_3 => [.contrassegno, .versamentoTUVersamenti]
  | .I_3_4 => [.versamentoTUVersamenti]
  | .I_3_5_a | .I_3_5_b => [.conTributiFormalita]
  | .I_4_1 | .I_4_5 | .I_4_6 => [.contrassegno]
  | .I_4_2 => [.conAltriTributiLiquidati]
  | .I_4_3 => [.virtuale, .dispPagamentoTelematica]
  | .I_4_4 => []
  | .I_5_1_a | .I_5_1_b | .I_5_5 | .I_5_8 => [.contrassegniCambiali, .contrassegno]
  | .I_5_2 | .I_5_3 | .I_5_4 | .I_5_6 | .I_5_7_a | .I_5_7_b => []
  | .I_6_1 _ | .I_7_1_a | .I_7_1_b _ | .I_8_1_b _ => [.contrassegno]
  | .I_8_1_a | .I_8_2 => [.versamentoTUVersamenti]
  | .I_9_1 | .I_9_2 => [.contrassegno]
  | .I_9_3_a | .I_9_3_b _ | .I_9_4 _ => []
  | .I_10_1 => [.contrassegno]
  | .I_11_1_a => [.contrassegno, .versamentoTUVersamenti]
  | .I_12_1 | .I_13_1 | .I_14_1 | .I_15_1 | .I_15_3 => [.contrassegno]
  | .I_15_2 => [.dispPagamentoTelematica]
  | .I_15_4 => [.versamentoTUVersamenti]
  | .I_16_1_a | .I_16_2 => [.contrassegno]
  | .I_16_1_b => [.versamentoTUVersamenti]
  | .II_24_1_a _ _ => [.versamentoTUVersamenti, .contrassegno]
  | .II_17_1 | .II_18_1 | .II_18_2 | .II_19_1 | .II_20_1 | .II_21_1 | .II_22_1 | .II_23_1
  | .II_24_1_b | .II_25_1 _ | .II_26_1 | .II_27_1_a | .II_27_1_b => [.versamentoTUVersamenti]

/-- Who issues or receives the act, for the modes that depend on it. -/
inductive UfficioBollo
  | agenziaEntrate | agenziaDogane | conservatoria | tesoroStato
  | motorizzazioneL870 | giudiceDiPace | altro
  deriving DecidableEq, Repr

/-- @fonte tu_registro all.3 tariffa.I.3.modo1
@fonte tu_registro all.3 tariffa.I.9.modo2
@fonte tu_registro all.3 tariffa.I.9.modo3
Office-dependent modes. Art. 3 modo 1: «per gli atti diretti agli uffici
dell'Agenzia delle entrate e dell'Agenzia delle dogane e dei monopoli
l'imposta può essere corrisposta in modo virtuale ovvero con le modalità di
cui all'articolo 3» TU versamenti; nota 3: for the L. 870/1986 tabella 3
operations «versamento sul conto corrente postale vincolato» of the
motorizzazione; art. 3 c. 3: TU versamenti «per le note presentate alle
conservatorie»; art. 4 modo 1: «per gli atti rilasciati dagli uffici
dell'Agenzia delle dogane … corrisposta agli uffici medesimi; per gli atti
rilasciati dagli uffici dell'Agenzia delle entrate … in modo virtuale ovvero»
TU versamenti; art. 9 modi 2–3: quittances on State payment orders «riscossa
in modo virtuale al momento dell'emissione», quittances of the dogane offices
«riscossa dagli uffici stessi». -/
def modiVoceUfficio (v : VoceBollo) (u : UfficioBollo) : List ModoTariffaBollo :=
  match v, u with
  | .I_3_1, .agenziaEntrate | .I_3_1, .agenziaDogane
  | .I_3_2, .agenziaEntrate | .I_3_2, .agenziaDogane => [.contrassegno, .virtuale, .versamentoTUVersamenti]
  | .I_3_1, .motorizzazioneL870 | .I_3_2, .motorizzazioneL870 => [.contoCorrentePostale]
  | .I_3_3, .conservatoria => [.contrassegno, .versamentoTUVersamenti]
  | .I_3_3, _ => [.contrassegno]
  | .I_4_1, .agenziaDogane => [.riscossaDagliUffici]
  | .I_4_1, .agenziaEntrate => [.contrassegno, .virtuale, .versamentoTUVersamenti]
  | .I_9_1, .tesoroStato => [.virtuale]
  | .I_9_1, .agenziaDogane => [.riscossaDagliUffici]
  | _, _ => modiVoce v

/-- When a duty is due. -/
inductive MomentoBollo
  | richiestaFormalita | trasmissioneOConsegnaSupporto | trasmissioneDichiarazioneSuccessione
  | richiestaCertificato | presentazioneAtto | registrazioneProvvedimento
  deriving DecidableEq, Repr

/-- @fonte tu_registro all.3 tariffa.I.1.nota2
@fonte tu_registro all.3 tariffa.I.1.nota3
@fonte tu_registro all.3 tariffa.I.1.nota4
@fonte tu_registro all.3 tariffa.I.3.4.nota1
@fonte tu_registro all.3 tariffa.I.4.nota3
@fonte tu_registro all.3 tariffa.I.4.nota4
@fonte tu_registro all.3 tariffa.I.15.2.nota1
@fonte tu_registro all.3 tariffa.I.15.4.nota1
Notes fixing when the duty is due: art. 1 nota 2 (c. 2) «all'atto della
richiesta di formalità, mediante versamento»; nota 3 (c. 4) «all'atto della
trasmissione per via telematica o della consegna del supporto informatico»;
nota 4 (c. 5) the same «dei documenti»; art. 3 c. 4 nota 1 «L'imposta di
importo forfetario è dovuta all'atto della richiesta di formalità»; art. 4
nota 3 (c. 2) «all'atto della trasmissione per via telematica della
dichiarazione unica di successione … per ogni certificato di successione da
trascrivere»; nota 4 (c. 3) «dovuta all'atto della richiesta ed è
comprensiva dell'imposta dovuta per la richiesta stessa» (see
`impostaRichiestaCatastale`); art. 15 c. 2 nota 1 «in misura forfetaria
all'atto della presentazione del ricorso, dell'opposizione e degli altri atti
difensivi»; c. 4 nota 1 «all'atto della registrazione del provvedimento». -/
def momentoVoce : VoceBollo → Option MomentoBollo
  | .I_1_2_a | .I_1_2_b | .I_1_2_c | .I_1_2_d | .I_1_2_e | .I_1_2_f | .I_3_4 => some .richiestaFormalita
  | .I_1_4_a | .I_1_4_b | .I_1_4_c | .I_1_5_a | .I_1_5_b | .I_1_5_c | .I_1_5_d | .I_1_5_e =>
      some .trasmissioneOConsegnaSupporto
  | .I_4_2 => some .trasmissioneDichiarazioneSuccessione
  | .I_4_3 => some .richiestaCertificato
  | .I_15_2 => some .presentazioneAtto
  | .I_15_4 => some .registrazioneProvvedimento
  | _ => none

/-- @fonte tu_registro all.3 tariffa.I.1.nota2
@fonte tu_registro all.3 tariffa.I.1.nota3
@fonte tu_registro all.3 tariffa.I.4.nota3
Items whose duty is due «in misura cumulativa» (art. 1 nota 2: c. 2; nota 3:
«anche in misura cumulativa», c. 4; art. 4 nota 3: c. 2): one sum covers the
act, its copies, notes, volture and registrations. -/
def cumulativaVoce : VoceBollo → Bool
  | .I_1_2_a | .I_1_2_b | .I_1_2_c | .I_1_2_d | .I_1_2_e | .I_1_2_f
  | .I_1_4_a | .I_1_4_b | .I_1_4_c | .I_4_2 => true
  | _ => false

/-- Art. 4 nota 4: the 28 euro of c. 3 include the duty on the request (which
would otherwise be a petition under art. 3 c. 1). -/
def impostaRichiestaCatastale : Euro := impostaVoce .I_4_3

/-! ## Parte I, art. 1 — notes -/

/-- @fonte tu_registro all.3 tariffa.I.1.nota1
@fonte tu_registro all.3 tariffa.I.4.nota1
Art. 1 nota 1 and art. 4 nota 1: «Per le copie dichiarate conformi,
l'imposta, salva specifica disposizione, è dovuta indipendentemente dal
trattamento previsto per l'originale»; art. 1 nota 1 adds: «L'imposta non è
dovuta per le copie, dichiarate conformi all'originale informatico, degli
assegni presentati al pagamento in forma elettronica per i quali è stato
attestato il mancato pagamento nonché della relativa documentazione» (D.M.
205/2014 art. 4 c. 3, Banca d'Italia reg. 22 March 2016 art. 15). Whether a
conforming copy pays; `originaleEsente` is deliberately unused. -/
def copiaConformeSoggetta (_originaleEsente copiaAssegnoElettronicoImpagato : Bool) : Bool :=
  !copiaAssegnoElettronicoImpagato

/-- @fonte tu_registro all.3 tariffa.I.1.2.nota1
@fonte tu_registro all.3 tariffa.I.1.2.nota2
Art. 1 c. 2 notes: «Quando la formalità ipotecaria e la voltura catastale
[nota 2: e l'acquisizione degli atti di cui al comma 4] vengono richieste
successivamente alla registrazione dell'atto al quale conseguono è dovuto
l'importo pari alla differenza tra l'imposta cumulativa e quanto corrisposto in
sede di registrazione.» -/
def bolloFormalitaSuccessiva (v : VoceBollo) (corrispostoInRegistrazione : Euro) : Euro :=
  max 0 (impostaVoce v - corrispostoInRegistrazione)

/-- Art. 1 c. 5 b): the 16 euro apply to patent, utility-model and design
applications «ove alla stessa risulti allegato uno o più dei seguenti
documenti: 1) lettera di incarico a consulente …; 2) richiesta di copia
autentica del verbale di deposito; 3) rilascio di copia autentica»; otherwise
the application is an «istanza diversa» (e)), also 16 euro. -/
def voceDomandaBrevetto (conAllegati : Bool) : VoceBollo := if conAllegati then .I_1_5_b else .I_1_5_e

/-! ## Art. 2 — scritture private -/

/-- What nota 1 and nota 5 to art. 2 include in the article. -/
inductive CompresoArt2
  /-- nota 1 a) «le fedi di deposito di merci nei magazzini generali» -/
  | fedeDeposito
  /-- nota 1 b) «gli ordini di estrazione totale o parziale di merci dai
  predetti magazzini e dai depositi franchi rilasciati a favore di terzi» -/
  | ordineEstrazione (aFavoreTerzi : Bool)
  /-- nota 5 «Dichiarazioni di conformità di cui all'articolo 76, commi 6 e
  7, del decreto legislativo 30 aprile 1992, n. 285» -/
  | dichiarazioneConformitaCdS
  deriving DecidableEq, Repr

/-- @fonte tu_registro all.3 tariffa.I.2.nota1
@fonte tu_registro all.3 tariffa.I.2.nota2
@fonte tu_registro all.3 tariffa.I.2.nota5
Art. 2 notes 1, 2, 5: «In questo articolo sono comprese: a) le fedi di
deposito …; b) gli ordini di estrazione … rilasciati a favore di terzi»; «2.
L'imposta è dovuta anche se la fede di deposito serve quale documento per
l'assolvimento dell'IVA» (`serveIva` is deliberately unused); «5.
Dichiarazioni di conformità di cui all'articolo 76, commi 6 e 7» of the codice
della strada. -/
def compresoArt2 (c : CompresoArt2) (_serveIva : Bool) : Bool :=
  match c with
  | .fedeDeposito | .dichiarazioneConformitaCdS => true
  | .ordineEstrazione terzi => terzi

/-- @fonte tu_registro all.3 tariffa.I.2.nota3
Art. 2 nota 3, with the insertion of L. 199/2025 art. 1 c. 145 (contracts
made from 20 November 2026, c. 146: day `decorrenza`): «Contratti relativi
alle operazioni e servizi bancari e finanziari e contratti di credito al
consumo, previsti dal titolo VI del decreto legislativo 1° settembre 1993, n.
385, esclusi i contratti di credito di importo inferiore a 200 euro, i
contratti di credito nei quali è escluso il pagamento di interessi o di altri
oneri e i contratti di credito a fronte dei quali il consumatore è tenuto a
corrispondere esclusivamente commissioni per un importo non significativo se
il rimborso deve avvenire entro tre mesi dall'utilizzo delle somme, e
contratti relativi ai servizi di investimento posti in essere dalle società di
intermediazione mobiliare (SIM), dalle società fiduciarie e dagli altri
intermediari finanziari, di cui al decreto legislativo 23 luglio 1996, n. 415,
per ogni contratto, indipendentemente dal numero degli esemplari o copie, euro
16,00». Returns whether a credit contract is excluded. -/
def esclusoDaNota3Art2 (decorrenza stipula : Giorno) (importo : Euro)
    (senzaInteressiNeOneri soloCommissioniNonSignificative rimborsoEntroTreMesi : Bool) : Bool :=
  decide (stipula ≥ decorrenza)
    && (decide (importo < euro 200) || senzaInteressiNeOneri
        || (soloCommissioniNonSignificative && rimborsoEntroTreMesi))

/-- @fonte tu_registro all.3 tariffa.I.2.nota3
The duty on a nota 3 contract: 16 euro per contract whatever the copies, 0 if
excluded. -/
def bolloContrattoBancario (decorrenza stipula : Giorno) (importo : Euro)
    (senzaInteressiNeOneri soloCommissioniNonSignificative rimborsoEntroTreMesi : Bool) (copie : Nat) : Euro :=
  if esclusoDaNota3Art2 decorrenza stipula importo senzaInteressiNeOneri
      soloCommissioniNonSignificative rimborsoEntroTreMesi
  then 0 else impostaVoce .I_2_nota3 { esemplari := copie }

/-! ## Art. 3 — istanze e note -/

/-- @fonte tu_registro all.3 tariffa.I.3.modo2
Art. 3 modo 2: «L'imposta dovuta per ciascuno dei tre esemplari delle schede,
comprese quelle sostitutive, redatte per l'iscrizione nel registro generale
dei testamenti è assolta mediante applicazione del contrassegno telematico sul
retro del modello; sull'esemplare destinato all'archivio notarile è applicato
anche il contrassegno telematico relativo al tributo dovuto sull'esemplare
destinato al registro generale dei testamenti.» Contrassegni on each copy. -/
inductive EsemplareSchedaTestamento | archivioNotarile | registroGenerale | terzo
  deriving DecidableEq, Repr

def contrassegniSuScheda : EsemplareSchedaTestamento → Nat
  | .archivioNotarile => 2
  | .registroGenerale => 0
  | .terzo => 1

/-- @fonte tu_registro all.3 tariffa.I.3.nota1
@fonte tu_registro all.3 tariffa.I.3.nota2
Art. 3 notes 1–2: «Per le domande di partecipazione a pubblici concorsi di
reclutamento di personale banditi dagli enti contro indicati o di assunzione in
servizio anche temporanea, anche con sottoscrizione autenticata, e per i
documenti da allegare alle domande stesse l'imposta non è dovuta»; «Non sono
soggette all'imposta le istanze concernenti rapporti di impiego prodotte dai
dipendenti degli uffici controindicati all'amministrazione competente». -/
def istanzaArt3Soggetta (concorsoOAssunzione istanzaRapportoImpiegoDipendente : Bool) : Bool :=
  !concorsoOAssunzione && !istanzaRapportoImpiegoDipendente

/-- @fonte tu_registro all.3 tariffa.I.3.nota3
Art. 3 nota 3: «Per le domande e i documenti relativi alle operazioni elencate
nella tabella 3 allegata alla legge 1° dicembre 1986, n. 870 l'imposta è pagata
mediante versamento sul conto corrente postale vincolato intestato alla
direzione generale della motorizzazione civile … per il successivo
accreditamento mensile, all'entrata del bilancio dello Stato.» -/
theorem motorizzazioneContoPostale :
    modiVoceUfficio .I_3_1 .motorizzazioneL870 = [.contoCorrentePostale] := rfl

/-- @fonte tu_registro all.3 tariffa.I.3.5.nota1
Art. 3 c. 5 nota 1: «L'imposta non si applica se in sede di registrazione
dell'atto è stata corrisposta l'imposta di cui all'articolo 1, comma 2.» -/
def bolloFormalitaArt3c5 (v : VoceBollo) (corrispostaArt1c2 : Bool) : Euro :=
  if corrispostaArt1c2 then 0 else impostaVoce v

/-! ## Art. 4 — atti delle amministrazioni -/

/-- Art. 4 nota 2 exemptions. -/
inductive EsenzioneArt4
  /-- a) duplicates when the originals are lost -/
  | a_duplicato
  /-- b) conforming copies of medical records -/
  | b_cartellaClinica
  /-- c) civil-status certificates and the corresponding self-certifications -/
  | c_statoCivile
  /-- d) reports of loss and their certifications -/
  | d_smarrimento
  /-- e) acts on upper secondary education -/
  | e_istruzioneSecondaria
  deriving DecidableEq, Repr

/-- @fonte tu_registro all.3 tariffa.I.4.nota2.a
@fonte tu_registro all.3 tariffa.I.4.nota2.b
@fonte tu_registro all.3 tariffa.I.4.nota2.c
@fonte tu_registro all.3 tariffa.I.4.nota2.d
@fonte tu_registro all.3 tariffa.I.4.nota2.e
Art. 4 nota 2: «Sono esenti dall'imposta: a) i duplicati di atti e documenti
rilasciati dalla pubblica amministrazione quando gli originali sono andati
smarriti o l'intestatario ne ha perduto il possesso; b) le copie delle
cartelle cliniche dichiarate conformi all'originale; c) i certificati, copie
ed estratti desunti esclusivamente dai registri dello Stato civile e le
corrispondenti dichiarazioni sostitutive; d) denunce di smarrimento e relative
certificazioni; e) atti e documenti relativi all'istruzione secondaria di 2°
grado.» The duty on an art. 4 c. 1 act. -/
def bolloAttoPA (esenzione : Option EsenzioneArt4) (f : FattiBollo) : Euro :=
  if esenzione.isSome then 0 else impostaVoce .I_4_1 f

/-! ## Art. 5 — cambiali -/

/-- @fonte tu_registro all.3 tariffa.I.5.modo1
@fonte tu_registro all.3 tariffa.I.5.5.modo
Art. 5 modo 1 (cc. 1, 5, 8): «Contrassegni emessi ai sensi dell'articolo 141
comma 1, lettera a), … aventi data di emissione non successiva a quella
riportata sulla cambiale, per un valore pari all'imposta dovuta.» -/
def contrassegnoCambialeRegolare (emissioneContrassegno dataCambiale : Giorno) (valore imposta : Euro) : Bool :=
  decide (emissioneContrassegno ≤ dataCambiale) && valore == imposta

/-- @fonte tu_registro all.3 tariffa.I.5.modo2
@fonte tu_registro all.3 tariffa.I.5.5.modo
Art. 5 modo 2: «Gli uffici dell'Agenzia delle entrate possono concedere alle
imprese che ne fanno domanda, di sottoporre al bollo mediante contrassegno
telematico, modelli propri stampati o litografati di cambiali e di qualsiasi
somma, purché detti modelli rechino l'indicazione dell'impresa emittente»; c.
5 modo 2: the same for agrarian bills of «banche e … altri enti
autorizzati», the models bearing their indication. -/
def modelliPropriAmmessi (domanda concessione indicazioneEmittente : Bool) : Bool :=
  domanda && concessione && indicazioneEmittente

/-- Writings on a bill other than the bill itself. -/
inductive AccessorioTitolo
  | girata | avallo | proroga | dichiarazioneCambiaria | quietanza | foglioAllungamento
  | protestoMancanzaFondi
  deriving DecidableEq, Repr

/-- @fonte tu_registro all.3 tariffa.I.5.nota1
@fonte tu_registro all.3 tariffa.I.6.nota1
@fonte tu_registro all.3 tariffa.I.7.nota1
@fonte tu_registro all.3 tariffa.I.8.1.nota1
@fonte tu_registro all.3 tariffa.I.10.nota1
No duty on what is written on the instrument: art. 5 nota 1 «Non è dovuta
altra imposta per le girate, gli avalli, le proroghe e le altre dichiarazioni
cambiarie, la quietanza apposta sul titolo e i fogli di allungamento»; art. 6
nota 1 «Come all'articolo 5»; art. 7 nota 1 «Non è dovuta l'imposta per le
girate e per la quietanza apposta sul titolo, né in caso di protesto per
mancanza di fondi»; art. 8 nota 1 «Non è dovuta l'imposta per le girate e per
la quietanza»; art. 10 nota 1 «Non è dovuta imposta per la quietanza». The
duty on an accessory writing (a proroga by new bill or in another form is
`bolloProroga`). -/
def bolloAccessorio (_a : AccessorioTitolo) : Euro := 0

/-- Form of the extension of a bill. -/
inductive FormaProroga | dichiarazioneCambiaria | nuovoTitolo | altraForma
  deriving DecidableEq, Repr

/-- @fonte tu_registro all.3 tariffa.I.5.nota3
@fonte tu_registro all.3 tariffa.I.6.nota1
Art. 5 nota 3 (and art. 6 nota 1): «La proroga se concessa mediante rilascio di
nuovo titolo cambiario è soggetta all'imposta propria della cambiale; se
concessa in forma diversa dalla dichiarazione cambiaria è soggetta
all'imposta prevista dall'articolo 2 della presente tariffa.» -/
def bolloProroga (forma : FormaProroga) (cambiale : VoceBollo) (f : FattiBollo) : Euro :=
  match forma with
  | .dichiarazioneCambiaria => 0
  | .nuovoTitolo => impostaVoce cambiale f
  | .altraForma => impostaVoce .I_2_1 f

/-- @fonte tu_registro all.3 tariffa.I.5.nota2
Art. 5 nota 2: «Resta fermo l'articolo 105 della legge cambiaria approvata con
regio decreto 14 dicembre 1933, n. 1699» (the legge cambiaria is R.D. n. 1669).
@parziale saving clause for an external provision (legge cambiaria art. 105) -/
def art105LeggeCambiariaFermo : Bool := true

/-- Purpose of an endorsement of an art. 5 c. 2 bank draft. -/
inductive FineGirataVaglia | riscontoBancaDItalia | incassoAltraBanca | altro
  deriving DecidableEq, Repr

/-- @fonte tu_registro all.3 tariffa.I.5.2.nota1
Art. 5 c. 2 nota 1: «I vaglia cambiari di cui al comma 2 possono essere girati
soltanto per il risconto alla Banca d'Italia o per l'incasso ad altre banche.
Nel caso di girata ad altro fine la cambiale si considera come irregolare di
bollo a tutti gli effetti e si applica la sanzione di cui all'articolo 52,
comma 3, del testo unico delle sanzioni tributarie». Whether the draft stays
regular. -/
def vagliaRegolare (girate : List FineGirataVaglia) : Bool :=
  girate.all (· != .altro)

/-- @fonte tu_registro all.3 tariffa.I.5.3.nota1
Art. 5 c. 3 nota 1: exporters «devono adoperare … moduli propri stampati o
litografati. I moduli completati nell'importo, nella data di emissione e di
scadenza e con la firma dell'emittente, devono essere presentati, prima
dell'accettazione ed entro trenta giorni dalla data di emissione, dagli
istituti di credito, agli uffici dell'Agenzia delle entrate o agli uffici
postali.» Cambiali-tratte on the buyer get the c. 3 rate «a condizione che in
esse sia fatta menzione delle accettazioni bancarie» and are exhibited with
the bills; «Si considerano non in regola con l'imposta di bollo le cambiali
assoggettate alla medesima imposta, quando siano servite per uso diverso da
quello della copertura dell'esportazione.» -/
def cambialeExportRegolare (moduloProprioCompleto : Bool) (emissione presentazione accettazione : Giorno)
    (usoCopertura : Bool) : Bool :=
  moduloProprioCompleto && decide (presentazione ≤ accettazione) && entro emissione 30 presentazione
    && usoCopertura

def trattaExportRidotta (menzioneAccettazione esibitaConCambiali usoCopertura : Bool) : Bool :=
  menzioneAccettazione && esibitaConCambiali && usoCopertura

/-- @fonte tu_registro all.3 tariffa.I.5.4.nota1
Art. 5 c. 4 nota 1: «Se le cambiali sono acquistate dall'impresa emittente o da
altra impresa con lo stesso titolare o contitolare o dall'istituto di credito
accettante o da imprese controllate, controllanti o collegate il bollo deve
essere integrato fino alla misura prevista al comma 1, lettera a). La stessa
disposizione si applica se l'indicazione dei proventi manca o non corrisponde
a quelli effettivamente pattuiti. Le cambiali possono essere girate
esclusivamente con clausola "senza garanzia" o equivalente.» The integration
due. -/
def integrazioneArt5c4 (acquistataDaCollegati proventiMancantiODifformi : Bool) (somma : Euro) : Euro :=
  if acquistataDaCollegati || proventiMancantiODifformi then
    impostaVoce .I_5_1_a { somma := somma } - impostaVoce .I_5_4 { somma := somma }
  else 0

def giraturaArt5c4Ammessa (clausolaSenzaGaranzia : Bool) : Bool := clausolaSenzaGaranzia

/-- @fonte tu_registro all.3 tariffa.I.5.7.nota1
Art. 5 c. 7 nota 1: «I titoli di cui al comma 7, lettera a), non sono soggetti
all'obbligo di integrazione dell'imposta di bollo, ancorché non formino oggetto
di assicurazione o di finanziamento, nell'ambito della legge 24 maggio 1977, n.
227, e sempreché attengano a operazioni di credito all'esportazione con
dilazione di pagamento superiore ai diciotto mesi. La disposizione di cui al
comma 7, lettera b), si applica anche agli effetti cambiari e ai titoli emessi
all'ordine del Mediocredito centrale.» -/
def integrazioneArt5c7aDovuta (assicuratoOFinanziato creditoExport : Bool) (dilazioneMesi : Nat) : Bool :=
  !assicuratoOFinanziato && !(creditoExport && dilazioneMesi > 18)

def art5c7bApplicabile (ordineIstitutoItalianoOPortatore ordineMediocredito : Bool) : Bool :=
  ordineIstitutoItalianoOPortatore || ordineMediocredito

/-! ## Art. 6 — delegazioni -/

/-- @fonte tu_registro all.3 tariffa.I.6.nota2
Art. 6 nota 2: «Le delegazioni non negoziabili sono soggette all'imposta fissa
di cui all'articolo 2 della presente tariffa.» -/
def voceDelegazione (negoziabile pagabileEstero : Bool) : VoceBollo :=
  if negoziabile then .I_6_1 pagabileEstero else .I_2_1

/-- @fonte tu_registro all.3 tariffa.I.6.nota3
Nota 3 to parte I art. 6, as replaced by D.Lgs. 192/2025 art. 18 c. 5 b): «Fermo
quanto previsto nell'articolo 5, comma 6, della tabella di cui al presente
allegato, all'imposta fissa di euro 16,00, da corrispondere mediante
contrassegno telematico, sono soggette le delegazioni di pagamento rilasciate
dalle regioni e da altri enti pubblici, a favore degli istituti di previdenza,
nonche' degli istituti di credito autorizzati a concedere mutui ai predetti
enti.» (The GU text read «dalle regioni, dalle province e dai comuni e altri
enti pubblici a favore della Cassa depositi e prestiti S.p.a., degli istituti di
previdenza …».) `art3L843`: a delegation under art. 3 L. 843/1978 (tabella
art. 5 c. 6). `none`: not a nota 3 delegation. -/
def bolloDelegazionePagamento (rilasciataDaRegioneOEntePubblico aFavoreIstitutoPrevidenzaOCredito
    art3L843 : Bool) : Option Euro :=
  if art3L843 then some 0
  else if rilasciataDaRegioneOEntePubblico && aFavoreIstitutoPrevidenzaOCredito then some (euro 16)
  else none

/-! ## Art. 7 — assegni bancari -/

/-- @fonte tu_registro all.3 tariffa.I.7.nota2
Art. 7 nota 2: «Non si considera postdatato l'assegno sul quale venga indicata
una data di emissione posteriore a quella effettiva, quando la postdatazione
sia giustificata dal periodo di tempo necessario per la consegna del titolo al
destinatario o da altra materiale impossibilità di presentazione e sempreché
la data non differisca di oltre quattro giorni da quella di emissione.» -/
def assegnoPostdatato (dataIndicata emissioneEffettiva : Giorno) (giustificata : Bool) : Bool :=
  decide (dataIndicata > emissioneEffettiva)
    && !(giustificata && decide (dataIndicata - emissioneEffettiva ≤ 4))

/-- The art. 7 item of a cheque: a) with the requisites of R.D. 1736/1933 art.
1 nn. 1), 2), 3), 5); b) «emessi senza l'osservanza di uno dei requisiti …
o con data diversa da quella di emissione». -/
def voceAssegno (requisiti : Bool) (dataIndicata emissioneEffettiva : Giorno) (giustificata pagabileEstero : Bool) :
    VoceBollo :=
  if requisiti && !assegnoPostdatato dataIndicata emissioneEffettiva giustificata
    && decide (dataIndicata ≥ emissioneEffettiva) then .I_7_1_a
  else .I_7_1_b pagabileEstero

/-- @fonte tu_registro all.3 tariffa.I.7.nota3
Art. 7 nota 3: «Per gli assegni tratti su banche estere l'imposta è dovuta
all'atto della loro negoziazione presso la banca che per prima li negozia.»
The day the duty is due: the first negotiation in Italy. -/
def momentoAssegnoEstero (negoziazioni : List Giorno) : Option Giorno := negoziazioni.head?

/-! ## Art. 8 — assegni circolari e vaglia della Banca d'Italia -/

/-- Round up to the whole euro. -/
def arrotondaEuroSuperiore (x : Euro) : Euro := (x + 99) / 100 * 100

/-- @fonte tu_registro all.3 tariffa.I.8.1.nota2
Art. 8 c. 1 nota 2: «L'imposta deve essere liquidata sull'ammontare
complessivo, arrotondato all'unità di euro superiore, degli assegni in
circolazione alla fine di ogni trimestre solare in base a denuncia trimestrale
da presentarsi al competente ufficio dell'Agenzia delle entrate entro trenta
giorni dalla scadenza di ciascun trimestre e versata nei dieci giorni
successivi. La denuncia deve essere corredata dalla relativa situazione
trimestrale dei conti.» The quarter's duty: the annual 6 per mille for a
quarter. -/
def bolloAssegniCircolariTrimestre (inCircolazione : Euro) : Euro :=
  applica (arrotondaEuroSuperiore inCircolazione) (6, 4000)

/-- The denuncia and payment deadlines from the end of the quarter. -/
def scadenzeArt8c1 (fineTrimestre : Giorno) : Giorno × Giorno := (fineTrimestre + 30, fineTrimestre + 40)

/-- @fonte tu_registro all.3 tariffa.I.8.1.nota3
Art. 8 c. 1 nota 3: «Per le banche aventi più succursali o sedi in diverse
province la denuncia deve presentarsi all'ufficio dell'Agenzia delle entrate
competente per territorio in cui si trova la sede principale.» Province of the
office (`provinciaSede`: the branch's own, for single-province banks). -/
def provinciaDenunciaArt8 (piuProvince : Bool) (provinciaSedePrincipale provinciaSede : Nat) : Nat :=
  if piuProvince then provinciaSedePrincipale else provinciaSede

/-- @fonte tu_registro all.3 tariffa.I.8.2.nota1
@fonte tu_registro all.3 tariffa.I.8.2.nota3
Art. 8 c. 2 nota 1: «L'imposta comprende quella di emissione e di quietanza.
L'imposta deve essere liquidata in base alla media delle situazioni decadali
dei vaglia cambiari di ciascun mese del trimestre solare cui si riferisce
l'applicazione dell'imposta»; nota 3: «Non sono soggetti a imposta i vaglia
cambiari emessi dalla Banca d'Italia per il servizio di tesoreria dello
Stato.» The quarter's duty on the decadal positions (excluding treasury
drafts): the annual 4 per mille for a quarter. -/
def bolloVagliaBancaDItaliaTrimestre (situazioniDecadali : List Euro) : Euro :=
  if situazioniDecadali.isEmpty then 0
  else applica (situazioniDecadali.foldl (· + ·) 0 / situazioniDecadali.length) (4, 4000)

/-- @fonte tu_registro all.3 tariffa.I.8.2.nota2
Art. 8 c. 2 nota 2: «L'importo delle rate trimestrali deve essere versato entro
il secondo mese successivo a quello di ciascun trimestre solare.» Month (1–12,
then 13–14 for the next year) by which the rate is paid. -/
def meseVersamentoVaglia (ultimoMeseTrimestre : Nat) : Nat := ultimoMeseTrimestre + 2

/-! ## Art. 9 — fatture, quietanze, estratti conto, comunicazioni -/

/-- @fonte tu_registro all.3 tariffa.I.9.1.nota1
@fonte tu_registro all.3 tariffa.I.10.nota2
Art. 9 nota 1: «Per le ricevute e le quietanze, contenute in un unico atto e
relative a più percipienti, l'imposta si applica per ciascun percipiente»;
art. 10 nota 2: «Per i documenti relativi a percipienti diversi, l'imposta si
applica con riferimento a ciascuno di essi.» -/
def bolloPerPercipiente (v : VoceBollo) (sommePercipienti : List Euro) : Euro :=
  sommePercipienti.foldl (fun acc s => acc + impostaVoce v { somma := s }) 0

/-- @fonte tu_registro all.3 tariffa.I.9.1.nota2.a
@fonte tu_registro all.3 tariffa.I.9.1.nota2.b
@fonte tu_registro all.3 tariffa.I.9.1.nota2.c
@fonte tu_registro all.3 tariffa.I.9.1.nota3
Art. 9 c. 1 notes 2–3: «L'imposta non è dovuta: a) quando la somma non supera
euro 77,47, a meno che si tratti di ricevute o quietanze rilasciate a saldo per
somma inferiore al debito originario, senza l'indicazione di questo o delle
precedenti quietanze, ovvero rilasciate per somma indeterminata; b) per la
quietanza o ricevuta apposta sui documenti già assoggettati all'imposta di
bollo o esenti; c) per le quietanze apposte sulle bollette di vendita dei
tabacchi, fiammiferi, valori postali e dei biglietti delle lotterie
nazionali»; «3. Sono esenti dall'imposta le ricevute relative al pagamento di
spese di condominio negli edifici.» Whether an art. 9 c. 1 document pays. -/
def quietanzaSoggetta (somma : Euro) (saldoInferioreSenzaIndicazione sommaIndeterminata
    appostaSuDocumentoBollatoOEsente bollettaTabacchiValoriLotterie speseCondominio : Bool) : Bool :=
  let a := decide (somma ≤ 7747) && !(saldoInferioreSenzaIndicazione || sommaIndeterminata)
  !(a || appostaSuDocumentoBollatoOEsente || bollettaTabacchiValoriLotterie || speseCondominio)

/-- @fonte tu_registro all.3 tariffa.I.9.2.nota1
Art. 9 c. 2 nota 1: «I documenti di cui al comma 2, relativi a rapporti tra
enti e imprese e i propri dipendenti o ausiliari e intermediari di commercio o
spedizionieri, non sono soggetti all'imposta.» -/
def bolloEstrattoComma2 (rapportoConDipendentiOAusiliari : Bool) (f : FattiBollo) : Euro :=
  if rapportoConDipendentiOAusiliari then 0 else impostaVoce .I_9_2 f

/-- D.L. 38/2026 art. 12 c. 2: the new amount of art. 9 c. 3 b) applies «agli
estratti conto e ai rendiconti emessi a decorrere dalla data di entrata in
vigore» of the decree (day `vigore`). -/
def importoArt9c3b (vigore emissione : Giorno) : Euro :=
  impostaVoce (.I_9_3_b (decide (emissione ≥ vigore)))

/-- @fonte tu_registro all.3 tariffa.I.9.3.nota1
Art. 9 c. 3 nota 1: «L'estratto conto o il rendiconto si considerano in ogni
caso inviati almeno una volta nel corso dell'anno anche quando non sussiste un
obbligo di invio o di redazione. Se gli estratti conto sono inviati
periodicamente nel corso dell'anno, l'imposta di bollo dovuta è rapportata al
periodo rendicontato. Se il cliente è persona fisica, l'imposta non è dovuta
quando il valore medio di giacenza risultante dagli estratti e dai libretti è
complessivamente non superiore a euro 5.000.» The duty for a statement
covering `giorni` of `giorniAnno` (a whole year when no statement is sent). -/
def bolloEstrattoConto (personaFisica dalDL38 : Bool) (giacenzaMedia : Euro) (giorni giorniAnno : Int) : Euro :=
  if personaFisica && decide (giacenzaMedia ≤ 500000) then 0
  else
    let annua := impostaVoce (if personaFisica then .I_9_3_a else .I_9_3_b dalDL38)
    if giorniAnno ≤ 0 then annua else annua * giorni / giorniAnno

/-- @fonte tu_registro all.3 tariffa.I.9.3.nota2
Art. 9 c. 3 nota 2, first period: the c. 3 duty «è sostitutiva di quella dovuta
per tutti gli atti e documenti formati o emessi ovvero ricevuti dalle banche,
nonché dagli uffici di Poste Italiane S.p.a. relativi a operazioni e rapporti
regolati mediante conto corrente, ovvero relativi al deposito di titoli,
indicati nell'articolo 2, nota 3, e negli articoli 7, comma 1, lettera a), 9,
commi 1 e 2, e 10.» Whether an item is absorbed. -/
def assorbitoDaArt9c3 (v : VoceBollo) (bancaOPoste rapportoContoODepositoTitoli : Bool) : Bool :=
  bancaOPoste && rapportoContoODepositoTitoli &&
    match v with
    | .I_2_nota3 | .I_7_1_a | .I_9_1 | .I_9_2 | .I_10_1 => true
    | _ => false

/-- @fonte tu_registro all.3 tariffa.I.9.3.nota2
@fonte tu_registro all.3 tariffa.I.9.4
Art. 9 c. 3 nota 2 on the c. 4 communications (as amended by D.Lgs. 141/2026,
crypto-assets of TU redditi art. 76 c. 1 i)): the communication on financial
products, «ivi compresi i buoni postali fruttiferi, anche non soggetti
all'obbligo di deposito, nonché quella relativa alle cripto-attività … si
considera, in ogni caso, inviata almeno una volta nel corso dell'anno … è
comunque dovuta una volta l'anno o alla chiusura del rapporto. Se le
comunicazioni sono inviate periodicamente nel corso dell'anno, l'imposta di
bollo dovuta è rapportata al periodo rendicontato.» «Limitatamente all'anno
2012, l'imposta è dovuta nella misura minima di euro 34,20 e nella misura
massima di euro 1.200. Per l'anno 2013, l'imposta è dovuta nella misura minima
di euro 34,20 e, se il cliente è soggetto diverso da persona fisica, nella
misura massima di euro 4.500. A decorrere dall'anno 2014, se il cliente è
soggetto diverso da persona fisica, l'imposta è dovuta nella misura massima di
euro 14.000.» The annual duty on the value, pro rata of the period reported.
The 1 euro minimum of TU art. 141 c. 4 is applied (`impostaVoce`); the
pension, PEPP and health funds are excluded by c. 4. -/
def bolloComunicazione (anno : Nat) (personaFisica fondoPensioneOSanitario : Bool) (valore : Euro)
    (giorni giorniAnno : Int) : Euro :=
  if fondoPensioneOSanitario then 0
  else
    let i := impostaVoce (.I_9_4 anno) { somma := valore }
    let annua :=
      if anno ≤ 2012 then min (max i 3420) 120000
      else if anno == 2013 then (if personaFisica then max i 3420 else min (max i 3420) 450000)
      else if personaFisica then i else min i 1400000
    if giorniAnno ≤ 0 then annua else annua * giorni / giorniAnno

/-- @fonte tu_registro all.3 tariffa.I.9.3.nota2
Art. 9 c. 3 nota 2 on postal savings bonds: «Sono comunque esenti i buoni
postali fruttiferi di valore di rimborso complessivamente non superiore a euro
5.000. Per i buoni postali fruttiferi emessi in forma cartacea prima del 1°
gennaio 2009, l'imposta è calcolata sul valore nominale del singolo titolo ed è
dovuta nella misura minima di euro 2,00, con esclusione della previsione di
esenzione di cui al precedente periodo. L'imposta gravante sui buoni postali
fruttiferi si rende comunque dovuta al momento del rimborso.» The duty on one
bond (for paper bonds) or on the holding (otherwise). -/
def bolloBuoniPostali (anno : Nat) (cartaceoAnte2009 : Bool) (valoreRimborsoComplessivo valoreNominale : Euro) : Euro :=
  if cartaceoAnte2009 then max 200 (applica valoreNominale (aliquotaArt9c4 anno))
  else if valoreRimborsoComplessivo ≤ 500000 then 0
  else applica valoreRimborsoComplessivo (aliquotaArt9c4 anno)

/-- @fonte tu_registro all.3 tariffa.I.9.3.nota2
Art. 9 c. 3 nota 2: «Non sono soggetti all'imposta gli estratti dei conti
correnti postali che presentino un saldo negativo per tre mesi consecutivi a
seguito dell'applicazione della predetta imposta e che siano chiusi
d'ufficio.» -/
def estrattoPostaleSoggetto (saldoNegativoTreMesiPerImposta chiusoDUfficio : Bool) : Bool :=
  !(saldoNegativoTreMesiPerImposta && chiusoDUfficio)

/-! ## Art. 11 — libri e registri -/

/-- @fonte tu_registro all.3 tariffa.I.11.nota1
@fonte tu_registro all.3 tariffa.I.11.nota2
Art. 11 nota 1: «Per pagina di repertori, libri e registri si intende una
facciata, qualunque sia il numero delle linee, e per quelli formati mediante
l'impiego di tabulati meccanografici ogni facciata utilizzabile»; nota 2: «Se
i libri di cui all'articolo 2214, primo comma, del codice civile sono tenuti
da soggetti diversi da quelli che assolvono in modo forfettario la tassa di
concessione governativa per la bollatura e la numerazione di libri e registri
a norma dell'allegato 4, della tariffa, articolo 16, del testo unico dei
tributi erariali minori …, l'imposta è maggiorata di euro 16,00.» The duty on
a book of `facciate` usable faces (the increase applies to each hundred-page
unit, as the imposta it raises). -/
def bolloLibro (facciate : Nat) (libro2214 tassaBollaturaForfettaria : Bool) : Euro :=
  let base := impostaVoce .I_11_1_a { pagine := facciate }
  if libro2214 && !tassaBollaturaForfettaria then 2 * base else base

/-- @fonte tu_registro all.3 tariffa.I.11.modo2
Art. 11 modo 2: for registers kept by mechanographic systems the duty may be
paid under TU versamenti art. 3; «in tal caso, gli estremi del versamento
devono essere riportati sull'ultima pagina di ciascun repertorio, libro o
registro.» -/
def versamentoRegistroRegolare (estremiSullUltimaPagina : Bool) : Bool := estremiSullUltimaPagina

/-- @fonte tu_registro all.3 tariffa.I.14.nota1
Art. 14 nota 1: «Sono esenti dall'imposta i certificati rilasciati da organi
dell'autorità giudiziaria relativi alla materia penale.» -/
def bolloCertificatoGiudiziario (materiaPenale : Bool) : Euro :=
  if materiaPenale then 0 else impostaVoce .I_14_1

/-! ## Art. 15 — atti giudiziari -/

/-- Court or proceeding for the per-proceeding duty of art. 15 c. 1 modo 2. -/
inductive ProcedimentoBollo
  | giudiceDiPace
  | tribunaleCognizione
  | tribunaleEsecuzioneImmobiliare
  | tribunaleAltro (valore : Euro)
  | corteAppello
  | cassazione
  | procedimentoSpeciale
  /-- modo 3: Consiglio di Stato and TAR -/
  | consiglioDiStatoOTar
  deriving DecidableEq, Repr

/-- @fonte tu_registro all.3 tariffa.I.15.modo2
@fonte tu_registro all.3 tariffa.I.15.modo2.a
@fonte tu_registro all.3 tariffa.I.15.modo2.b.1
@fonte tu_registro all.3 tariffa.I.15.modo2.b.2
@fonte tu_registro all.3 tariffa.I.15.modo2.b.3
@fonte tu_registro all.3 tariffa.I.15.modo2.c
@fonte tu_registro all.3 tariffa.I.15.modo2.d
@fonte tu_registro all.3 tariffa.I.15.modo2.e
@fonte tu_registro all.3 tariffa.I.15.modo3
Art. 15 c. 1 modo 2: «Gli atti compiuti dal giudice e dal cancelliere e i
provvedimenti originali del giudice nei procedimenti civili sono redatti su
carta libera, con esclusione delle sentenze e dei processi verbali di
conciliazione. L'imposta è corrisposta, per ogni procedimento, mediante
contrassegno telematico o mediante versamento su conto corrente postale …
nelle misure di seguito indicate: a) davanti al giudice di pace euro 46,48;
b) davanti al Tribunale: 1) per i procedimenti di cognizione euro 54,23; 2) per
i procedimenti di esecuzione immobiliare euro 123,95; 3) di altra natura,
limitatamente a quelli il cui valore supera euro 2.582,28, euro 61,97; c)
davanti alla Corte di appello euro 46,48; d) davanti alla Corte di cassazione:
euro 30,99; e) per i procedimenti speciali euro 30,99»; modo 3: for the
judge's and secretaries' acts, including the originals of decisions, «per ogni
procedimento dinanzi al Consiglio di Stato e al tribunale amministrativo
regionale nella misura di 92,96 euro, con le modalità di cui al punto 2». -/
def bolloPerProcedimento : ProcedimentoBollo → Euro
  | .giudiceDiPace => 4648
  | .tribunaleCognizione => 5423
  | .tribunaleEsecuzioneImmobiliare => 12395
  | .tribunaleAltro valore => if valore > 258228 then 6197 else 0
  | .corteAppello => 4648
  | .cassazione | .procedimentoSpeciale => 3099
  | .consiglioDiStatoOTar => 9296

def attoGiudiceSuCartaLibera (sentenzaOVerbaleConciliazione : Bool) : Bool := !sentenzaOVerbaleConciliazione

def modiPerProcedimento : List ModoTariffaBollo := [.contrassegno, .contoCorrentePostale]

/-- @fonte tu_registro all.3 tariffa.I.15.modo4
Art. 15 c. 1 modo 4: «Per gli originali delle sentenze e dei verbali di
conciliazione nei procedimenti giurisdizionali civili, l'imposta di bollo,
commisurata al numero dei fogli, è versata, contestualmente all'imposta di
registro, se dovuta, secondo le modalità previste dal decreto legislativo 9
luglio 1997, n. 237.» The duty and the mode. -/
def bolloSentenzaCivileOriginale (fogli : Nat) : Euro × ModoTariffaBollo :=
  (impostaVoce .I_15_1 { fogli := fogli }, .conImpostaRegistro)

/-- @fonte tu_registro all.3 tariffa.I.15.modo5
@fonte tu_registro all.3 tariffa.I.15.modo6
Art. 15 c. 1 modo 5: «Per le sentenze, i verbali di conciliazione e i decreti
ingiuntivi del giudice di pace l'imposta, se dovuta, è assolta mediante
contrassegno telematico»; modo 6: «Per le procure speciali alle liti apposte in
calce o a margine degli atti indicati nell'articolo 83, terzo comma, del
codice di procedura civile, e loro certificazioni, per procure conferite dai
creditori per l'intervento all'adunanza per il concordato preventivo (articolo
119 del codice della crisi d'impresa e dell'insolvenza …) quando sono scritte
sull'avviso di convocazione, l'imposta è assolta con contrassegno
telematico.» -/
def modiDecisioneGdPOProcura : List ModoTariffaBollo := [.contrassegno]

/-- @fonte tu_registro all.3 tariffa.I.15.nota1
Art. 15 nota 1: «L'imposta assolta per le procure speciali alle liti, apposta in
calce o a margine degli atti indicati nell'articolo 83, terzo comma, del codice
di procedura civile, comprende quella dovuta per la certificazione della
firma.» The extra duty on the certification. -/
def bolloCertificazioneFirmaProcura : Euro := 0

/-- Writings exempted by art. 15 nota 2. -/
inductive EsclusoArt15Nota2
  | copieDifeseGiudiceDiPace | copiePerGiudiceOCollegio | attiPubblicoMinistero
  deriving DecidableEq, Repr

/-- @fonte tu_registro all.3 tariffa.I.15.nota2
@fonte tu_registro all.3 tariffa.I.15.3.nota1
Art. 15 nota 2: «Non sono soggette a imposta: le copie delle difese, delle
memorie e delle note aggiunte nei giudizi innanzi ai giudici di pace, le copie
delle comparse, delle difese e degli altri atti e documenti esistenti nel
fascicolo di causa distribuite al giudice o ai componenti dei collegi
giudicanti; gli atti e i documenti prodotti dal pubblico ministero o compiuti
su sua richiesta»; c. 3 nota 1: «Non sono soggetti a imposta gli atti
d'intimazione ai testimoni nei procedimenti avanti ai giudici di pace, nonché
le copie degli atti consegnate ai testimoni.» -/
def bolloAttoGiudiziario (esclusione : Option EsclusoArt15Nota2) (f : FattiBollo) : Euro :=
  if esclusione.isSome then 0 else impostaVoce .I_15_1 f

def bolloIntimazioneTestimoni (giudiceDiPace copiaConsegnataAlTestimone : Bool) (f : FattiBollo) : Euro :=
  if giudiceDiPace || copiaConsegnataAlTestimone then 0 else impostaVoce .I_15_3 f

/-- @fonte tu_registro all.3 tariffa.I.15.nota4
Art. 15 nota 4: «La parte, che per prima si costituisce in giudizio, che
deposita in cancelleria o in segreteria il ricorso o il controricorso o che fa
istanza per l'assegnazione o la vendita dei beni pignorati, è tenuta al
pagamento dell'imposta nella misura e con le modalità stabilite nel presente
articolo.» -/
def tenutoAlBolloPerProcedimento (primaCostituitaODepositante istanzaAssegnazioneOVendita : Bool) : Bool :=
  primaCostituitaODepositante || istanzaAssegnazioneOVendita

/-- @fonte tu_registro all.3 tariffa.I.15.nota5
@fonte tu_registro all.3 tariffa.I.15.nota6
Art. 15 nota 5: «La parte applica sulla nota di iscrizione a ruolo di cui
all'articolo 165 del codice di procedura civile o, in mancanza, su un foglio di
carta contenente l'indicazione degli estremi della causa, i contrassegni e le
ricevute dei versamenti sui conti correnti postali»; nota 6: «Il cancelliere o
il segretario provvede ad annullare i contrassegni o le ricevute … mediante
timbro a inchiostro indelebile con datario e numerazione progressiva annuale,
annotandone gli estremi nel ruolo generale … Il foglio … deve essere allegato
a cura del cancelliere o del segretario nel fascicolo di ufficio.» -/
def contrassegniProcedimentoRegolari (suNotaIscrizioneOFoglioEstremi annullatiConTimbro
    estremiAnnotatiNelRuolo foglioAllegatoAlFascicolo : Bool) : Bool :=
  suNotaIscrizioneOFoglioEstremi && annullatiConTimbro && estremiAnnotatiNelRuolo && foglioAllegatoAlFascicolo

/-! @nonnormativo tu_registro all.3 tariffa.I.15.nota3 repealed by D.Lgs. 141/2026 art. 4 c. 1 fff) (GU text: «Restano ferme le disposizioni di cui all'art. 11 della legge 7 febbraio 1979, n. 59») -/

/-! ## Art. 16 — materia penale -/

/-- @fonte tu_registro all.3 tariffa.I.16.nota1
Art. 16 nota 1: «L'imposta relativa alle sentenze di non doversi procedere è a
carico del remittente della querela, viene iscritta nei registri di
cancelleria dell'autorità giudiziaria di primo grado ed è riscossa, insieme
alle spese processuali e alle pene pecuniarie se ve ne siano, nei modi
stabiliti per le tasse sugli atti giudiziari.» Who bears the duty on a c. 1 b)
judgment. -/
inductive DebitoreBolloPenale | condannato | remittenteQuerela | ricorrente
  deriving DecidableEq, Repr

def debitoreSentenzaPenale (nonDoversiProcederePerRemissione ricorsoRespinto : Bool) : DebitoreBolloPenale :=
  if nonDoversiProcederePerRemissione then .remittenteQuerela
  else if ricorsoRespinto then .ricorrente else .condannato

/-! ## Parte II -/

/-- @fonte tu_registro all.3 tariffa.II.17.nota1
Art. 17 nota 1: «Le disposizioni del comma 1 si applicano anche agli atti e
documenti uniti a corredo dei conti, se non sono soggetti a bollo fin
dall'origine.» The item of a document attached to an account. -/
def voceCorredoConto (soggettoDallOrigine : Option VoceBollo) : VoceBollo :=
  soggettoDallOrigine.getD .II_17_1

/-- @fonte tu_registro all.3 tariffa.II.19.nota1
Art. 19 nota 1: «L'imposta è dovuta sin dall'origine se per gli atti e
documenti è richiesta dal codice civile a pena di nullità la forma scritta o
se hanno per oggetto locazioni di immobili soggetti a registrazione in termine
fisso, cessioni di aziende o costituzione di diritti di godimento reali o
personali sulle stesse.» -/
def parteArt19 (formaScrittaAdSubstantiam locazioneTermineFisso cessioneOGodimentoAzienda : Bool) : ParteTariffa :=
  if formaScrittaAdSubstantiam || locazioneTermineFisso || cessioneOGodimentoAzienda then .parteI else .parteII

/-- @fonte tu_registro all.3 tariffa.II.20.nota1
@fonte tu_registro all.3 tariffa.II.20.nota2
Art. 20 nota 1: «I documenti di cui contro sono soggetti all'imposta in caso
d'uso a condizione che presso il competente ufficio dell'Agenzia delle entrate
sia depositato il certificato attestante le qualifiche rispettive, a meno che
esse non risultino ai fini dell'imposta sul valore aggiunto»; nota 2: «Le
qualifiche debbono risultare dall'intestazione degli atti.» Whether the
case-of-use regime applies (otherwise the general rules: art. 9). -/
def casoDUsoArt20 (certificatoDepositato qualificheRisultantiIva qualificheInIntestazione : Bool) : Bool :=
  (certificatoDepositato || qualificheRisultantiIva) && qualificheInIntestazione

/-- @fonte tu_registro all.3 tariffa.II.25.nota1
Art. 25 nota 1: «Quando l'imposta è commisurata al valore dell'atto o
documento indicato in moneta estera, la liquidazione dell'imposta si fa
secondo il cambio ufficiale vigente alla data di presentazione per la
registrazione.» The value in euro cents from the foreign amount and the
official rate (euro cents per unit) on that day. -/
def valoreInEuroArt25 (importoValuta : Int) (cambioAllaPresentazione : Aliquota) : Euro :=
  applica importoValuta cambioAllaPresentazione

/-! ## Content checks -/

/-- A notarial deed of three sheets: 48 euro (art. 1 c. 1). -/
theorem attoNotarileTreFogli : impostaVoce .I_1_1 { fogli := 3 } = euro 48 := by decide

/-- A telematic sale of a house: 230 euro, cumulative, due at the formality
request (art. 1 c. 2 a), nota 2). -/
theorem compravenditaTelematica :
    impostaVoce .I_1_2_a = euro 230 ∧ cumulativaVoce .I_1_2_a = true
    ∧ momentoVoce .I_1_2_a = some .richiestaFormalita := by decide

/-- A bill of 1.000 euro payable in Italy: 12 euro; of 30 euro: 0,36 → 0,40
(rounding) → 0,50 (minimum of TU art. 141 c. 4). -/
theorem cambiali :
    impostaVoce .I_5_1_a { somma := euro 1000 } = euro 12
    ∧ impostaVoce .I_5_1_a { somma := euro 30 } = 50
    ∧ impostaVoce .I_5_3 { somma := euro 1000 } = euro 1 := by decide

/-- A receipt of 100 euro: 2 euro; of 50 euro: not due; a statement (c. 2) of
50 euro: not due. -/
theorem quietanze :
    quietanzaSoggetta (euro 100) false false false false false = true
    ∧ quietanzaSoggetta (euro 50) false false false false false = false
    ∧ impostaVoce .I_9_1 = euro 2 ∧ impostaVoce .I_9_2 { somma := euro 50 } = 0 := by decide

/-- Bank statements: 34,20 euro for a natural person with more than 5.000 euro
average balance, none below; 118 euro for a company after D.L. 38/2026, 100
before. -/
theorem estrattiConto :
    bolloEstrattoConto true false (euro 6000) 365 365 = 3420
    ∧ bolloEstrattoConto true false (euro 4000) 365 365 = 0
    ∧ bolloEstrattoConto false true 0 365 365 = euro 118
    ∧ importoArt9c3b 100 99 = euro 100 ∧ importoArt9c3b 100 100 = euro 118 := by decide

/-- 2 per mille on 100.000 euro of financial products: 200 euro; a company with
10 million: capped at 14.000 euro. -/
theorem comunicazioni :
    bolloComunicazione 2026 true false (euro 100000) 365 365 = euro 200
    ∧ bolloComunicazione 2026 false false (euro 10000000) 365 365 = euro 14000 := by decide

/-- Art. 10 brackets. -/
theorem ricevuteBancarie :
    impostaVoce .I_10_1 { somma := euro 100 } = 200 ∧ impostaVoce .I_10_1 { somma := euro 200 } = 258
    ∧ impostaVoce .I_10_1 { somma := euro 500 } = 465 ∧ impostaVoce .I_10_1 { somma := euro 600 } = 680 := by
  decide

/-- A book of 150 pages: 32 euro; 64 euro if it is an art. 2214 book of a
subject not paying the flat tassa di bollatura. -/
theorem libri : bolloLibro 150 false false = euro 32 ∧ bolloLibro 150 true false = euro 64 := by decide

/-- A telematic petition of 10 sheets pays 16 euro (art. 3 nota 4). -/
theorem istanzaTelematica : impostaVoce .I_3_2 { fogli := 10 } = euro 16 := by decide

/-- A cadastral certificate costs 28 euro, request included (art. 4 nota 4). -/
theorem certificatoCatastale : impostaRichiestaCatastale = euro 28 := by decide

/-- Per-proceeding duty before the Tribunale: 54,23 euro; a small «altra
natura» proceeding (2.000 euro): none. -/
theorem procedimenti :
    bolloPerProcedimento .tribunaleCognizione = 5423 ∧ bolloPerProcedimento (.tribunaleAltro (euro 2000)) = 0 := by
  decide

/-- A foreign bill already taxed abroad: half of 12 per mille. -/
theorem cambialeEstera : impostaVoce (.II_24_1_a false true) { somma := euro 1000 } = euro 6 := by decide

/-- A foreign private writing of two sheets, as the Italian one (art. 25):
32 euro, in case of use. -/
theorem attoEstero :
    impostaVoce (.II_25_1 .I_2_1) { fogli := 2 } = euro 32 ∧ parteVoce (.II_25_1 .I_2_1) = .parteII := by decide

/-- A banking contract in three copies: 16 euro; a credit contract of 150
euro made after 20 November 2026: excluded. -/
theorem contrattiBancari :
    bolloContrattoBancario 0 (-1) (euro 1000) false false false 3 = euro 16
    ∧ bolloContrattoBancario 0 1 (euro 150) false false false 1 = 0 := by decide

/-- A cheque with a date three days later, justified: not postdated. -/
theorem assegno : assegnoPostdatato 13 10 true = false ∧ assegnoPostdatato 15 10 true = true := by decide

end LeanLeggi.Codice.Registro.Allegati
