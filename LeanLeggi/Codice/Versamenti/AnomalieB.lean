import LeanLeggi.Codice.Versamenti.Art121_135
import LeanLeggi.Codice.Versamenti.Art223_243
/-!
# TU versamenti e riscossione, artt. 121–243: anomalies proved over the encodings

Each theorem states a defect of the text (a provision that can never apply,
two provisions that disagree, a reference that does not fit its target) as a
fact about the Lean encodings of the provisions involved.
-/
namespace LeanLeggi.Codice.Versamenti.AnomalieB
open LeanLeggi.Codice LeanLeggi.Codice.Versamenti.ParteB

/-! ## Art. 122 vs art. 125 -/

/-- Art. 122 c. 1: «le disposizioni di cui agli articoli 75, 76, 77, 79, 83,
86 … si applicano … anche alle entrate riscosse mediante ruolo a norma
dell'articolo 121»; art. 125 c. 1: «Le disposizioni previste dagli articoli
75, 76, 77, 83, 86, 113, 114, 115 e 116 si applicano alle sole imposte sui
redditi.» For any revenue other than income taxes the extension of art. 122
is void for five of the six articles it names. -/
theorem art122_vs_125 (e : Entrata) (h : e.impostaRedditi = false) (p : Bool) :
    ∀ n ∈ [75, 76, 77, 83, 86], applicabile ⟨n, none⟩ p e true = false := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;>
    simp [applicabile, limite125, soloImposteRedditi125, h]

/-- … but not for art. 79 (notice of refund, interest refunded by the
agent), which art. 125 does not list: the lead «the extension is void» holds
for artt. 75, 76, 77, 83, 86 only. -/
theorem art122_79_sopravvive (e : Entrata) :
    applicabile ⟨79, none⟩ false e true = true := by
  simp [applicabile, estensione122, articoliEstesi122, limite124, limite125,
    soloImposteRedditi125, limite126]

/-! ## Art. 144 c. 3-bis lettera b) -/

/-- Art. 144 c. 3-bis: the rule applies «anche al pagamento di importi fino
a 5.000 euro» when the payee owes «un ammontare complessivo pari almeno a
5.000 euro», and the payer pays «b) del beneficiario, nei limiti delle somme
eventualmente eccedenti l'ammontare del predetto debito». A payment of at
most 5,000 euro never exceeds a debt of at least 5,000 euro: lettera b)
always pays zero. -/
theorem art144_3bis_b_vuota (p : Pagamento144) (a b : Euro)
    (h : ripartizione3bis p = some (a, b)) : b = 0 :=
  lettera_b_3bis_vuota p a b h

/-! ## Art. 214 c. 6 vs cc. 2 b) and 10 b) -/

/-- Art. 214 c. 2 b) and c. 10 b) look, for quotas entrusted up to 2024, at
duties «posti in essere a decorrere dall'8 agosto 2024»; c. 6 (contestation
for the same quotas) at duties «posti in essere a decorrere dalla data di
entrata in vigore del presente decreto». Copied from d.lgs. 110/2024 (in
force 8 August 2024), «presente decreto» now names the TU, which applies
from 1 January 2027 (art. 243). For any such later date, a duty performed
on 8 August 2024 grounds accounting liability (c. 10 b)) but not the
contestation of c. 6. -/
theorem art214_c6_vs_c10 (vigore : DataCivile)
    (hv : vigore.num > (DataCivile.mk 2024 8 8).num) :
    adempimentoRilevante214_10 ⟨2024, 8, 8⟩ = true ∧
    adempimentoRilevante214_6 vigore ⟨2024, 8, 8⟩ = false := by
  constructor
  · decide
  · simp only [adempimentoRilevante214_6, decide_eq_false_iff_not]
    exact Int.not_le.mpr hv

/-- The same with the TU's own date (art. 243): a failure on 1 June 2025 on
a 2024 quota can be contested under c. 6 only if «entrata in vigore» is read
as 8 August 2024. -/
theorem art214_c6_vs_c10_2027 :
    adempimentoRilevante214_10 ⟨2025, 6, 1⟩ = true ∧
    adempimentoRilevante214_6 decorrenzaTU243 ⟨2025, 6, 1⟩ = false := by decide

/-! ## Art. 145 c. 5 vs art. 120 c. 3 -/

/-- Art. 145 c. 5: for debts up to 1,000 euro the 120-day stay applies
«salvo il caso in cui l'Agenzia delle entrate abbia notificato al debitore
la comunicazione di inidoneita' della documentazione ai sensi dell'articolo
120, comma 3». Who may trigger the exception. -/
def eccezioneInidoneita145 (mittente : Attore) (notificata : Bool) : Bool :=
  notificata && mittente == .agenziaEntrate

/-- Art. 120 c. 3: «L'ente creditore … comunica al debitore l'esito
dell'esame della dichiarazione». The sender of that communication is the
creditor of the roll. -/
def mittenteEsito120c3 (c : Creditore) : Attore :=
  if c == .agenziaFiscale then .agenziaEntrate else .enteCreditore

/-- For a roll of any creditor other than a tax agency (a comune, INPS, …)
the communication of art. 120 c. 3 is never sent by the Agenzia delle
entrate, so the exception of art. 145 c. 5 can never apply (the source, l.
228/2012 art. 1 c. 544, said «l'ente creditore»). -/
theorem art145_c5_eccezione_irraggiungibile (c : Creditore) (h : c ≠ .agenziaFiscale) :
    eccezioneInidoneita145 (mittenteEsito120c3 c) true = false := by
  cases c <;> simp_all [eccezioneInidoneita145, mittenteEsito120c3] <;> decide

/-! ## Art. 177 c. 1 c) vs art. 178 c. 3 -/

/-- A property worth 2,000,000 euro, not the debtor's only home. -/
def immobile178 : Immobile177 :=
  { unicoImmobile := false, lusso := false, categoriaA8oA9 := false, usoAbitativo := false,
    residenzaAnagraficaDebitore := false, beneEssenziale := false,
    valore180 := euroInteri 2000000, passivitaIpotecariePrioritarie := 0 }

/-- Art. 178 c. 3: «Se l'importo complessivo del credito … non supera il 5 per
cento del valore dell'immobile … l'agente della riscossione, prima di
procedere all'esecuzione, deve iscrivere ipoteca. Decorsi sei mesi
dall'iscrizione senza che il debito sia stato estinto, l'agente della
riscossione procede all'espropriazione.» Art. 177 c. 1 c): it «puo' procedere
all'espropriazione immobiliare se l'importo complessivo del credito per cui
procede supera 120.000 euro». A credit of 50,000 euro on a 2,000,000 euro
property: c. 3 orders the expropriation, art. 177 forbids it. -/
theorem art178_c3_vs_177 :
    ipotecaPreventivaObbligatoria178 (euroInteri 50000) immobile178.valore180 = true ∧
    espropriazioneDopoIpoteca178 ⟨2027, 1, 15⟩ false (DataCivile.mk 2027 9 1).num = true ∧
    espropriazioneImmobiliareAmmessa immobile178 (euroInteri 50000) (some ⟨2027, 1, 15⟩) false
      (DataCivile.mk 2027 9 1).num = false := by
  decide

/-! ## Art. 217 c. 5 vs c. 4 -/

/-- Art. 217 c. 5: for quotas «di cui al comma 4, lettera b)» the check runs
after the year «di inadempimento, revoca o decadenza dal beneficio, ovvero di
revoca della sospensione»; but art. 217 c. 4 b), unlike art. 216 c. 4 b),
does not list the suspension «per almeno diciotto mesi» among its cases. A
quota whose only feature is such a suspension is excluded under art. 216 but
not under art. 217, so the «revoca della sospensione» of art. 217 c. 5 has
nothing to apply to. -/
def quotaSospesa18Mesi : Quota := { affidamento := ⟨2025, 3, 1⟩, sospensioneDiciottoMesi := true }

theorem art217_c5_revoca_sospensione_senza_oggetto :
    esclusa216 quotaSospesa18Mesi = true ∧ esclusa217 false false none = false := by
  decide

end LeanLeggi.Codice.Versamenti.AnomalieB
