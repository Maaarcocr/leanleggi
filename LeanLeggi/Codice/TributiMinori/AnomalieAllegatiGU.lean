import LeanLeggi.Codice.TributiMinori.Allegato1
import LeanLeggi.Codice.TributiMinori.Allegato3
import LeanLeggi.Codice.TributiMinori.Allegato5
import LeanLeggi.Codice.TributiMinori.AnomalieA
/-!
# TU tributi erariali minori: anomalies of the annexes printed as images

Allegato 1 (tabelle A–C), allegato 3 and allegato 5 (tabelle A–B) are
«Parte di provvedimento in formato grafico» in Normattiva; their text is
taken from the Gazzetta Ufficiale (S.O. n. 40/L to G.U. n. 279 of 28 November
2024), with the later amendments applied (see the annex files). Each theorem
states an oddity inside an annex or between an annex and the articles; the
docstrings quote both sides.
-/
namespace LeanLeggi.Codice.TributiMinori.AnomalieAllegatiGU
open LeanLeggi.Codice LeanLeggi.Codice.TributiMinori LeanLeggi.Codice.TributiMinori.Allegati

/-! ## Allegato 1 -/

/-- Tabella B art. 1: «Un quarto dell'imposta stabilita dall'art. 1 lettera
a) della tariffa di cui alla tabella A» (and art. 2: «Id.»); tabella A art. 1
A): «Soppresso dall'art. 13 D.Lgs. n. 47 del 2000 — 2,50». The reduced tax is
a fraction of a suppressed tax: taken at the printed 2,50 % it is 0,625 %,
while the item it divides bears no tax at all. (D.Lgs. 141/2026 rewrote the
reference, «tariffa allegato A)» → «tariffa di cui alla tabella A», and left
it pointing at the suppressed item.) -/
theorem B1_rinvia_a_voce_soppressa :
    (riferimentoB .b1).1 = .a1A ∧ (riferimentoB .b2).1 = .a1A ∧ soppressaA .a1A = true ∧
    impostaB1 100000 = 625 ∧
    aliquotaAllegato1 { voceA := some .a1A } = none := by decide

/-- Tabella B art. 1 lists at a reduced rate «Contratti di assicurazioni
sulla vita umana a garanzia della casa»; tabella C art. 11 exempts
«Assicurazione sulla vita di qualunque specie». Art. 1 c. 4 (exemption)
prevails over c. 3 (reduced tariff): a life policy of B.1 is always exempt,
and B.1 is dead text. -/
theorem B1_vita_esente_C11 :
    regimeArt1Allegato1 { ramo := .vita, contraenteCollegatoItalia := true } {}
      { voceB := some .b1, voceC := some .c11 } = .esente ∧
    aliquotaAllegato1 { voceB := some .b1 } = some ⟨250, 40000⟩ := by decide

/-- Tabella A art. 19 (L. 199/2025): «Assicurazioni dei rischi (compresi
quelli di cui agli artt. 4, 5, 6, 7, 15, 17 e 24) inerenti al veicolo o al
natante … anche nel caso in cui non siano assicurati con lo stesso contratto
dell'assicurazione obbligatoria» — 12,50; art. 5 («disgrazie accidentali»)
2,50; art. 24 («Assicurazioni assistenza») 10; art. 4 («responsabilita'
civile generale») 21,25. The same risk is taxed five times as much (accident
cover) or less (liability) according to whether it is linked to a vehicle,
even under a separate contract. -/
theorem A19_assorbe_rischi :
    aliquotaA .a5 = 250 ∧ aliquotaA .a24 = 1000 ∧ aliquotaA .a4 = 2125 ∧ aliquotaA .a19 = 1250 ∧
    impostaAllegato1 { ramo := .veicoliNaviAeromobili, immatricolatoInItalia := true } {}
      { voceA := some .a19 } 100000 = 5 * impostaAllegato1
        { ramo := .danniAltro, contraenteCollegatoItalia := true } {} { voceA := some .a5 } 100000 := by
  decide

/-- Every tabella A item but art. 24. -/
def tutteVociA : List VoceA :=
  [.a1A, .a1B, .a2A, .a2B, .a3A, .a3AFerrovia, .a3B, .a4, .a5, .a6, .a7A, .a7B, .a8A, .a8B, .a8C,
   .a8D, .a9, .a10A, .a10B, .a10C, .a11A, .a11B, .a12, .a13, .a14, .a15, .a16, .a17, .a18, .a19,
   .a20, .a21, .a22, .a23]

/-- Tabella A art. 24: «Assicurazioni assistenza — 10», with the column
«INDICAZIONE DEI CONTRATTI» and the column «Norme per la liquidazione
dell'imposta» empty, while every other article reads «L'imposta si liquida
con le norme stabilite dall'articolo 5 del testo unico» or «Id.». The item
names a branch but no contracts, and gives no liquidation rule. -/
theorem A24_senza_norme :
    tutteVociA.all liquidazioneArt5 = true ∧ liquidazioneArt5 .a24 = false := by decide

/-- Art. 1 c. 5: the 0,05 % rate for «le assicurazioni di cui all'articolo 2,
lettera A)» of tabella A «a eccezione dei prolungamenti di dette
assicurazioni rilasciati per concedere garanzia per giacenze a terra che non
superino la durata di sessanta giorni»; tabella A art. 2 A) includes only
«prolungamenti … per giacenze a terra che non superino la durata di 60
giorni». The inversion seen on the article alone
(`AnomalieA.giacenza_breve_esclusa_lunga_agevolata`: a short storage loses
the reduced rate, a long one keeps it) is resolved by the annex: a longer
extension is not in 2 A) at all and pays the residual art. 22 (21,25 %); a
short one pays the 2 A) rate (7,50 %); the main policy 0,05 %. -/
theorem giacenza_risolta_da_A2A :
    aliquotaAllegato1 { voceA := some .a2A, navigazioneMarittimaNaveItaliana := true } =
      some ⟨5, 10000⟩ ∧
    aliquotaAllegato1 { voceA := some .a2A, navigazioneMarittimaNaveItaliana := true,
                        prolungamentoGiacenza := some 30 } = some ⟨750, 10000⟩ ∧
    aliquotaAllegato1 { voceA := some .a2A, navigazioneMarittimaNaveItaliana := true,
                        prolungamentoGiacenza := some 90 } = some ⟨2125, 10000⟩ := by decide

/-! ## Allegato 3 -/

/-- The other reading of the brackets: lower bound included («2,5-5» starts
at 2.500 €). -/
def scaglioneLimiteInferiore (v : Euro) : Nat :=
  if v < 250000 then 0 else if v < 500000 then 1 else if v < 1000000 then 2
  else if v < 5000000 then 3 else if v < 10000000 then 4 else if v < 50000000 then 5
  else if v < 100000000 then 6 else 7

/-- Header of allegato 3: «Valore nozionale del contratto (in migliaia di
euro)» with columns «0-2,5», «2,5-5», «5-10», …, «500-1000», «Superiore a
1000»: each bound belongs to two columns. An option on shares with a
notional of exactly 2.500 € pays 0,125 € or 0,25 € per counterparty
according to the reading. -/
theorem scaglioni_sovrapposti :
    (importiAllegato3 .r2).getD (scaglioneAllegato3 250000) 0 = 12500 ∧
    (importiAllegato3 .r2).getD (scaglioneLimiteInferiore 250000) 0 = 25000 := by decide

/-- Row 2 names «Contratti futures, warrants, certificates, covered warrants e
contratti di opzione su azioni»; row 1 «Contratti futures, certificates,
covered warrants e contratti di opzione su rendimenti, misure o indici
relativi ad azioni» — without «warrants». A plain warrant on an index is in
no row of its own; cash-settled, it is a «qualsiasi altro titolo» of row 3:
on a notional of 1 million € it pays 100 € against 7,50 € for a covered
warrant on the same index. -/
theorem warrant_su_indice :
    rigaAllegato3 .warrant .rendimentiIndiciMisure = none ∧
    rigaAllegato3 .warrant .azioni = some .r2 ∧
    imposta43Allegato3 .altroTitoloContanti .rendimentiIndiciMisure true 100000000 false = 10000000 ∧
    imposta43Allegato3 .coveredWarrant .rendimentiIndiciMisure true 100000000 false = 750000 := by
  decide

/-! ## Allegato 5 -/

/-- The other reading of the note to tabella A n. 1: the special amount for
the certificate of the general income situation prevails over the exemption. -/
def tributoA1LetturaB (situazioneGenerale : Bool) (attestazione : Option OggettoAttestazione) : Euro :=
  if situazioneGenerale then 400 else tributoA1 false attestazione

/-- Tabella A n. 1, note: «Per i certificati richiesti dai privati per
comprovare la situazione generale reddituale e patrimoniale, ai fini della
legislazione sul lavoro … l'importo del diritto e' pari a 4,00 euro. Sono
esenti dal tributo le attestazioni relative … alla situazione reddituale».
The same document on a person's income for a labour-law file pays 4,00 € as
a «certificato» of the general income situation and nothing as an
«attestazione» of the income situation; the table does not say which
prevails. -/
theorem A1_reddituale_4_o_esente :
    tributoA1 true (some .situazioneReddituale) = 0 ∧
    tributoA1LetturaB true (some .situazioneReddituale) = 400 := by decide

/-- Tabella A n. 2: «Diritto per il rilascio di documentazione a seguito di
istanze di accesso all'Anagrafe Tributaria … nonche' negli altri casi
consentiti dalla legge» — 25,00; final paragraph: «E' esente dal tributo
speciale il rilascio della documentazione a seguito di istanze di accesso
documentale, di cui agli articoli 22 e seguenti della legge 7 agosto 1990, n.
241, e di accesso civico». An access to the Anagrafe tributaria under L.
241/1990 is a case «consentit[o] dalla legge» and an «accesso documentale»:
25 € or nothing (the encoding lets the exemption prevail). -/
theorem A2_accesso_documentale :
    importoTabellaA (.accessoAnagrafe false) = 2500 ∧
    importoTabellaA .accessoDocumentaleOCivico = 0 := by decide

/-- Tabella B C) 3: «Servizi eseguiti fuori orario o fuori circuito doganale
ai confini, nei porti e aeroporti» (its own, higher tariffs); art. 97 c. 1:
at border, port and airport veterinary offices «le tariffe previste dalla
tabella B … sono raddoppiate»; c. 2: «Per le prestazioni di cui al comma 1
rese fuori orario o fuori circuito doganale a richiesta dell'operatore … le
tariffe stesse sono ulteriormente raddoppiate». Being outside hours or
outside the customs area is both the condition of the C) 3 tariff and the
condition of the second doubling: every C) 3 service requested by the
operator costs four times the table. -/
theorem C3_fuori_orario_due_volte :
    indennitaTabellaB { minutiOperazione := 120, fuoriOrarioARichiesta := true } .sanitario =
      4 * indennitaC3 { minutiOperazione := 120 } .sanitario ∧
    indennitaC3 { minutiOperazione := 120 } .sanitario = 26 := by decide

end LeanLeggi.Codice.TributiMinori.AnomalieAllegatiGU
