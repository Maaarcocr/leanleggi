import LeanLeggi.Codice.Iva.Art169_171
/-!
# TU IVA (D.Lgs. 10/2026), artt. 86–171: anomalies stated as theorems

Each theorem is proved over the encodings of `Codice/Iva/Art*` (namespace
`ParteB`) and quotes the provisions it confronts. They come from the leads of
`ANOMALIE.md` and from the review of artt. 86–171.
-/
namespace LeanLeggi.Codice.Iva.AnomalieB
open LeanLeggi.Codice LeanLeggi.Codice.Iva.ParteB

/-! ## Art. 169 c. 1 hh) vs art. 114 c. 2 a): the 10 % margin -/

/-- Facts of a taxpayer whose operations carry an average rate of 20 % and whose
purchases carry 21 % (rates in basis points). -/
def fattiAliquote2000_2100 : FattiRimborso :=
  { attivitaAliquoteInferiori := true, aliquotaMediaAcquisti := 2100, aliquotaMediaOperazioni := 2000,
    operazioniNonImponibili := 0, totaleOperazioni := 0, impostaBeniAmmortizzabili := 0,
    prevalentiFuoriCampo := false, condizioniArt64c3 := false }

/-- Art. 114 c. 2 a): «Il rimborso spetta se l'aliquota mediamente applicata
su tutti gli acquisti e su tutte le importazioni, supera quella mediamente
applicata su tutte le operazioni effettuate, maggiorata del 10 per cento».
Art. 169 c. 1 hh), the authentic interpretation of the same letter: «il
rimborso si intende spettante quando l'aliquota mediamente applicata sulle
operazioni … e' inferiore a quella mediamente applicata sugli acquisti …».
With 20 % on operations and 21 % on purchases, the first denies the refund
(21 ≤ 22) and the second grants it: the interpretation drops the margin. -/
theorem hh_contraddice_114c2a :
    casoA fattiAliquote2000_2100 = false ∧
    rimborsoAliquoteMedieHH fattiAliquote2000_2100.aliquotaMediaOperazioni
      fattiAliquote2000_2100.aliquotaMediaAcquisti = true := by decide

/-! ## Art. 169 c. 1 ii) vs art. 139 c. 1 b): «supporti integrativi» -/

/-- Art. 139 c. 1 b): «Per supporti integrativi si intendono i nastri, i dischi
… ceduti … unitamente ai libri per le scuole … e per le universita' … e ai
libri fruibili dai disabili visivi, a condizione che i beni unitamente ceduti
abbiano prezzo indistinto e che … non siano commercializzabili separatamente».
Art. 169 c. 1 ii): «si considerano supporti integrativi i nastri, i dischi …
ceduti, per un prezzo indistinto e in unica confezione, unitamente a giornali
quotidiani, libri e periodici, a condizione che il costo del supporto non sia
superiore ai tre quarti del predetto prezzo di vendita al pubblico».
A disc sold with a daily newspaper (single price, cost 50 % of the price) is a
supporto integrativo only under ii); one sold with a school book and costing
90 % of the price is one only under art. 139. -/
theorem ii_contraddice_139c1b :
    (supportoIntegrativo false true true = false ∧ supportoIntegrativoII true 500 1000 = true) ∧
    (supportoIntegrativo true true true = true ∧ supportoIntegrativoII true 900 1000 = false) := by
  decide

/-! ## Art. 162 c. 1 c) vs art. 159 c. 1: which threshold ends the franchise -/

/-- An EU-established natural person, admitted in Italy, whose Union volume in
the current year has reached 150,000 euro, 50,000 of them in Italy. -/
def fattiFranchigia : FattiAmmissioneItalia :=
  { personaFisica := true, volumeUEAnnoPrecedente := euro 80000, volumeItaliaAnnoPrecedente := euro 40000,
    sogliaArt232 := none, volumeUEAnnoCorrentePrimaNotifica := euro 150000,
    comunicatoAlloStatoStabilimento := true, identificatoEXSoloNelloStatoStabilimento := true,
    prevalentiFabbricatiTerreniMezziNuovi := false, partecipazioniRiconducibili := false,
    speseLavoroAnnoPrecedente := 0, prevalentementeVersoExDatori := false,
    inizioDopoPraticaObbligatoria := false, redditiLavoroDipendente := 0, rapportoCessato := false }

/-- Art. 159 c. 1 sets 85,000 euro for the volume «realizzato nel territorio
dello Stato» (b)) and 100,000 euro for the «volume d'affari nell'Unione
europea» (a), c)). Art. 162 c. 1 c) ends the regime «se e' superata la soglia
di 100.000 euro di volume d'affari dello Stato»: the Union amount is applied to
the national volume. With 150,000 euro of Union volume (50,000 in Italy) the
subject fails the art. 159 c. 1 c) condition, yet c. 1 c) of art. 162 does not
end the regime (the national volume is under 100,000); and a national volume of
90,000 euro, which would bar admission under c. 1 b), never triggers it. -/
theorem soglia162c_non_coerente_159 :
    condizioniAmmissioneItalia fattiFranchigia = false ∧
    cessazioneSogliaStatoSuperata (euro 50000) = false ∧
    condizioniAmmissioneItalia { fattiFranchigia with
      volumeUEAnnoCorrentePrimaNotifica := euro 90000, volumeItaliaAnnoPrecedente := euro 90000 } = false ∧
    cessazioneSogliaStatoSuperata (euro 90000) = false := by decide

/-! ## Art. 149 c. 2 (and 152 c. 4) vs art. 151 c. 3: «titolo XII» / «titolo II» -/

/-- Art. 149 c. 2: «I soggetti che si avvalgono del regime previsto dal
presente articolo sono dispensati dagli obblighi di cui al titolo XII; qualora
sia emessa fattura si applicano le disposizioni di cui agli articoli 72 e
seguenti». Art. 152 c. 4: «… sono dispensati dagli obblighi di cui al titolo
XII». Art. 151 c. 3: «I soggetti che si avvalgono del regime speciale previsto
dal presente articolo sono dispensati dagli obblighi di cui al titolo II;
qualora sia emessa fattura si applicano le disposizioni di cui agli articoli 72
e seguenti». Three parallel dispensations, worded alike, name different
titles of the TU. (The TU's title structure is not in the source data, so
which one is right cannot be checked here.) -/
theorem titoli_dispensa_divergono :
    titoloDispensaOSS = titoloDispensaArt152 ∧ titoloDispensaOSS ≠ titoloDispensaIOSS := by decide

/-! ## Art. 133 c. 5: the cessation clause reads inverted -/

/-- Art. 133 c. 5, first period: the exemption is for producers with «un
volume d'affari non superiore a 7.000 euro, costituito per almeno due terzi da
cessioni di prodotti di cui al comma 1». Third period: «Le disposizioni del
presente comma cessano comunque di avere applicazione a partire dall'anno
solare successivo a quello in cui e' stato superato il limite di 7.000 euro a
condizione che non sia superato il limite di un terzo delle cessioni di altri
beni». Read literally the cessation applies only when the one-third limit is
*not* exceeded: a producer exceeding both limits in 2026 is not caught by the
clause, while one exceeding only the 7,000 euro limit is; the first period
already excludes both for 2027. -/
theorem cessazione133c5_invertita :
    cessazioneEsoneroLetterale (some 2026) true = none ∧
    cessazioneEsoneroLetterale (some 2026) false = some 2027 ∧
    esoneroAgricolo ⟨euro 9000, euro 5000, false⟩ = false := by decide

/-! ## Art. 92 c. 7: «registrazioni di cui agli articoli 86, 88 e 95» -/

/-- Art. 92 c. 7: «La correzione di errori materiali o di calcolo nelle
registrazioni di cui agli articoli 86, 88 e 95 … deve essere fatta mediante
annotazione …». Art. 95 («Tenuta e conservazione dei registri e dei
documenti») prescribes no registration; the registers are those of artt. 86,
87 and 88 (the source, art. 26 c. 8 D.P.R. 633/1972, cites artt. 23, 24 and
25). The reference to art. 95 has no registration to point at, and art. 87 is
named only in the second sentence. -/
theorem art92c7_rinvia_a_95 :
    95 ∈ articoliRegistrazioniArt92c7 ∧ 95 ∉ articoliCheDisciplinanoRegistrazioni ∧
    87 ∉ articoliRegistrazioniArt92c7 := by decide

end LeanLeggi.Codice.Iva.AnomalieB
