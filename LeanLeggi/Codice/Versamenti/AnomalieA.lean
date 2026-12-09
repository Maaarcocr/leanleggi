import LeanLeggi.Codice.Versamenti.Art105_120
/-!
# TU versamenti e riscossione (D.Lgs. 33/2025): anomalies in artt. 1–120

Each theorem states, over the encodings of the article files, an
inconsistency of the consolidated text (Normattiva, vigenza 9 Dec 2026).
Where the anomaly is a wrong citation, the encodings record the citation as
written (a constant next to the comma's rule) and the theorem shows that it
does not match the provision it should point to.
-/
namespace LeanLeggi.Codice.Versamenti.AnomalieA
open LeanLeggi.Codice LeanLeggi.Codice.Versamenti

/-! ## Art. 15 cc. 1–2: two spending limits for lawyers' credits -/

/-- Art. 15 c. 2 as written: «e' autorizzata la spesa di 10 milioni di euro
annui a decorrere dall'anno 2016». -/
def spesaAutorizzataArt15c2 (anno : Nat) : Euro := if anno < 2016 then 0 else euro 10000000

/-- Art. 15 c. 1: «a decorrere dall'anno 2023, entro il limite di spesa
massimo di 40 milioni di euro annui»; art. 15 c. 2: «e' autorizzata la spesa
di 10 milioni di euro annui a decorrere dall'anno 2016». From 2023 the
c. 1 ceiling is four times the spending that c. 2 authorizes. -/
theorem art15_limite_vs_autorizzazione :
    ∀ anno, anno ≥ 2023 → limiteSpesaAvvocati anno = 4 * spesaAutorizzataArt15c2 anno := by
  intro anno h
  simp only [limiteSpesaAvvocati, spesaAutorizzataArt15c2, euro]
  have h1 : ¬ anno < 2016 := by omega
  have h2 : ¬ anno ≤ 2022 := by omega
  simp [h1, h2]

/-! ## Art. 33 c. 3 c)–d) vs art. 44 c. 1 c)–d): same computation, different references -/

/-- Subject of the TU imposte sui redditi articles cited (from the TU
headings: art. 11 «Determinazione dell'imposta», 12 «Detrazioni per carichi
di famiglia», 13 «Altre detrazioni», 20 «Imposizione sostitutiva dei redditi
di capitale di fonte estera», 21 «Indennita' di fine rapporto e di fine
servizio»). -/
inductive OggettoTUIR
  | aliquote | detrazioniFamiliari | altreDetrazioni | redditiCapitaleEsteri | indennitaFineRapporto | altro
  deriving DecidableEq, Repr

def oggettoTUIR : Nat → OggettoTUIR
  | 11 => .aliquote
  | 12 => .detrazioniFamiliari
  | 13 => .altreDetrazioni
  | 20 => .redditiCapitaleEsteri
  | 21 => .indennitaFineRapporto
  | _ => .altro

/-- Art. 33 c. 3 d): TFR withheld «con i criteri di cui all'articolo 21»;
art. 44 c. 1 d): the same TFR, paid by the State, «con i criteri di cui
all'articolo 20» of the same TU, which is the substitute tax on foreign
capital income. -/
theorem art44_tfr_rinvio_errato :
    oggettoTUIR rinvioTFR_33 = .indennitaFineRapporto ∧
    oggettoTUIR rinvioTFR_44 = .redditiCapitaleEsteri := by decide

/-- Art. 33 c. 3 c): arrears «effettuando le detrazioni previste negli
articoli 12 e 13»; art. 44 c. 1 c): «al netto delle deduzioni di cui agli
articoli 11 e 12, commi 1 e 2»: art. 11 sets the rates, not deductions. -/
theorem art44_arretrati_rinvio_errato :
    rinvioArretrati_33.map oggettoTUIR = [.detrazioniFamiliari, .altreDetrazioni] ∧
    rinvioArretrati_44.map oggettoTUIR = [.aliquote, .detrazioniFamiliari] := by decide

/-! ## Art. 43 cc. 3–4: «articolo 44, comma 4» -/

/-- Art. 43 cc. 3 and 4 exclude contributions «ai fini dell'applicazione
delle disposizioni di cui al comma 2 e all'articolo 44, comma 4». Art. 44
c. 4 is the rule on insufficient cash («Nel caso in cui la ritenuta … non
trovi capienza»); it is art. 44 c. 5 that makes the State apply the
withholdings «di cui agli articoli 34, 38, 39, 43 e 48». -/
theorem art43_rinvio_comma_errato :
    rinvioArt43c3c4 = (44, 4) ∧ articoliApplicatiDalloStato.contains 43 = true ∧
    rinvioArt43c3c4 ≠ (44, 5) := by decide

/-! ## Art. 49 c. 1 vs c. 5: nine tenths or 100 % -/

/-- Art. 49 c. 1: the banks' advance is «un importo pari ai nove decimi delle
ritenute complessivamente versate per il periodo di imposta precedente»,
paid «in parti uguali» on two dates (c. 2); c. 5: «Il versamento in acconto
e' fissato al 50 per cento per ciascuna delle due scadenze». Read as 50 % of
the base for each date, c. 5 gives 100 % in total, c. 1 90 %. (If c. 5 means
50 % of the advance, it only restates c. 2.) -/
theorem art49_acconto_incoerente :
    accontoBancheNoveDecimi (euro 1000) = euro 900 ∧
    rataAccontoBanche (euro 1000) + rataAccontoBanche (euro 1000) = euro 1000 := by decide

/-! ## Art. 57 c. 6 b): «requisiti di cui all'articolo 55, comma 1» -/

/-- Art. 57 c. 6: under the parent–subsidiary conditions of art. 56 c. 1 (a
company in an annex-I form, resident in another member state) the tax is not
applied if the depositary acquires «b) una certificazione delle competenti
autorita' fiscali dello Stato estero, che attesti la ricorrenza dei requisiti
di cui all'articolo 55, comma 1». Art. 55 c. 1 concerns «persone fisiche
residenti». No beneficiary can meet both: the certificate can never be
issued. -/
theorem art57c6_certificazione_impossibile (personaFisica residenteItalia formaAllegatoI residenteAltroStatoUE : Bool)
    (hForma : formaAllegatoI = true → personaFisica = false)
    (hRes : residenteAltroStatoUE = true → residenteItalia = false) :
    (requisitiArt55c1 personaFisica residenteItalia && formaAllegatoI && residenteAltroStatoUE) = false := by
  cases personaFisica <;> cases residenteItalia <;> cases formaAllegatoI <;> cases residenteAltroStatoUE <;>
    simp_all [requisitiArt55c1]

/-! ## Art. 65 c. 5: sanctions «previste dal comma 4» -/

/-- Art. 65 c. 5: «ferma restando l'applicazione delle sanzioni previste dal
comma 4 nei confronti degli intermediari medesimi»; art. 65 c. 4: «COMMA
ABROGATO DAL D.LGS. 5 AGOSTO 2026, N. 141». -/
theorem art65c5_rinvio_a_comma_abrogato :
    commiInVigoreArt65.contains rinvioSanzioniArt65c5 = false := by decide

/-! ## Art. 72 c. 7: no rule for the period at 31 December 2025 -/

/-- Art. 72 c. 7 adjusts the intermediaries' acconti for the periods in
progress «a) al 31 dicembre 2024», «b) al 31 dicembre 2026», «c) al 31
dicembre 2027 e al 31 dicembre 2028»: the period at 31 December 2025 is
skipped. -/
theorem art72c7_manca_2025 :
    (rettificaAccontoIntermediari 2024).isSome = true ∧
    rettificaAccontoIntermediari 2025 = none ∧ ignoraArt362c8_9 2025 = false ∧
    (rettificaAccontoIntermediari 2026).isSome = true := by decide

/-! ## Legge n. 244 del 2007: two dates -/

/-- Date of «legge … 2007, n. 244» as each provision cites it. -/
def dataCitataLegge244 : Nat → Option Data
  | 10 | 65 | 88 | 98 => some ⟨2007, 12, 27⟩  -- artt. 10 c. 2, 65 c. 5, 88 c. 1, 98 c. 1
  | 28 => some ⟨2007, 12, 24⟩                  -- art. 28 c. 1
  | _ => none

/-- Art. 28 c. 1 cites «legge ((24 dicembre 2007)), n. 244» (the date as
corrected); artt. 10 c. 2, 65 c. 5, 88 c. 1 and 98 c. 1 cite «legge 27
dicembre 2007, n. 244» for the same DM interest rate (art. 1 c. 150). The
same act is cited with two dates. -/
theorem legge244_date_diverse :
    dataCitataLegge244 28 ≠ dataCitataLegge244 10 ∧
    dataCitataLegge244 10 = dataCitataLegge244 65 ∧
    dataCitataLegge244 65 = dataCitataLegge244 88 ∧
    dataCitataLegge244 88 = dataCitataLegge244 98 := by decide

end LeanLeggi.Codice.Versamenti.AnomalieA
