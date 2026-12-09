import LeanLeggi.Codice.Registro.Allegato1Tabella
import LeanLeggi.Codice.Registro.Allegato2
import LeanLeggi.Codice.Registro.Allegato3
import LeanLeggi.Codice.Registro.Allegato4
/-!
# TU imposta di registro — anomalies of the allegati

Anomalies inside the annexes and between annexes and articles, stated as
theorems over the encodings. Each docstring quotes both sides.

Not statable over the encodings (listed only):
* allegato 3: the bollo tariff (parti I and II) is a graphic in the Normattiva
  export («SI RIMANDA TEMPORANEAMENTE AL PORTALE»); it is now encoded from the
  Gazzetta Ufficiale text, and its anomalies are in `AnomalieAllegatiGU.lean`;
* allegato 1, parte I art. 1, nota I c. 1 speaks of «case di abitazione non di
  lusso», while c. 1 of the article uses the cadastral categories («ad
  eccezione di quelle di categoria catastale A1, A8 e A9»);
* allegato 2, art. 1 note refers to the prima casa conditions «dalla tariffa,
  parte I, articolo 1, comma 1, secondo periodo» of allegato 1: the conditions
  are in nota I, and comma 1 is a rate table without periods;
* allegato 3 tabella art. 15 c. 5 exempts proceedings «innanzi al
  conciliatore», an office replaced by the giudice di pace;
* allegato 2 tabella 3.1.2 («per ogni nota visionata dall'ufficio, fino a un
  massimo di 1.000 note») does not say whether the cap limits the notes
  examined or the notes charged.
-/
namespace LeanLeggi.Codice.Registro.AnomalieAllegati
open LeanLeggi.Codice LeanLeggi.Codice.Registro LeanLeggi.Codice.Registro.Allegati

/-! ## Tabella acts in authenticated form: TU art. 7 vs tariffa parte I art. 12 -/

/-- TU art. 7 c. 1: the no-obligation rule «si applica agli atti indicati
nella medesima tabella, agli articoli 4, 5, 11 e 12, anche se autenticati o
redatti in forma pubblica».
Allegato 1, parte I art. 12: «euro 200,00» in termine fisso for «atti pubblici
e scritture private autenticate … aventi per oggetto gli atti previsti nella
stessa tabella, esclusi quelli di cui agli articoli 4, 5, 11, 13 e 14».
The lists differ (12 against 13 and 14). An authenticated sale of a car
(tabella art. 12): no obligation under art. 7, registration in termine fisso
under the tariff. An authenticated tabella art. 13 or 14 act: outside art. 7
(general rules) but also excluded from parte I art. 12. -/
theorem tabellaAutenticati_art7_vs_tariffaI12 :
    attoInTabellaVoce .t12 false .scritturaPrivataAutenticata = some (.nessuno, .fissa 20000)
    ∧ autenticatoTabellaInI_12 .t12 = true ∧ obbligoVoce .I_12 = .termineFisso
    ∧ attoInTabellaVoce .t13 false .attoPubblico = none
    ∧ autenticatoTabellaInI_12 .t13 = false
    ∧ attoInTabellaVoce .t14 false .attoPubblico = none
    ∧ autenticatoTabellaInI_12 .t14 = false := by decide

/-! ## Parte I art. 12: «procure di cui alla presente tariffa, parte II, articolo 6» -/

/-- Allegato 1, parte I art. 12: «Atti pubblici e scritture private
autenticate, escluse le procure di cui alla presente tariffa, parte II,
articolo 6 …». Parte II art. 6 is «Quietanze rilasciate mediante scritture
private non autenticate — 0,50 per cento»; the procure are parte II art. 7
(«Procure, deleghe e simili … euro 200,00»). The reference points to the wrong
article (a renumbering left over from the insertion of parte II art. 3). -/
theorem procure_rinvioParteII6 :
    misura? .II_6 = some (.proporzionale (5, 1000)) ∧ misura? .II_7 = some (.fissa 20000)
    ∧ misura? .II_6 ≠ misura? .II_7 := by decide

/-! ## Parte I art. 4 nota V: GEIE and «lettera a), numero 4)» -/

/-- Allegato 1, parte I art. 4 nota V: «Per gli atti propri dei gruppi europei
di interesse economico contemplati al comma 1, lettera a), numero 4), si
applicano le imposte ivi previste». Lettera a) n. 4) is the contribution of
pleasure craft («le stesse imposte di cui al successivo articolo 7»); the GEIE
acts are lettera g) («atti propri dei gruppi europei di interesse economico —
euro 200,00»), and nota VI calls them «di cui al comma 1, lettera g)». Read as
written, a GEIE act pays the art. 7 boat amounts (e.g. 5,055 euro for a ship)
instead of 200 euro. -/
theorem geie_notaV_vs_letteraG :
    misura? (voceGEIENotaV .nave) = some (.fissa 505500)
    ∧ misura? .I_4_g = some (.fissa 20000) := by decide

/-! ## Ipotecaria on parte I art. 1 transfers: allegato 1 vs allegato 2 -/

/-- Allegato 1, parte I art. 1 c. 3: the art. 1 acts «sono soggetti a ciascuna
delle imposte ipotecaria e catastale nella misura fissa di euro 50».
Allegato 2, art. 1: «Trascrizioni di atti e sentenze che importano
trasferimento di proprieta' di beni immobili … 2 per cento», with no
exception for those acts; only art. 3's note restates the 50 euro rule, and
only «per le trascrizioni di atti a titolo oneroso a favore degli enti
pubblici soggetti ad imposta proporzionale di registro di cui all'articolo 1».
On a 300,000 euro sale the two annexes give 50 and 6,000 euro. -/
theorem ipotecaria_all1_vs_all2 :
    connessiI_1 .ipotecaria = .fissa 5000
    ∧ importoMisura (euro 300000) (misuraIpotecaria (.t1 false false)) = euro 6000
    ∧ misuraIpotecaria (.t3 true) = .fissa 5000 := by decide

/-! ## Allegato 4 stops at 99 years -/

/-- TU art. 50 c. 2 c): life annuities are valued at «l'annualita' moltiplicata
per il coefficiente indicato nel prospetto di cui all'allegato 4 … applicabile
in relazione all'eta' della persona alla cui morte deve cessare» (every age);
the prospetto's last row is «da 93 a 99: 4». For a beneficiary of 100 or more
there is no coefficient, so neither the annuity nor the usufruct can be
valued. -/
theorem prospetto_oltre99 :
    coefficienteAllegato4 99 = some 4 ∧ coefficienteAllegato4 100 = none
    ∧ valoreUsufruttoRegistro (euro 100000) (25, 1000) (.vitalizia 100) = none
    ∧ valoreRenditaSuccessioneAll4 (euro 1000) (25, 1000) (.vitalizia 101) = none := by decide

/-! ## Parte II art. 3: no measure -/

/-- Allegato 1, parte II art. 3: «Locazioni e affitti di immobili, non formati
per atto pubblico o scrittura privata autenticata di durata non superiore a
trenta giorni complessivi nell'anno.» Every other entry of the tariff has an
«imposte dovute» column (a rate, an amount, or «le stesse imposte …»); this
one has none, so the tax due when it is used is not stated. -/
theorem locazioniBrevi_senzaMisura :
    voceLocazioneBreve false 20 = some .II_3 ∧ misura? .II_3 = none
    ∧ impostaRegistroVoce true false .II_3 (euro 1000) = 0 := ⟨rfl, rfl, rfl⟩

end LeanLeggi.Codice.Registro.AnomalieAllegati
