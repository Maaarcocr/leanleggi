import LeanLeggi.Codice.Registro.Art171_190
/-!
# TU imposta di registro, special provisions (artt. 191–203), repeals and
entry into force (artt. 204–205)
-/
namespace LeanLeggi.Codice.Registro
open LeanLeggi.Codice

/-! ## Art. 191 — Mediazione -/

/-- @fonte tu_registro 191 1
All acts of the mediation procedure are exempt from stamp duty and every
expense, tax or fee. -/
def esenteMediazione (attoDelProcedimento : Bool) : Bool := attoDelProcedimento

/-- @fonte tu_registro 191 2
The conciliation record and agreement are exempt from registration tax up to
100,000 euro; above, tax is due on the excess. Returns the taxable base. -/
def baseAccordoConciliazione (valore : Euro) : Euro := max 0 (valore - 10000000)

theorem mediazione : baseAccordoConciliazione 12000000 = 2000000 := by decide

/-! ## Art. 192 — Riorganizzazione tra enti -/

/-- @fonte tu_registro 192 1
Free transfers within reorganizations of entities belonging by law, regulation
or statute to the same political, trade-union, trade, religious, welfare or
cultural organization: registration, mortgage and cadastral taxes, if due, at
200 euro each; for public acts and authenticated deeds from 1 January 2014 and
unauthenticated deeds filed from that date. -/
def impostaRiorganizzazioneEnti (stessaStruttura gratuito dalGennaio2014 : Bool) (dovute : Nat) : Option Euro :=
  if stessaStruttura && gratuito && dalGennaio2014 then some (20000 * (min dovute 3 : Nat)) else none

/-! ## Art. 193 — Cooperative sociali -/

/-- @fonte tu_registro 193 1
Succession and gift transfers to social cooperatives: art. 89 applies. -/
def beneficiarioCooperativaSociale : Beneficiario89 := .enteFinalitaEsclusive

/-- @fonte tu_registro 193 2
Social cooperatives pay «un quarto» of cadastral and mortgage taxes on loans,
purchases or leases of immovables used for their social activity. -/
def ipoCatastaliCooperativaSociale (imposta : Euro) (immobileAttivitaSociale : Bool) : Euro :=
  if immobileAttivitaSociale then imposta / 4 else imposta

/-! ## Art. 194 — Vittime del terrorismo -/

/-- @fonte tu_registro 194 1
Victims of terrorism and massacres and their survivors (incl. adult children,
ascendants, siblings) party to proceedings arising from them are exempt from
the registration tax due as parties under art. 58 and from every other tax. -/
def esenteVittimaTerrorismo (vittimaOSuperstite parteInProcedimentoConnesso : Bool) : Bool :=
  vittimaOSuperstite && parteInProcedimentoConnesso

/-! ## Art. 195 — Scioglimento del matrimonio -/

/-- @fonte tu_registro 195 1
Acts of divorce, separation and proceedings (incl. enforcement and
precautionary) on the allowances of L. 898/1970 artt. 5–6 are exempt from
stamp, registration and every other tax. -/
def esenteProcedimentoFamiliare (divorzioSeparazioneOAssegni : Bool) : Bool := divorzioSeparazioneOAssegni

/-! ## Art. 196 — Donazioni ad aziende sanitarie -/

/-- @fonte tu_registro 196 1
Gifts of immovables to local health and hospital authorities for NHS purposes
are exempt from gift, mortgage and cadastral taxes. -/
def esenteDonazioneSanitaria (aziendaSanitaria immobileDestinatoSSN : Bool) : Bool :=
  aziendaSanitaria && immobileDestinatoSSN

/-! ## Art. 197 — Cinema -/

/-- @fonte tu_registro 197 1
The reliefs of L. 220/2016 art. 22 c. 1 remain in force for the acts they
cover.
@parziale saving clause for an external relief -/
def agevolazioneCinema (attoArt22 : Bool) (agevolazione : Euro → Euro) (imposta : Euro) : Euro :=
  if attoArt22 then agevolazione imposta else imposta

/-! ## Art. 198 — Sisma 1980–1981 -/

/-- Taxes covered by the earthquake exemptions. -/
inductive TributoEsentabile
  | bollo | registro | ipotecaria | catastale | concessioniGovernative
  | tasseIpotecarieCatastali | tributiSpecialiTabellaA | bolloCambiali
  deriving DecidableEq, Repr

/-- @fonte tu_registro 198 1
Applications, acts, measures and contracts implementing the reconstruction laws
for the November 1980 and February 1981 earthquakes are exempt from stamp,
registration, mortgage and cadastral taxes, government concession fees,
mortgage/cadastral service fees and the special charges of table A. -/
def esenteSisma (relativoRicostruzione : Bool) (t : TributoEsentabile) : Bool :=
  relativoRicostruzione && t != .bolloCambiali

/-- @fonte tu_registro 198 2
Stamp duty on bills and credit instruments is preserved. -/
theorem cambialiNonEsenti (b : Bool) : esenteSisma b .bolloCambiali = false := by simp [esenteSisma]

/-! ## Art. 199 — Campania, Basilicata, Puglia, Calabria -/

/-- @fonte tu_registro 199 1
Same exemptions for acts implementing D.Lgs. 76/1990 reconstruction laws. -/
def esenteSisma76 (relativoAttuazioneDlgs76 : Bool) (t : TributoEsentabile) : Bool :=
  esenteSisma relativoAttuazioneDlgs76 t

/-- @fonte tu_registro 199 2
Stamp duty on bills and credit instruments is preserved. -/
theorem cambialiNonEsenti76 (b : Bool) : esenteSisma76 b .bolloCambiali = false := by
  simp [esenteSisma76, esenteSisma]

/-- @fonte tu_registro 199 3
C. 1 also covers a) transfers, exchanges and assignments under the planning
tools of D.Lgs. 76/1990 art. 34 c. 3 and purchases under artt. 10 c. 8 and 13
c. 3; b) dissolution of co-ownerships, transfers of land in art. 39 areas and
all acts implementing that TU. -/
def relativoAttuazioneDlgs76 (art34c3 acquistiArtt10e13 scioglimentoComunioni suoliArt39 altroAttuativo : Bool) : Bool :=
  art34c3 || acquistiArtt10e13 || scioglimentoComunioni || suoliArt39 || altroAttuativo

/-- @fonte tu_registro 199 4
Successions of persons killed by those earthquakes are exempt from succession,
transcription and cadastral taxes and any fee; PRA formalities for inherited
vehicles from such persons are exempt from provincial transcription tax,
stamp duty and fees. -/
def esenteSuccessioneVittimaSisma (decedutoPerSisma : Bool) : Bool := decedutoPerSisma

/-- @fonte tu_registro 199 5
Notwithstanding TU redditi art. 97 c. 3 b), capital grants by State or regional
law to damaged businesses in the listed municipalities do not form business
income. Returns the taxable part of a grant. -/
def contributoImponibile (contributo : Euro) (impresaDanneggiataComuneElencato : Bool) : Euro :=
  if impresaDanneggiataComuneElencato then 0 else contributo

/-! ## Art. 200 — Senise 1986 -/

/-- @fonte tu_registro 200 1
Acts for rebuilding immovables and restoring activities destroyed by the 26
July 1986 landslide in Senise: same exemptions, bills' stamp duty preserved. -/
def esenteSenise (relativoRicostruzione : Bool) (attestazioneComunale : Bool) (t : TributoEsentabile) : Bool :=
  attestazioneComunale && esenteSisma relativoRicostruzione t

/-- @fonte tu_registro 200 2
A plain-paper declaration of the municipality attesting the title must be
produced. -/
theorem senzaAttestazione (b : Bool) (t : TributoEsentabile) : esenteSenise b false t = false := by
  simp [esenteSenise]

/-! ## Art. 201 — Sisma 2016 -/

/-- Condition of the deceased at the date of the 2016 earthquakes (c. 2). -/
inductive Condizione201
  /-- a) owner or holder of real rights in a municipality of D.L. 189/2016 annexes 1, 2, 2-bis -/
  | a_comuneAllegati
  /-- b) idem in Teramo, Rieti, Ascoli Piceno, Macerata, Fabriano, Spoleto, declared unfit -/
  | b_capoluoghiInagibile
  /-- c) other municipalities of the four regions, with sworn expert report of the causal link -/
  | c_altriComuniConPerizia (perizia : Bool)
  | nessuna
  deriving DecidableEq, Repr

/-- @fonte tu_registro 201 2
Exemptions only for successions of natural persons who at the date of the
events met condition a), b) or c). -/
def condizione201Soddisfatta : Condizione201 → Bool
  | .a_comuneAllegati | .b_capoluoghiInagibile => true
  | .c_altriComuniConPerizia p => p
  | .nessuna => false

/-- @fonte tu_registro 201 1
Save declaration duties, immovables demolished or declared unfit after the
earthquakes from 24 August 2016 in Abruzzo, Lazio, Marche, Umbria are not
subject to succession, mortgage, cadastral, registration or stamp taxes. -/
def immobileEsenteSisma2016 (demolitoOInagibile : Bool) (c : Condizione201) (giaRiparatoAllApertura : Bool) : Bool :=
  demolitoOInagibile && condizione201Soddisfatta c && !giaRiparatoAllApertura

/-- @fonte tu_registro 201 3
Not if at the opening of the succession the immovable was already repaired or
rebuilt, even partly. -/
theorem riparatoNonEsente (d : Bool) (c : Condizione201) : immobileEsenteSisma2016 d c true = false := by
  simp [immobileEsenteSisma2016]

/-- @fonte tu_registro 201 4
Refunds (without interest) of taxes paid on qualifying successions opened
before D.L. 189/2016 came into force, under Agenzia rules. -/
def rimborsoSisma2016 (versato : Euro) (aperturaAnteDL189 requisiti : Bool) : Euro × Euro :=
  if aperturaAnteDL189 && requisiti then (versato, 0) else (0, 0)   -- (rimborso, interessi)

/-! ## Art. 202 — Abruzzo 2009, Genova 2018 -/

/-- @fonte tu_registro 202 1
The reliefs of D.L. 39/2009 art. 3 c. 1 a) and D.L. 109/2018 art. 3 cc. 3–4
remain in force.
@parziale saving clause for external reliefs -/
inductive AgevolazioneRichiamata | a_abruzzo2009 | b_genova2018
  deriving DecidableEq, Repr

def agevolazioneFerma (_a : AgevolazioneRichiamata) (regolaEsterna : Euro → Euro) (imposta : Euro) : Euro :=
  regolaEsterna imposta

/-! ## Art. 203 — Interpretazione autentica -/

/-- @fonte tu_registro 203 1
Tabella allegato 1 art. 7 applies also to real-estate investment funds (TUF
art. 37, L. 86/1994 art. 14-bis). -/
def soggettoTabellaArt7 (soggettoOriginario fondoImmobiliare : Bool) : Bool :=
  soggettoOriginario || fondoImmobiliare

/-! ## Artt. 204–205 — Abrogazioni e decorrenza
@nonnormativo tu_registro 204 1 list of repealed provisions from the date of art. 205
@nonnormativo tu_registro 205 1 entry into force: the TU applies from 1 January 2027
-/

/-- @fonte tu_registro 204 2
Save otherwise provided and except repeal for incompatibility, references in
other norms to provisions expressly repealed by c. 1 are to the corresponding
provisions of this TU. Returns the provision a reference points to.
@parziale the correspondence table is per article and is an input -/
def rinvio (abrogate : List String) (corrispondenza : String → Option String) (riferimento : String) : String :=
  if abrogate.contains riferimento then (corrispondenza riferimento).getD riferimento else riferimento

end LeanLeggi.Codice.Registro
