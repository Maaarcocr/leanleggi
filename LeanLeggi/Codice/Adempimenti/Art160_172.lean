import LeanLeggi.Codice.Adempimenti.VocabolarioA
/-!
# TU adempimenti e accertamento, artt. 160–172: trasferimenti attraverso non
residenti, accessi ispezioni e verifiche, riservatezza, circoli privati,
cooperazione con INPS, dogane e Guardia di finanza, misure cautelari

@nonnormativo tu_adempimenti 160 2 delegation: modalities and terms by joint provvedimento
@nonnormativo tu_adempimenti 163 2 delegation: times and modalities of transmission by provvedimento
@nonnormativo tu_adempimenti 164 2 delegation: implementing convention between INPS and the Agency
@nonnormativo tu_adempimenti 165 1 organizational: database interoperability between Agency and INPS
@nonnormativo tu_adempimenti 165 3 organizational: risk analysis and controls by Agency and INPS with existing resources
@nonnormativo tu_adempimenti 166 2 organizational: automated controls assigned to Agency units by internal regulation
@nonnormativo tu_adempimenti 166 3 organizational: criteria for the Agency's internal regulation on competent offices
@nonnormativo tu_adempimenti 167 1 organizational: anti-VAT-fraud capacity and plans of the agencies and GdF
@nonnormativo tu_adempimenti 167 2 organizational: information exchange between the bodies
@nonnormativo tu_adempimenti 167 3 organizational: annual reports to the Minister
@nonnormativo tu_adempimenti 167 4 delegation: customs–tax information exchange by provvedimento
@nonnormativo tu_adempimenti 170 2 delegation: convention between Agency and GdF
@nonnormativo tu_adempimenti 172 2 organizational: annual coordinated intervention plans
-/
namespace LeanLeggi.Codice.Adempimenti
open LeanLeggi.Codice

/-! ## Art. 160 — Trasferimenti attraverso non residenti -/

/-- Who may request under art. 160. -/
inductive RichiedenteArt160 | unitaSpecialeAgenzia | repartoSpecialeGdF deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 160 1
The Agency's special unit (art. 294 c. 5) and GdF special departments may,
with the authorisation of the Head of the Taxpayers Division or of the GdF
Commander General (or delegate), request a) and b). -/
def richiesta160Autorizzata (r : RichiedenteArt160) (autCapoDivisione autComandante : Bool) : Bool :=
  match r with
  | .unitaSpecialeAgenzia => autCapoDivisione
  | .repartoSpecialeGdF => autComandante

/-- @fonte tu_adempimenti 160 1 a
From banks and financial operators: evidence of foreign operations within the
objective limits of art. 18 c. 1, also for masses of taxpayers and a period. -/
def operazioneRichiedibile160a (entroLimitiArt18 versoODallEstero : Bool) : Bool :=
  entroLimitiArt18 && versoODallEstero

/-- @fonte tu_adempimenti 160 1 b
From AML-obliged persons: beneficial owners of specific foreign operations or
related relationships. -/
def richiesta160b (operazioneSpecificaEstero : Bool) : Bool := operazioneSpecificaEstero

/-! ## Art. 161 — Accessi, ispezioni, verifiche -/

/-- Kinds of premises. -/
inductive Locale
  | attivita          -- commercial, agricultural, artistic, professional, ENC, third sector
  | attivitaEAbitazione
  | abitazioneOAltro
  | pubblicaAmministrazione  -- art. 159 c. 2 g)
  | operatoreFinanziario     -- art. 159 c. 2 l)
  deriving DecidableEq, Repr

/-- Authorisations held. -/
structure AutorizzazioniAccesso where
  capoUfficio : Bool
  procuratore : Bool
  graviIndizi : Bool
  centraleORegionale : Bool       -- c. 16
  qualificaAdeguata : Bool        -- c. 16 / c. 17
  orarioFuoriSportello : Bool
  presenzaTitolareStudio : Bool   -- professional premises
  professionale : Bool
  /-- c. 1 second period, financial operators: the l)-data were not sent within
  the art. 159 c. 3 term, or the office has «fondati sospetti» on the
  completeness or accuracy of the answers -/
  datiNonTrasmessiOSospetti : Bool := false

/-- @fonte tu_adempimenti 161 1
Access by Agency staff with a written authorisation of the head of office;
premises used also as dwelling need the prosecutor's authorisation; professional
premises in the presence of the holder or delegate; access to PAs (159.2 g))
and financial operators (159.2 l)) for data not sent in time or doubtful. -/
def accessoAttivitaRegolare (a : AutorizzazioniAccesso) (l : Locale) : Bool :=
  match l with
  | .attivita => a.capoUfficio && (!a.professionale || a.presenzaTitolareStudio)
  | .attivitaEAbitazione => a.capoUfficio && a.procuratore && (!a.professionale || a.presenzaTitolareStudio)
  -- second period: PAs and bodies of art. 159 c. 2 g), to gather the data directly
  | .pubblicaAmministrazione => a.capoUfficio
  -- second period and cc. 12, 16: financial operators, only for l)-data not sent
  -- in time or doubtful, with the c. 16 conditions
  | .operatoreFinanziario =>
      a.capoUfficio && a.datiNonTrasmessiOSospetti &&
      a.centraleORegionale && a.qualificaAdeguata && a.orarioFuoriSportello
  -- other premises: c. 2 (`accessoAltriLocaliRegolare`)
  | .abitazioneOAltro => false

/-- @fonte tu_adempimenti 161 2
Other premises only with the prosecutor's authorisation and «gravi indizi di
violazioni» of income-tax or VAT rules. -/
def accessoAltriLocaliRegolare (a : AutorizzazioniAccesso) : Bool := a.procuratore && a.graviIndizi

/-- @fonte tu_adempimenti 161 3
Prosecutor's (or nearest judicial authority's) authorisation always needed for
personal searches, forced opening of sealed items and examination of documents
covered by professional secrecy (c.p.p. art. 103 apart). -/
def attoInvasivoAmmesso (autorizzazioneGiudiziaria : Bool) : Bool := autorizzazioneGiudiziaria

/-- @fonte tu_adempimenti 161 4
Inspection extends to all books and documents on the premises, mandatory or
not, or accessible from computers there. -/
def ispezionabile (neiLocali accessibileDaPC : Bool) : Bool := neiLocali || accessibileDaPC

/-- @fonte tu_adempimenti 161 5
Books refused (also by declaring not to have them or hiding them) cannot be used
in the taxpayer's favour. -/
def rifiutoEsibizione (rifiutoEspresso dichiaratoNonPossesso sottratto : Bool) : Bool :=
  rifiutoEspresso || dichiaratoNonPossesso || sottratto

def utilizzabileAFavoreContribuente (rifiuto : Bool) : Bool := !rifiuto

/-- @fonte tu_adempimenti 161 6
A report (processo verbale) of each access, signed by the taxpayer or stating
why not; the taxpayer is entitled to a copy. -/
def verbaleRegolare (redatto sottoscrittoOMotivato copiaConsegnata : Bool) : Bool :=
  redatto && sottoscrittoOMotivato && copiaConsegnata

/-- @fonte tu_adempimenti 161 7
Signing procedure by provvedimento; inspectors may digitally sign a copy of a
document signed on paper, attesting conformity (CAD art. 22). -/
def copiaInformaticaValida (firmaAnalogicaContribuente attestazioneConformita : Bool) : Bool :=
  !firmaAnalogicaContribuente || attestazioneConformita

/-- @fonte tu_adempimenti 161 8
Documents may be seized only if their content cannot be reproduced or minuted,
or the report is unsigned or contested; books and registers never (copies,
signatures, precautions instead). -/
def sequestroDocumentoAmmesso (registroOLibro nonRiproducibile verbaleNonFirmatoOContestato : Bool) : Bool :=
  !registroOLibro && (nonRiproducibile || verbaleNonFirmatoOContestato)

/-- @fonte tu_adempimenti 161 9
cc. 1–8 apply also to goods carried on vehicles and vessels for third parties. -/
def applicaATrasporti (trasportoContoTerzi : Bool) : Bool := trasportoContoTerzi

/-- @fonte tu_adempimenti 161 10
If the taxpayer refuses the use of its systems and staff, inspectors may
process the media off-site with their own means. -/
def elaborazioneEsternaAmmessa (rifiutoUsoImpianti : Bool) : Bool := rifiutoUsoImpianti

/-- @fonte tu_adempimenti 161 11
Books kept by third parties: the taxpayer shows their attestation; if absent,
or the third party opposes or does not show them, c. 5 applies. -/
def scritturePressoTerziInutilizzabili (attestazioneEsibita terzoCollabora : Bool) : Bool :=
  !attestazioneEsibita || !terzoCollabora

/-- @fonte tu_adempimenti 161 12
Accesses to PAs and financial operators follow c. 1 second period and c. 16. -/
def regoleAccessoPAoFinanziari : List String := ["c. 1 secondo periodo", "c. 16"]

/-- @fonte tu_adempimenti 161 13
The GdF cooperates with the Agency with the powers of art. 159 and this
article, on its own initiative or on request, sending reports; with judicial
authorisation (also against c.p.p. 329) it uses criminal-police data. -/
def usoDatiPoliziaGiudiziaria (autorizzazioneAG : Bool) : Bool := autorizzazioneAG

/-- @fonte tu_adempimenti 161 14
Periodic coordination agreements between the Agency central office and GdF
command, and locally. -/
def livelliCoordinamento : List (String × String) :=
  [("ufficio centrale dell'Agenzia", "Comando generale GdF"), ("Direzioni provinciali", "comandi territoriali")]

def accordoNecessario (periodico indaginiSistematiche : Bool) : Bool := periodico || indaginiSistematiche

/-- @fonte tu_adempimenti 161 15
Offices and GdF must tell each other immediately when an audit starts; the
receiver may ask for checks and must share results; at the end, results go to
the requesters. -/
def destinatarioComunicazioneInizio (verificaDaGdF : Bool) : Destinatario :=
  if verificaDaGdF then .agenziaEntrate else .guardiaDiFinanza

/-- @fonte tu_adempimenti 161 16
Accesses to financial operators: with central/regional authorisation, by
officials of at least «funzionario tributario» rank or GdF officers of at
least captain, outside counter hours, in the presence of the branch head, who
informs the client. -/
def accessoOperatoreFinanziarioRegolare (a : AutorizzazioniAccesso) (presenzaResponsabile : Bool) : Bool :=
  a.centraleORegionale && a.qualificaAdeguata && a.orarioFuoriSportello && presenzaResponsabile

/-- GdF ranks relevant for c. 16–17. -/
inductive GradoGdF | sottoufficiale | tenente | capitano | superiore deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 161 17
Accesses by Agency staff of the officials' area and GdF officers «di grado non
inferiore a capitano», listed in annual ministerial decrees. -/
def verificatoreAbilitato (gdf : Bool) (grado : GradoGdF) (areaFunzionari inElenco : Bool) : Bool :=
  inElenco && (if gdf then (grado == .capitano || grado == .superiore) else areaFunzionari)

/-! ## Art. 162 — Riservatezza dei dati -/

/-- @fonte tu_adempimenti 162 1
Those authorising requests and accesses must issue instructions for
confidential and correct use of the data. -/
def obbligoIstruzioniRiservatezza (autorizzante : Bool) : Bool := autorizzante

/-- @fonte tu_adempimenti 162 2
Disclosure without just cause or use for others' profit or harm: sanction
«da euro 516 a euro 5.165» by ministerial decree, unless c.p. art. 326
applies. -/
def sanzioneRivelazione (importo : Euro) (giustaCausa reato326 : Bool) : Bool :=
  !giustaCausa && !reato326 && 51600 ≤ importo && importo ≤ 516500

/-! ## Art. 163 — Circoli privati -/

/-- @fonte tu_adempimenti 163 1
Fees and contributions under TU redditi art. 157 and TU IVA art. 3 cc. 1–11
are not taxable only if the association meets the requirements and transmits
the data model telematically. -/
def quoteNonImponibili (requisiti modelloTrasmesso esoneroC3 : Bool) : Bool :=
  requisiti && (modelloTrasmesso || esoneroC3)

/-- @fonte tu_adempimenti 163 3
Amateur sports associations in the national register (D.Lgs. 39/2021) are
exempt from the transmission. -/
def esoneroModelloEas (iscrittaRegistroSportivo : Bool) : Bool := iscrittaRegistroSportivo

/-! ## Artt. 164–166 — INPS -/

/-- @fonte tu_adempimenti 164 1
Joint control plans on non-residents and those resident «da meno di 5 anni»;
monthly exchange on VAT-number holders and annual data on work-only
association-in-participation profits. -/
def soggettoPianoControllo (nonResidente : Bool) (anniResidenza : Nat) : Bool :=
  nonResidente || anniResidenza < 5

def cadenzaScambioPartiteIva : Nat := 12

/-- @fonte tu_adempimenti 164 3
The convention also governs mutual transmission of violations: contribution
violations found by the Agency (D.Lgs. 462/1997 art. 1 not applicable) and
tax violations (withholdings included) found by INPS. -/
def violazioneDaTrasmettere (contributivaDaAgenzia tributariaDaInps : Bool) : Bool :=
  contributivaDaAgenzia || tributariaDaInps

/-- @fonte tu_adempimenti 164 4
INPS gives the Agency and GdF data on welfare beneficiaries for risk-based
controls on declared income. -/
def destinatariDatiAssistenziali : List Destinatario := [.agenziaEntrate, .guardiaDiFinanza]

/-- @fonte tu_adempimenti 165 2
The Agency makes domestic-work data available to the taxpayer, uses them for
the precompiled return and signals anomalies. -/
def usiDatiLavoroDomestico : List String := ["messa a disposizione", "precompilata", "segnalazione anomalie"]

/-- @fonte tu_adempimenti 166 1
Specific controls on persons who received and did not declare employment
income on which INPS shows contributions paid but no withholdings. -/
def soggettoControlloMicroevasione (redditoNonDichiarato contributiVersati ritenuteNonEffettuate : Bool) : Bool :=
  redditoNonDichiarato && contributiVersati && ritenuteNonEffettuate

/-! ## Artt. 168–172 -/

/-- @fonte tu_adempimenti 168 1
TU giustizia art. 74 (precautionary measures) applies also to taxes and
interest due on the basis of a PVC. -/
def misuraCautelareSuPVC (pvc : Bool) : Bool := pvc

/-- @fonte tu_adempimenti 168 2
With danger to collection, after notification of the assessment, art. 74
cc. 1–6 apply for all amounts due. -/
def misuraCautelareDopoAccertamento (pericoloRiscossione accertamentoNotificato : Bool) : Bool :=
  pericoloRiscossione && accertamentoNotificato

/-- @fonte tu_adempimenti 169 1
The GdF may use art. 159 c. 2 l) powers also to report to the Agency for
precautionary measures before the first-instance court President. -/
def segnalazioneGdFAmmessa (finalitaCautelare : Bool) : Bool := finalitaCautelare

/-- @fonte tu_adempimenti 170 1
On request, the Agency gives the GdF elaborations on information received
under art. 200, Directive 2011/16/EU and treaties, for audits or risk
analysis. -/
def fornituraAGdF (richiesta finalitaControlloORischio : Bool) : Bool := richiesta && finalitaControlloORischio

/-- @fonte tu_adempimenti 171 1
Businesses ceasing «entro un anno dalla data di inizio» are specifically
considered in audit selection. -/
def impresaApriEChiudi (inizio cessazione : Data) : Bool :=
  entro cessazione { inizio with anno := inizio.anno + 1 }

/-- @fonte tu_adempimenti 172 1
Systematic vigilance on businesses with tax losses (not due to directors' or
partners' pay) for more than one period, without paid-up capital increases at
least equal to the losses in the same period. -/
def perditaSistemica (periodiInPerdita : Nat) (perditaDaCompensiAmministratori : Bool)
    (aumentiCapitale perdite : Euro) : Bool :=
  periodiInPerdita > 1 && !perditaDaCompensiAmministratori && aumentiCapitale < perdite

end LeanLeggi.Codice.Adempimenti
