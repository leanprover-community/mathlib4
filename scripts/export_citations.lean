/-
Copyright (c) 2026 Jack McCarthy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jack McCarthy
-/
import Lean.Data.Json.Elab
import Lean.Data.Position
import Lean.DocString.Extension
import Mathlib.Tactic.CrossRefAttribute
import Mathlib.Util.VersoRoles
import Std.Data.HashMap.Basic
import Std.Internal.Parsec

/-!
# Export citations as Literature Links annotations

    lake exe export_citations --repo URL --commit COMMIT [--out FILE] [--bib FILE]
      [--bibliography URL] MODULE...

loads the modules `MODULE...` and writes one
[Literature Links](https://github.com/mathlib-initiative/literature-links) annotation per line
(JSONL) for every citation in the loaded modules whose first name component is that of one of
`MODULE...`. For Mathlib, after `lake build`:

    lake exe export_citations --repo https://github.com/leanprover-community/mathlib4 \
      --commit $(git rev-parse HEAD) \
      --bibliography https://leanprover-community.github.io/mathlib4_docs/references.html Mathlib

A project that depends on Mathlib runs the same command from its own root, with its own repository
and modules. The annotations go to `FILE` (default `citations.jsonl`), sorted by `id`, then by
declaration.

A citation is one of the following.

* A citation of an entry `key` of the BibTeX file `--bib` (default `docs/references.bib`) in a
  docstring: brackets `[text][key]` or `[key]`, which doc-gen4 links to the bibliography, or, in a
  Verso docstring, a role `{cite "key"}[text]`. The subject of its annotation is the work: the
  entry as a CSL-JSON `citation`, at the entry's `url` or else the address of its DOI, arXiv
  identifier, zbMATH number or MathSciNet number. An entry that has none of these is at its item
  of the bibliography page `--bibliography`. The object is the declaration, or the module when
  the citation is in a module docstring. The annotation's `id` is `key`.

  The text may give a location in the work, in the format of `docs/references.bib`,
  `Author, *Title* (location)`: the location is what the parentheses that end the text hold, when
  they follow the title in italics. The subject then has the location as its `title`, and the
  `id` is `key:location`. No location is read from a text in another form.
* A cross-reference tag such as `@[stacks 05GG "(1)"]`. The subject of its annotation is the entry
  of the database, with the tag under the database's short name in `identifiers`, the object is
  the declaration, and the tag's comment is the `note`.

Every Lean end is pinned to `COMMIT` of the repository `URL`.

Brackets cite only when they hold a key of the BibTeX file, and the build only warns about a role
whose `key` the file lacks. The export stops on such a role, writing nothing, and also on a cited
entry that has a malformed identifier, or no address when no `--bibliography` is given, and on a
docstring that has the text of a role and is not a Verso docstring, where the role is not read.

The CSL-JSON fields are the BibTeX ones without their braces: LaTeX in them, such as the accent in
`Soboci\'nski`, is kept as it is written.
-/

open Lean

namespace ExportCitations

/-! ### BibTeX entries -/

/-- An entry of a BibTeX file: its type and field names in lowercase, its key, and its fields as
written but for the outer braces or quotes. -/
structure BibEntry where
  type : String
  key : String
  fields : Array (String × String)
  deriving Inhabited

/-- The value of the field `name` of the entry, when it has one. -/
def BibEntry.field? (e : BibEntry) (name : String) : Option String :=
  (e.fields.find? (·.1 == name)).map (·.2)

namespace Bib
open Std.Internal.Parsec String

/-- The text up to the `close` that ends a `{` or a `"` already read, outside nested braces. -/
partial def delimited (close : Char) (depth : Nat := 0) (acc : String := "") : Parser String := do
  let c ← any
  if c == close && depth == 0 then return acc
  delimited close (if c == '{' then depth + 1 else if c == '}' then depth - 1 else depth)
    (acc.push c)

/-- A field's value: braced, quoted or bare pieces, such as a number or `jan`, joined by `#`. -/
partial def value : Parser String := do
  let piece ← match ← peek? with
    | some '{' => skip *> delimited '}'
    | some '"' => skip *> delimited '"'
    | _ => many1Chars (satisfy Char.isAlphanum)
  ws
  if (← peek?) == some '#' then skip; ws; return piece ++ (← value) else return piece

/-- One `type{key, field = value, …}` after its `@`; `none` for a `@comment`, or for an `@` that no
entry type follows, which is text between entries. -/
def entry : Parser (Option BibEntry) := do
  let type := (← manyChars asciiLetter).toLower
  if type.isEmpty then return none
  ws; skipChar '{'
  if type == "comment" then discard <| delimited '}'; return none
  if type == "string" || type == "preamble" then fail s!"`@{type}` is not supported"
  let key ← ws *> many1Chars (satisfy fun c => !c.isWhitespace && !",{}".contains c)
  ws; skipChar ','
  let mut fields := #[]
  repeat
    ws
    if (← peek?) == some '}' then skip; break
    let name ← many1Chars (satisfy fun c => c.isAlphanum || "-_.:+".contains c)
    ws; skipChar '='; ws
    fields := fields.push (name.toLower, ← value)
    if (← peek?) == some ',' then skip
  return some { type, key, fields }

/-- Every entry of a BibTeX file. As in BibTeX, the text between entries is ignored. -/
def file : Parser (Array BibEntry) := do
  let mut entries := #[]
  repeat
    discard <| manyChars (satisfy (· != '@'))
    if (← peek?).isNone then break
    skip
    if let some e ← entry then
      if entries.any (·.key == e.key) then fail s!"the key `{e.key}` is given twice"
      entries := entries.push e
  return entries

end Bib

/-- The entries of the BibTeX file `path`. -/
def readBib (path : System.FilePath) : IO (Array BibEntry) := do
  let text ← IO.FS.readFile path
  match Bib.file ⟨text, text.startPos⟩ with
  | .success _ entries => return entries
  | .error ⟨s, pos⟩ err =>
    throw <| .userError s!"{path}:{((FileMap.ofString s).toPosition pos.offset).line}: {err}"

/-- `s` with each run of whitespace turned into one space, and none at the ends. -/
def squash (s : String) : String :=
  " ".intercalate ((s.splitToList Char.isWhitespace).filter (!·.isEmpty))

/-- Whether `l` is nonempty and made of digits. -/
def allDigits (l : List Char) : Bool := !l.isEmpty && l.all Char.isDigit

/-- `l` without a version suffix, a `v` followed by digits, when it has one. -/
def dropVersion (l : List Char) : List Char :=
  let digits := l.reverse.takeWhile Char.isDigit
  match l.reverse.drop digits.length with
  | 'v' :: rest => if digits.isEmpty then l else rest.reverse
  | _ => l

/-- The fields that identify an entry in a catalogue, each with a test of its value: a DOI, a
zbMATH number such as `0940.14012`, a MathSciNet number, and an arXiv identifier, `YYMM.NNNN`,
`YYMM.NNNNN` or `archive/YYMMNNN`, with or without a version. -/
def identifierFields : List (String × (List Char → Bool)) := [
  ("doi", fun l =>
    let registrant := (l.drop 3).takeWhile fun c => c != '/'
    l.take 3 == "10.".toList && 4 ≤ registrant.length && registrant.all (fun c => c.isDigit ||
      c == '.') && l.contains '/' && l.getLast? != some '/' && !l.any Char.isWhitespace),
  ("zbl", fun l => l.length == 10 && allDigits (l.take 4) && l[4]? == some '.' &&
    allDigits (l.drop 5)),
  ("mrnumber", allDigits),
  ("eprint", fun l =>
    let l := dropVersion l
    let number := (l.dropWhile (· != '/')).drop 1
    (allDigits (l.take 4) && l[4]? == some '.' && allDigits (l.drop 5) &&
        (l.length == 9 || l.length == 10)) ||
      (l.head?.any Char.isAlpha && number.length == 7 && allDigits number))]

/-- The identifiers of the entry, `(field, value)` for each of `identifierFields` that it has, or
an error naming one that is malformed. A DOI is given without a resolver address, a zbMATH number
without `Zbl`, a MathSciNet number without `MR` and an arXiv identifier without `arXiv:`, and
with its archive when that is in `primaryclass`. An `eprint` is read when its `archiveprefix` is
`arXiv`, or when the entry has no `archiveprefix` and the `eprint` is an arXiv identifier. -/
def BibEntry.identifiers (e : BibEntry) : Except String (Array (String × String)) := do
  let archive? := (e.field? "archiveprefix").map (squash · |>.toLower)
  let mut ids := #[]
  for (name, isValid) in identifierFields do
    let some v := (e.field? name).map squash | continue
    let v := match name with
      | "doi" => (v.splitOn "doi.org/").getLast!
      | "zbl" => squash (if v.startsWith "Zbl" then (v.drop 3).toString else v)
      | "mrnumber" => squash (if v.startsWith "MR" then (v.drop 2).toString else v)
      | _ =>
        let v := if v.toLower.startsWith "arxiv:" then squash (v.drop 6).toString else v
        -- an old arXiv identifier may be given as its number, with the archive in `primaryclass`
        match (e.field? "primaryclass").map squash with
        | some archive =>
          if v.length == 7 && allDigits v.toList then s!"{(archive.splitOn ".").head!}/{v}" else v
        | none => v
    if name == "eprint" && archive? != some "arxiv" && (archive?.isSome || !isValid v.toList) then
      continue
    unless isValid v.toList do
      throw s!"the field `{name}` of the entry `{e.key}` is malformed: `{v}`"
    ids := ids.push (name, v)
  return ids

/-- The value of the identifier `name` of the entry, when it has a well-formed one. -/
def BibEntry.identifier? (e : BibEntry) (name : String) : Option String :=
  (e.identifiers.toOption.getD #[]).find? (·.1 == name) |>.map (·.2)

/-! ### CSL-JSON -/

/-- The member `key` of a JSON object, when there is a value for it. -/
def opt {α : Type} [ToJson α] (key : String) (value : Option α) : List (String × Json) :=
  (value.map fun v => (key, toJson v)).toList

/-- `s` without its braces, and with its whitespace squashed. -/
def unbrace (s : String) : String := squash ((s.replace "{" "").replace "}" "")

/-- The pieces of `s` between the characters satisfying `sep` outside braces. -/
def splitTop (s : String) (sep : Char → Bool) : List String :=
  let (parts, cur, _) := s.foldl (init := (#[], "", 0)) fun (parts, cur, depth) c =>
    if depth == 0 && sep c then (parts.push cur, "", depth)
    else (parts, cur.push c, if c == '{' then depth + 1 else if c == '}' then depth - 1 else depth)
  (parts.push cur).toList

/-- A CSL-JSON name: `family` and `given` from `Last, First` or `First Last`, else `literal`. -/
def cslName (words : List String) : Json :=
  let name := " ".intercalate words
  let person (family given : String) :=
    if (unbrace family).isEmpty || (unbrace given).isEmpty then json% { literal : $(unbrace name) }
    else json% { family : $(unbrace family), given : $(unbrace given) }
  match splitTop name (· == ','), words.dropLast, words.getLast? with
  | [family, given], _, _ => person family given
  | [_], given@(_ :: _), some family => person family (" ".intercalate given)
  | _, _, _ => json% { literal : $(unbrace name) }

/-- The CSL-JSON names of a BibTeX name list: names separated by ` and ` outside braces. -/
def cslNames (names : String) : Array Json :=
  let words := (splitTop (squash names) (· == ' ')).filter (!·.isEmpty)
  ((words.splitOn "and").filter (!·.isEmpty)).toArray.map cslName

/-- The CSL-JSON type of a BibTeX entry type. -/
def cslType : String → String
  | "article" => "article-journal"
  | "book" => "book"
  | "incollection" | "inbook" => "chapter"
  | "inproceedings" => "paper-conference"
  | "phdthesis" | "mastersthesis" => "thesis"
  | "techreport" => "report"
  | _ => "document"

/-- The CSL-JSON item of a BibTeX entry. `number` is the issue of a journal, the number of a book
in its series, and otherwise the number of the work itself. -/
def BibEntry.csl (e : BibEntry) : Json :=
  let text (csl bib : String) := opt csl ((e.field? bib).map unbrace)
  let number := if e.type == "article" then "issue"
    else if ["book", "incollection", "inbook", "inproceedings", "proceedings"].contains e.type
    then "collection-number" else "number"
  let year := (e.field? "year").map squash |>.filter (allDigits ·.toList)
  (json% { id : $(e.key), type : $(cslType e.type) }).mergeObj <| Json.mkObj <|
    text "title" "title" ++ opt "author" ((e.field? "author").map cslNames) ++
    opt "editor" ((e.field? "editor").map cslNames) ++
    text "container-title" (if (e.field? "journal").isSome then "journal" else "booktitle") ++
    text "collection-title" "series" ++ opt "volume" ((e.field? "volume").map squash) ++
    opt number ((e.field? "number").map squash) ++
    opt "page" ((e.field? "pages").map fun p => (squash p).replace "--" "–") ++
    text "edition" "edition" ++ text "publisher" "publisher" ++
    text "publisher-place" "address" ++ text "note" "note" ++
    opt "issued" (year.map fun y => json% { "date-parts" : [[$(y.toNat!)]] }) ++
    opt "DOI" (e.identifier? "doi") ++ opt "URL" ((e.field? "url").map squash)

/-- The address of a BibTeX entry, its `url` or else the address of one of its identifiers, and
the version of the work there, when the address is arXiv's and the identifier names one. -/
def BibEntry.address (e : BibEntry) : Option (String × Option String) :=
  let plain (uri : String) : String × Option String := (uri, none)
  ((e.field? "url").map (plain <| squash ·)).orElse fun _ =>
  ((e.identifier? "doi").map (plain s!"https://doi.org/{·}")).orElse fun _ =>
  ((e.identifier? "eprint").map fun id =>
    let bare := String.ofList (dropVersion id.toList)
    (s!"https://arxiv.org/abs/{bare}", some (id.drop bare.length).toString |>.filter (· != ""))
  ).orElse fun _ =>
  ((e.identifier? "zbl").map (plain s!"https://zbmath.org/?q=an:{·}")).orElse fun _ =>
  (e.identifier? "mrnumber").map (plain s!"https://mathscinet.ams.org/mathscinet-getitem?mr={·}")

/-- The identifiers of a BibTeX entry other than its DOI, which its CSL-JSON item has, under
their Literature Links names; the arXiv identifier is without its version. -/
def BibEntry.otherIdentifiers (e : BibEntry) : List (String × Json) :=
  opt "arxiv" ((e.identifier? "eprint").map fun id => String.ofList (dropVersion id.toList)) ++
    opt "zbmath" (e.identifier? "zbl") ++ opt "mr" (e.identifier? "mrnumber")

/-! ### The citations of the loaded modules -/

/-- A citation of the entry `key` of the BibTeX file, in a docstring of the module `module`: the
docstring of the declaration `decl?`, named as Lean prints it, or a module docstring. Its
`location` is the one that its text gives, and is empty when the text gives none. -/
structure BibCitation where
  module : String
  decl? : Option String
  key : String
  location : String
  deriving BEq, Inhabited

/-- The docstring that the citation is in, for a message. -/
def BibCitation.site (c : BibCitation) : String :=
  match c.decl? with
  | some decl => s!"the docstring of `{decl}`"
  | none => s!"a module docstring of `{c.module}`"

open Doc in
/-- The text of an inline element of a docstring, with `*` around what is emphasized. -/
partial def inlineText : Inline ElabInline → String
  | .text s | .code s | .math _ s | .linebreak s => s
  | .emph xs | .bold xs => s!"*{String.join (xs.map inlineText).toList}*"
  | .concat xs | .link xs _ | .footnote _ xs | .other _ xs =>
    String.join (xs.map inlineText).toList
  | .image alt _ => alt

open Doc in
/-- The key and the text of each `{cite}` role in an inline element of a docstring. -/
partial def inlineCites : Inline ElabInline → Array (String × String)
  | .other (.custom v) xs =>
    let here := (v.get? Mathlib.VersoRoles.Citation).map fun cite =>
      (cite.key, String.join (xs.map inlineText).toList)
    here.toArray ++ xs.flatMap inlineCites
  | .emph xs | .bold xs | .concat xs | .link xs _ | .footnote _ xs | .other _ xs =>
    xs.flatMap inlineCites
  | _ => #[]

open Doc in
/-- The key and the text of each `{cite}` role in a block of a docstring. -/
partial def blockCites : Block ElabInline ElabBlock → Array (String × String)
  | .para xs => xs.flatMap inlineCites
  | .ul items | .ol _ items => items.flatMap (·.contents.flatMap blockCites)
  | .dl items => items.flatMap fun d => d.term.flatMap inlineCites ++ d.desc.flatMap blockCites
  | .blockquote bs | .concat bs | .other _ bs => bs.flatMap blockCites
  | _ => #[]

open Doc in
/-- The key and the text of each `{cite}` role in a section of a docstring. -/
partial def partCites (p : Part ElabInline ElabBlock Empty) : Array (String × String) :=
  p.title.flatMap inlineCites ++ p.content.flatMap blockCites ++ p.subParts.flatMap partCites

/-- The key and the text of each citation `[text][key]` or `[key]` in the docstring `doc`, which
is not a Verso docstring; the text is as it is written, and empty for `[key]`. As in doc-gen4,
which links these to the bibliography, brackets cite when they hold just a key of `bib`. Brackets
that are a link of their own, `[key](…)` or `[key][…]`, or its definition, `[key]: …`, do not. -/
def bracketCites (bib : Std.HashMap String BibEntry) (doc : String) : Array (String × String) :=
  Id.run do
    let pieces := (doc.splitOn "[").toArray
    let mut found := #[]
    for i in [1:pieces.size] do
      let key :: after@(_ :: _) := pieces[i]!.splitOn "]" | continue
      unless bib.contains key do continue
      let after := "]".intercalate after
      if after.startsWith "(" || after.startsWith ":" || (after.isEmpty && i + 1 < pieces.size)
      then continue
      let text := match (if 2 ≤ i then pieces[i - 1]!.splitOn "]" else []) with
        | [text, ""] => squash text
        | _ => ""
      found := found.push (key, text)
    return found

/-- The text before the `(` that matches the `)` that ends a text, reversed, and the text between
the two. Here `text` is the text before the `)`, reversed, `depth` is the number of `)` read and
not yet matched, and `inside` is what has been read. -/
def openingParenthesis : (text : List Char) → (depth : Nat) → (inside : List Char) →
    Option (List Char × List Char)
  | [], _, _ => none
  | '(' :: before, 0, inside => some (before, inside)
  | '(' :: text, depth + 1, inside => openingParenthesis text depth ('(' :: inside)
  | ')' :: text, depth, inside => openingParenthesis text (depth + 1) (')' :: inside)
  | c :: text, depth, inside => openingParenthesis text depth (c :: inside)

/-- The location that the text of a citation gives, in the format of `docs/references.bib`,
`Author, *Title* (location)`: what the parentheses that end the text hold, when they follow the
`*` that closes the title. It is empty when the text is not in this form. -/
def citedLocation (text : String) : String :=
  match (squash text).toList.reverse with
  | ')' :: before =>
    match openingParenthesis before 0 [] with
    | some (before, inside) =>
      if (before.dropWhile (· == ' ')).head? == some '*' then
        squash ((String.ofList inside).replace "*" "")
      else ""
    | none => ""
  | _ => ""

/-- Whether the docstring `doc`, which is not a Verso docstring, has the text of a `{cite}` role.
Only a Verso docstring makes a role of it. -/
def hasRoleText (doc : String) : Bool := 1 < (doc.splitOn "{cite \"").length

/-- What the loaded modules cite: the citations of entries of the BibTeX file, the
cross-reference tags, each with its module, and the docstrings that have the text of a `{cite}`
role and are not Verso docstrings. -/
structure Citations where
  bib : Array BibCitation := #[]
  tags : Array (String × Mathlib.CrossRef.Tag) := #[]
  unread : Array String := #[]

/-- The citations of the imported modules whose first name component is one of `roots`, in the
order of the modules, where `bib` has the entries of the BibTeX file. A docstring's citations of
an entry are taken once for each location, and one that gives no location only when the same
docstring, or another module docstring, does not cite the entry with a location. -/
def citations (env : Environment) (roots : List Name) (bib : Std.HashMap String BibEntry) :
    Citations := Id.run do
  let mut cited : Array BibCitation := #[]
  let mut tags := #[]
  let mut unread := #[]
  for module in env.header.moduleNames, idx in [0:env.header.moduleNames.size] do
    unless roots.contains module.getRoot do continue
    let name := module.toString
    let mut found : Array BibCitation := #[]
    -- Verso docstrings: the roles
    for snippet in (getVersoModuleDoc? env module).getD #[] do
      for (key, text) in
          snippet.text.flatMap blockCites ++ snippet.sections.flatMap (partCites ·.2.2) do
        found := found.push ⟨name, none, key, citedLocation text⟩
    for (decl, doc) in versoDocStringExt.getModuleEntries (level := .server) env idx do
      for (key, text) in doc.text.flatMap blockCites ++ doc.subsections.flatMap partCites do
        found := found.push ⟨name, some (privateToUserName decl).toString, key, citedLocation text⟩
    -- other docstrings: the brackets
    for doc in (getModuleDoc? env module).getD #[] do
      if hasRoleText doc.doc then unread := unread.push s!"a module docstring of `{name}`"
      for (key, text) in bracketCites bib doc.doc do
        found := found.push ⟨name, none, key, citedLocation text⟩
    for (decl, doc) in docStringExt.getModuleEntries (level := .server) env idx do
      let decl := (privateToUserName decl).toString
      if hasRoleText doc then unread := unread.push s!"the docstring of `{decl}`"
      for (key, text) in bracketCites bib doc do
        found := found.push ⟨name, some decl, key, citedLocation text⟩
    let mut kept : Array BibCitation := #[]
    for c in found do
      if c.location.isEmpty &&
          found.any (fun d => d.decl? == c.decl? && d.key == c.key && !d.location.isEmpty) then
        continue
      unless kept.contains c do kept := kept.push c
    cited := cited ++ kept
    for tag in PersistentEnvExtension.getModuleEntries Mathlib.CrossRef.tagExt env idx do
      tags := tags.push (name, tag)
  return { bib := cited, tags, unread }

/-! ### Annotations -/

/-- An annotation to export: its `id`, the declaration or module of its Lean end, and its JSON
line. -/
abbrev Line := String × String × String

/-- The Lean end of an annotation: the declaration `decl?` of the module `module`, or all of the
module, at `commit` of `repo`. -/
def leanEnd (repo commit module : String) (decl? : Option String) : Json :=
  json% { type : "lean", uri : $(repo), version : $(commit),
    location : $(Json.mkObj <| opt "declaration" decl? ++ [("module", toJson module)]) }

/-- The annotation of the cross-reference tag `tag` of the module `module`. Its `title` is the
text of the link that the tag adds to the docstring, and its `note` is the tag's comment. -/
def tagLine (repo commit module : String) (tag : Mathlib.CrossRef.Tag) : Line :=
  let db := tag.database
  let decl := (privateToUserName tag.declName).toString
  let id := s!"{db.shortName}:{tag.tag}"
  let subject := json% { type : "html", uri : $(db.url tag.tag),
    title : $(s!"{db.label} {tag.tag}"),
    identifiers : $(Json.mkObj [(db.shortName, toJson tag.tag)]) }
  let annotation := json% { id : $(id), subject : [$(subject)],
    object : [$(leanEnd repo commit module (some decl))] }
  (id, decl, (annotation.mergeObj <| Json.mkObj <|
    opt "note" (some tag.comment |>.filter (!·.isEmpty))).compress)

/-- Where the work of the entry is, as the fields of a subject end: its address or, when it has
none, its item on the bibliography page `page?`, which doc-gen4 gives the `id` `ref_` followed
by the key. -/
def BibEntry.whereabouts (e : BibEntry) (page? : Option String) : Option (List (String × Json)) :=
  match e.address, page? with
  | some (uri, version), _ =>
    some <| [("type", toJson (if uri.toLower.endsWith ".pdf" then "pdf" else "html")),
      ("uri", toJson uri)] ++ opt "version" version
  | none, some page =>
    some [("type", toJson "html"), ("uri", toJson page),
      ("location", json% { fragment : $("ref_" ++ e.key) })]
  | none, none => none

/-- The annotation of the citation `c` of the entry `e`. Its `id` is the key, followed by the
location when the citation gives one, which is then the `title` of the subject. It is an error if
the entry has a malformed identifier, or has no address when there is no bibliography page
`page?`. -/
def bibLine (repo commit : String) (page? : Option String) (e : BibEntry) (c : BibCitation) :
    Except String Line := do
  discard e.identifiers
  let some whereabouts := e.whereabouts page?
    | throw s!"the entry `{e.key}` has no `url`, `doi`, `zbl`, `mrnumber` or arXiv `eprint`, and \
        there is no `--bibliography` page"
  let id := if c.location.isEmpty then e.key else s!"{e.key}:{c.location}"
  let subject := Json.mkObj <| whereabouts ++ [("citation", e.csl)] ++
    opt "title" (some c.location |>.filter (!·.isEmpty)) ++
    if e.otherIdentifiers.isEmpty then [] else [("identifiers", Json.mkObj e.otherIdentifiers)]
  return (id, c.decl?.getD c.module, (json% { id : $(id), subject : [$(subject)],
    object : [$(leanEnd repo commit c.module c.decl?)] }).compress)

/-- The annotations of the citations `c`, one JSON line each, sorted by `id`, then by declaration,
where `bib` has the entries of the BibTeX file `bibFile`. Every problem is reported, and then
nothing is exported. -/
def annotations (c : Citations) (bib : Std.HashMap String BibEntry) (bibFile : System.FilePath)
    (page? : Option String) (repo commit : String) : Except String (Array String) := do
  let mut errors := c.unread.map (· ++ " has the text of a `{cite}` role, and is not a Verso \
    docstring, so the role is not read")
  let mut lines := c.tags.map fun (module, tag) => tagLine repo commit module tag
  for b in c.bib do
    match bib[b.key]?.map (bibLine repo commit page? · b) with
    | none => errors := errors.push s!"`{bibFile}` has no entry `{b.key}`, cited in {b.site}"
    | some (.error msg) => errors := errors.push msg
    | some (.ok line) => lines := lines.push line
  unless errors.isEmpty do
    throw s!"cannot export the citations:{String.join (errors.toList.eraseDups.map ("\n  " ++ ·))}"
  -- a canonical order, by `id`, then declaration, keeps the exported file stable
  let sorted := lines.qsort fun a b =>
    (compare a.1 b.1 |>.then (compare a.2.1 b.2.1) |>.then (compare a.2.2 b.2.2)).isLT
  return sorted.map (·.2.2)

/-! ### The command -/

/-- The command line of `export_citations`. -/
structure Args where
  repo : String := ""
  commit : String := ""
  out : System.FilePath := "citations.jsonl"
  bib : System.FilePath := "docs" / "references.bib"
  bibliography : Option String := none
  modules : List Name := []

/-- How to call `export_citations`. -/
def usage : String :=
  "usage: lake exe export_citations --repo URL --commit COMMIT [--out FILE] [--bib FILE] " ++
    "[--bibliography URL] MODULE..."

/-- The command line `args`, read into `a`. -/
def Args.parse (a : Args) : List String → Except String Args
  | "--repo" :: v :: rest => Args.parse { a with repo := v } rest
  | "--commit" :: v :: rest => Args.parse { a with commit := v } rest
  | "--out" :: v :: rest => Args.parse { a with out := v } rest
  | "--bib" :: v :: rest => Args.parse { a with bib := v } rest
  | "--bibliography" :: v :: rest => Args.parse { a with bibliography := some v } rest
  | arg :: rest =>
    if arg.startsWith "-" then throw s!"unknown option, or one without a value: `{arg}`"
    else Args.parse { a with modules := a.modules ++ [arg.toName] } rest
  | [] => return a

end ExportCitations

open ExportCitations in
/-- `lake exe export_citations`: see the module docstring. -/
def main (args : List String) : IO UInt32 := do
  try
    let a ← IO.ofExcept <| (Args.parse {} args).mapError (s!"{·}\n{usage}")
    if a.repo.isEmpty || a.commit.isEmpty || a.modules.isEmpty then
      throw <| .userError usage
    initSearchPath (← findSysroot)
    let entries ← if ← a.bib.pathExists then readBib a.bib else pure #[]
    let bib : Std.HashMap String BibEntry := entries.foldl (fun bib e => bib.insert e.key e) {}
    let env ← importModules (a.modules.toArray.map ({ module := · })) {}
    let lines ← IO.ofExcept <| annotations (citations env (a.modules.map Name.getRoot) bib) bib
      a.bib a.bibliography a.repo a.commit
    IO.FS.writeFile a.out (String.join (lines.toList.map (· ++ "\n")))
    IO.println s!"Wrote {lines.size} Literature Links annotations to {a.out}"
    return 0
  catch e =>
    IO.eprintln e
    return 1
