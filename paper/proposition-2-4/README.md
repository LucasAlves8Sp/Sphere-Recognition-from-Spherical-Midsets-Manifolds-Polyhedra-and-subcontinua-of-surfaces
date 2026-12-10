# Proposition 2.4 (new Subsection 2.5)

## In the revised PDF

`paper/sphere-recognition-spherical-midsets.pdf` (now 34 pages) contains the new material:

* **Subsection 2.3** rewritten: points to Proposition 2.4, corrects "Sections 7 to 9" to
  "Sections 8 and 9" (Section 7 does not use local connectedness), and notes that Theorem B and the
  polyhedral case of Theorem C do not need it.
* **New Subsection 2.5**, *Local connectedness from the midsets* (pages 6–8): *Role*, *Idea*, a
  two-panel figure, **Proposition 2.4** with its proof, a closing remark, and **Example 2.5**
  (the topologist's sine curve).
* Everything else is unchanged; the old pages 7–32 are now pages 9–34.

How it was made, since the LaTeX source was not available: pages 6–8 were re-typeset in the
paper's own class and fonts (amsart 11 pt, Latin Modern, same margins; checked against the old
page 6, whose text it reproduces line for line), spliced in place of the old page 6, and the
running-head page numbers of the later pages were rewritten in the PDF text itself. All 188
internal link targets and the bookmarks were remapped and checked (every link resolves; the
body text of the 31 untouched pages is byte-identical to the original). Scripts and sources:
`pdf-splice/` (`segment.tex` → `segment.pdf`, then `python3 splice.py OLD.pdf segment.pdf NEW.pdf`).

Two compromises of the PDF-only route, both gone once the text is merged into the `.tex`:

1. The new figure is **unnumbered** ("Figure for Proposition 2.4"): numbering it would renumber
   Figures 3–17, whose numbers are typeset in the rest of the paper.
2. The bullet on local connectedness in **Subsection 1.3** is unchanged (page 3 is full). The
   suggested addition is in `edits-to-existing-text.tex`.

## For the LaTeX source (needed for arXiv anyway)

| File | What it is |
|---|---|
| `section-2-5-local-connectedness.tex` | Subsection 2.5 as in the revised PDF, with the figure as a numbered float (`\label{fig:comb}`), `\label{prop:lc}`, `\label{ex:sine}`. Paste after Example 2.3. Colour definitions are in its header comment. |
| `sinecurve.tex` | Coordinates of the graph of sin(1/x) used by the figure. |
| `edits-to-existing-text.tex` | New wording for Subsection 2.3 (as in the revised PDF) and for the Subsection 1.3 bullet. |
| `REVIEW.md` | Independent review of the proof and the fixes made. |

Check the Nadler numbering against your copy (Theorem 5.6, Exercise 5.22, Theorem 8.26), and
Loveland's exact hypotheses if you obtain his paper.
