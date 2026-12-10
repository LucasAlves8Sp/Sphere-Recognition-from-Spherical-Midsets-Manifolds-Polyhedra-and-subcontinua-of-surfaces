"""Splice the re-typeset pages 6-8 into the paper, replacing the old page 6.

- old pages 1-5 unchanged; new pages 6, 7, 8 from segment.pdf (pages 1-3);
- old pages 7-32 become 9-34: their running-head page numbers are rewritten in the
  content stream (text layer, not an overlay), with the kern adjusted when the
  number of digits changes so that alignment is preserved;
- named destinations: those on the old page 6 now point to the new pages; the new
  anchors (subsection.2.5, theorem.2.4, theorem.2.5) are added; hyperref page anchors
  page.N are renamed to the new numbering;
- links on the new pages are named GoTo actions, resolved by the merged name tree.
"""
import re, sys
import pypdf
from pypdf.generic import (ArrayObject, DictionaryObject, NameObject, TextStringObject,
                           DecodedStreamObject, IndirectObject)

ORIG, SEG, OUT = sys.argv[1], sys.argv[2], sys.argv[3]
SHIFT = 2              # pages added
OLD6 = 5               # 0-based index of the page that is replaced
DEFINED_IN_SEGMENT = {"subsection.2.3", "subsection.2.4", "subsection.2.5", "theorem.2.1",
                      "theorem.2.2", "theorem.2.3", "theorem.2.4", "theorem.2.5", "section.3",
                      "theorem.3.1"}
DIGIT = 531            # width of a digit of LMRoman8 in TJ units (from the file itself)


def flatten_names(node, out):
    node = node.get_object()
    if "/Names" in node:
        arr = node["/Names"]
        for i in range(0, len(arr), 2):
            out[str(arr[i])] = arr[i + 1]
    for kid in node.get("/Kids", []):
        flatten_names(kid, out)
    return out


orig = pypdf.PdfReader(ORIG)
seg = pypdf.PdfReader(SEG)
writer = pypdf.PdfWriter(clone_from=orig)
n_orig = len(writer.pages)

# --- 1. running heads of old pages 7..32 -------------------------------------------
odd_re = re.compile(rb"\(MIDSETS\)(-?\d+)\((\d+)\)\]TJ")
even_re = re.compile(rb"\[\((\d+)\)(-?\d+)\(LUCAS\)")
for idx in range(OLD6 + 1, n_orig):
    page = writer.pages[idx]
    data = page.get_contents().get_data()
    old_no = idx + 1
    new_no = old_no + SHIFT
    dd = len(str(new_no)) - len(str(old_no))
    if old_no % 2:  # odd page: number at the right, kern before it
        m = odd_re.search(data, 0, 600)
        assert m and int(m.group(2)) == old_no, (old_no, data[:200])
        kern = int(m.group(1)) + DIGIT * dd
        rep = b"(MIDSETS)%d(%d)]TJ" % (kern, new_no)
    else:           # even page: number at the left, kern after it
        m = even_re.search(data, 0, 600)
        assert m and int(m.group(1)) == old_no, (old_no, data[:200])
        kern = int(m.group(2)) + DIGIT * dd
        rep = b"[(%d)%d(LUCAS)" % (new_no, kern)
    data = data[:m.start()] + rep + data[m.end():]
    stream = DecodedStreamObject()
    stream.set_data(data)
    page.replace_contents(stream)

# --- 2. collect destinations before changing the page tree -------------------------
root = writer._root_object
dests = flatten_names(root["/Names"]["/Dests"], {})
old6_ref = writer.pages[OLD6].indirect_reference

seg_dests = flatten_names(seg.trailer["/Root"]["/Names"]["/Dests"], {})
seg_page_idx = {p.indirect_reference.idnum: i for i, p in enumerate(seg.pages)}

# --- 3. insert the new pages and remove the old page 6 ------------------------------
for i in range(3):
    writer.insert_page(seg.pages[i], OLD6 + i)
new_refs = [writer.pages[OLD6 + i].indirect_reference for i in range(3)]
writer.remove_page(OLD6 + 3)
assert len(writer.pages) == n_orig + SHIFT

# --- 4. rebuild the name tree -------------------------------------------------------
def dest_array(v):
    v = v.get_object()
    if isinstance(v, DictionaryObject):
        return v["/D"]
    return v

new_dests = {}
for name, v in dests.items():
    arr = dest_array(v)
    pref = arr[0]
    if name.startswith("page."):
        continue                      # rebuilt below
    if pref.idnum == old6_ref.idnum:
        continue                      # replaced by the segment's anchors
    new_dests[name] = v
for name, v in seg_dests.items():
    arr = dest_array(v)
    i = seg_page_idx[arr[0].idnum]
    if i > 2:
        continue                      # the empty fourth page of the segment
    if name not in DEFINED_IN_SEGMENT:
        continue                      # pdfTeX placeholders for links into the rest of the paper
    new_arr = ArrayObject([new_refs[i]] + list(arr[1:]))
    new_dests[name] = new_arr
# hyperref page anchors, renumbered: page.N -> physical page N
for i, p in enumerate(writer.pages):
    new_dests[f"page.{i + 1}"] = ArrayObject([p.indirect_reference, NameObject("/XYZ"),
                                              pypdf.generic.NumberObject(0),
                                              pypdf.generic.FloatObject(792),
                                              pypdf.generic.NullObject()])
needed = {"subsection.2.3", "subsection.2.4", "subsection.2.5", "theorem.2.1", "theorem.2.2",
          "theorem.2.3", "theorem.2.4", "theorem.2.5", "section.3", "theorem.3.1"}
missing = needed - set(new_dests)
assert not missing, missing

names = ArrayObject()
for name in sorted(new_dests, key=lambda s: s.encode("latin-1")):
    names.append(TextStringObject(name))
    names.append(new_dests[name])
root["/Names"][NameObject("/Dests")] = writer._add_object(DictionaryObject({NameObject("/Names"): names}))

# --- 5. every named link must resolve -----------------------------------------------
unresolved = []
for pi, p in enumerate(writer.pages):
    for a in p.get("/Annots", []) or []:
        a = a.get_object()
        act = a.get("/A")
        if act is not None:
            act = act.get_object()
            if act.get("/S") == "/GoTo":
                d = act["/D"]
                if not isinstance(d, ArrayObject) and str(d) not in new_dests:
                    unresolved.append((pi + 1, str(d)))
print("unresolved links:", unresolved)

with open(OUT, "wb") as f:
    writer.write(f)
print("pages:", len(writer.pages))
