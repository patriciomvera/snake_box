from pathlib import Path
# Each constructor specifies an existing checked root theorem's exact domain and value.
R=[
('pin','x s : Nat','x ∈ fixed ∧ s < 2','pos (slot x s)','pinC h x s (sub ok.1) ok.2'),
('up','x : Nat) (ns : List Nat','triple x ns','neg x ||| lits neg ns','upperC h x ns ok'),
('low','x : Nat) (ns : List Nat','six x ns','(neg x ||| lits pos ns) ||| (if sheet x = 0 then pos (E (project x)) else 0)','lowerC h c x ns ok'),
('cycle','xs : List Nat','cycleOK xs','lits neg xs','gluedC h xs ok'),
('endpt','x y : Nat','x<64 ∧ y<64 ∧ odd6 x = odd6 y ∧ x≠y','neg (E x) ||| neg (E y)','endC h c x y ok'),
('gone','x : Nat','x<64 ∧ ∀ q ∈ ps, x ∉ root ++ [q.1,q.2]','notD x','Higher.Family.gone h fit x ok'),
('dbl','x s : Nat','x<64 ∧ s<2','neg (D x) ||| pos (slot x s)','dblC h x s ok'),
('pick','xs : List Nat','∀ q ∈ ps, ∃ x ∈ xs, x<64 ∧ x ∈ [q.1,q.2]','lits (fun x => pos (D x)) xs','Higher.Family.pickC fit xs ok'),
('link','a : Nat) (xs : List Nat','a<64 ∧ ∀ q ∈ ps, a ∈ root ++ [q.1,q.2] → ∃ x ∈ xs, x<64 ∧ x ∈ [q.1,q.2]','neg (D a) ||| lits (fun x => pos (D x)) xs','Higher.Family.edgeC fit a xs ok'),
('nth','x y z : Nat','x<64 ∧ y<64 ∧ z<64 ∧ x ∉ root ∧ y ∉ root ∧ z ∉ root ∧ x<y ∧ y<z','notD x ||| (notD y ||| notD z)','noThree h sub4 rootND rootLen x y z ok'),
('loss1','x a : Nat','x ∈ side true ∧ a<2 ∧ k < cost support x','lit support x a','one h lim0 x a ok'),
('loss2','x a y b : Nat','x ∈ side true ∧ a<2 ∧ y ∈ side true ∧ b<2 ∧ x≠y ∧ k < cost support x + cost support y','lit support x a ||| lit support y b','two h lim0 x a y b ok'),
('loss3','x a y b z c : Nat','x ∈ side true ∧ a<2 ∧ y ∈ side true ∧ b<2 ∧ z ∈ side true ∧ c<2 ∧ x≠y ∧ x≠z ∧ y≠z ∧ k < cost support x + cost support y + cost support z','lit support x a ||| (lit support y b ||| lit support z c)','three h lim0 x a y b z c ok'),
('hole','x : Nat','x<64','(pos (slot x 0) ||| pos (slot x 1)) ||| pos (H x)','holeC h x ok'),
('stayc','b : Bool) (i j : Nat','i<32 ∧ 1≤j ∧ j≤10','neg (T b i j) ||| pos (T b (i+1) j)','stay counters ok'),
('firstc','b : Bool) (i x : Nat','next b i x','neg (H x) ||| pos (T b (i+1) 1)','first counters ok'),
('incc','b : Bool) (i j x : Nat','next b i x ∧ 2≤j ∧ j≤10','neg (H x) ||| (neg (T b i (j-1)) ||| pos (T b (i+1) j))','inc counters ok.1 ok.2.1 ok.2.2'),
('capc','b : Bool','True','neg (T b 32 10)','capC h counters b'),
('phasec','x y z : Nat) (sign : Bool','turn x y z','lits neg [x,y,z] ||| lits (if sign then pos else neg) [980+x,980+z]','phaseSix h.good w d x y z ok sign'),
('choose3','x : Nat','inside x','neg x ||| lits pos ((List.range 3).map (ind 1108 x))','chooseC _ _ labels.1 (by decide) ok'),
('choose5','x : Nat','inside x','neg x ||| lits pos ((List.range 5).map (ind 1492 x))','chooseC _ _ labels.2 (by decide) ok'),
('adj3','x y i j : Nat','touches x y ∧ i<3 ∧ j<3 ∧ ¬consecutive 3 i j','neg (ind 1108 x i) ||| neg (ind 1108 y j)','adjacentC _ _ labels.1 h.good ok.1 ok.2.1 ok.2.2.1 ok.2.2.2'),
('adj5','x y i j : Nat','touches x y ∧ i<5 ∧ j<5 ∧ ¬consecutive 5 i j','neg (ind 1492 x i) ||| neg (ind 1492 y j)','adjacentC _ _ labels.2 h.good ok.1 ok.2.1 ok.2.2.1 ok.2.2.2'),
('diff3','x y z i : Nat','turn x y z ∧ i<3','neg (ind 1108 x i) ||| (neg y ||| neg (ind 1108 z i))','differentC _ _ labels.1 h.good ok.1 (by decide) ok.2'),
('diff5','x y z i : Nat','turn x y z ∧ i<5','neg (ind 1492 x i) ||| (neg y ||| neg (ind 1492 z i))','differentC _ _ labels.2 h.good ok.1 (by decide) ok.2'),
('bind','v : Nat) (b : Bool','(v,b) ∈ bindings','if b then pos v else neg v','by cases b <;> simp only [Bool.false_eq_true, if_false, if_true]; · exact negOk (by rw [assigned v false ok]; decide); · exact posOk (assigned v true ok)')
]
def args(s):
 return ' '.join(k.strip().replace('(', '').split(':')[0].strip() for k in s.split(') ('))
f=open('SeedRules.lean','w')
f.write('import SixRootModel\nimport Store4Core\nnamespace TriangleSeed\nopen Wedge Higher Higher.Glued Higher.Six Higher.Forty Higher.Slack\n')
f.write('inductive Rule where\n')
for tag,arg,*_ in R:f.write(f'  | {tag} ({arg})\\n')
# Fix literal newlines below (source generator uses strings with actual newline escapes).
f.write('def Rule.good (fixed root support : List Nat) (ps : Higher.Family.Pairs) (k : Nat) (bindings : List (Nat × Bool)) : Rule → Prop\n')
for tag,arg,good,val,pr in R:f.write(f'  | .{tag} {args(arg)} => {good}\n')
f.write('instance (x y : Nat) : Decidable (touches x y) := by unfold touches inside; infer_instance\ninstance (m i j : Nat) : Decidable (consecutive m i j) := by unfold consecutive; infer_instance\n')
f.write('instance (fixed root support : List Nat) (ps : Higher.Family.Pairs) (k : Nat) (bindings : List (Nat × Bool)) (r : Rule) : Decidable (r.good fixed root support ps k bindings) := by\n  cases r <;> unfold Rule.good <;> infer_instance\n')
f.write('def Rule.val (support : List Nat) : Rule → Nat\n')
for tag,arg,good,val,pr in R:f.write(f'  | .{tag} {args(arg)} => {val}\n')
f.write('''theorem Rule.sound {p : Path} {d w : List Nat} {fixed root support : List Nat} {ps : Higher.Family.Pairs} {k : Nat} {bindings : List (Nat × Bool)}
    (h : Sheet p 6 w d) (c : crossings p=6) (sub : fixed ⊆ d) (sub4 : root ⊆ d) (rootND : root.Nodup) (rootLen : root.length=4)
    (fit : Higher.Family.Fits root ps d) (lim0 : ((side true).map (penalty support w)).sum ≤ k)
    (assigned : ∀ v b, (v,b)∈bindings → model p d w v=b)
    (r : Rule) (ok : r.good fixed root support ps k bindings) : Replay.Sat (model p d w) (r.val support) := by
  change Higher.Glued.Valid (model p d w) (r.val support)
  cases r with
''')
for tag,arg,good,val,pr in R:
 f.write(f'  | {tag} {args(arg)} =>\n    simp only [Rule.good, Rule.val] at ok ⊢\n')
 if tag=='bind':
  f.write('    cases b\n    · exact negOk (by rw [assigned v false ok]; decide)\n    · exact posOk (assigned v true ok)\n')
 else:f.write('    exact '+pr+'\n')
f.write('''inductive SeedTree where
  | leaf (r : Rule)
  | fork (a b : SeedTree)
def SeedTree.store (support : List Nat) : SeedTree → Replay.Store
  | .leaf r => .tip (r.val support)
  | .fork a b => .fork (a.store support) (b.store support)
def SeedTree.checked (fixed root support : List Nat) (ps : Higher.Family.Pairs) (k : Nat) (bindings : List (Nat × Bool)) : SeedTree → Bool
  | .leaf r => decide (r.good fixed root support ps k bindings)
  | .fork a b => a.checked fixed root support ps k bindings && b.checked fixed root support ps k bindings
theorem SeedTree.valid {p : Path} {d w : List Nat} {fixed root support : List Nat} {ps : Higher.Family.Pairs} {k : Nat} {bindings : List (Nat × Bool)}
    (h : Sheet p 6 w d) (c : crossings p=6) (sub : fixed ⊆ d) (sub4 : root ⊆ d) (rootND : root.Nodup) (rootLen : root.length=4)
    (fit : Higher.Family.Fits root ps d) (lim0 : ((side true).map (penalty support w)).sum ≤ k)
    (assigned : ∀ v b, (v,b)∈bindings → model p d w v=b)
    (tree : SeedTree) (ok : tree.checked fixed root support ps k bindings = true) :
    Replay.Claims (model p d w) (tree.store support) := by
  induction tree with
  | leaf r =>
    exact Rule.sound h c sub sub4 rootND rootLen fit lim0 assigned r (of_decide_eq_true ok)
  | fork a b ia ib =>
    have t := Bool.and_eq_true.mp ok
    exact ⟨ia t.1, ib t.2⟩
end TriangleSeed
#print axioms TriangleSeed.SeedTree.valid
'''.replace('Bool.and_eq_true.mp','Bool.and_eq_true_iff.mp'))
f.close()
p=Path('SeedRules.lean');p.write_text(p.read_text().replace('\\n','\n'))
