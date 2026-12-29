import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib
namespace Q7.Orbit012347
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit012347
namespace Cert012347
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert012347
namespace Q7.Orbit012347
open Cert012347
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s31968 : Store4 := (node (node (node (node (node (node (lf 5639) (lf 213327) (lf 5639) (lf 5639)) (node (lf 16103756617378) (lf 23398997036) (lf 16103756617378) (lf 16103756617378)) (node (lf 5984585725245949964) (lf 25538624526) (lf 5984585725245949964) (lf 5984585725245949964)) (lf 34020383437)) (node (node (lf 40705675) (lf 37766672) (lf 40705675) (lf 40705675)) (node (lf 15719492147) (lf 26875039796) (lf 15719492147) (lf 15719492147)) (node (lf 124627) (lf 8175715625236516) (lf 124627) (lf 124627)) (lf 17624594501840)) (node (node (lf 22293011) (lf 11976531532816) (lf 22293011) (lf 22293011)) (node (lf 16017965) (lf 17344989556814) (lf 16017965) (lf 16017965)) (node (lf 128733) (lf 31725246526) (lf 128733) (lf 128733)) (lf 34560407285)) (node (node (lf 8139281) (lf 12528165349406) (lf 8139281) (lf 8139281)) (node (lf 30791799493) (lf 12937530972168) (lf 30791799493) (lf 30791799493)) (lf 29150759) (lf 211229))) (node (node (node (lf 6836920372497540) (lf 212315) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 10562741395015692) (lf 7472853885685804) (lf 10562741395015692) (lf 10562741395015692)) (node (lf 6020121941324106766) (lf 22855832596) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 17075330639)) (node (node (lf 4866635141830415366) (lf 51199006) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 10915272581735446) (lf 27428165686) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 45651) (lf 27960844326) (lf 45651) (lf 45651)) (lf 15729994293)) (node (node (lf 14429715) (lf 7047752515075096) (lf 14429715) (lf 14429715)) (node (lf 17062723127) (lf 108044) (lf 17062723127) (lf 17062723127)) (node (lf 64093) (lf 67229804) (lf 64093) (lf 64093)) (lf 9024618900871388)) (node (node (lf 5263725831013024772) (lf 8878989950086174) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 54365831) (lf 8175711867140104) (lf 54365831) (lf 54365831)) (lf 16270021161) (lf 197931))) (node (node (node (lf 37556871) (lf 213361) (lf 37556871) (lf 37556871)) (node (lf 14914706987) (lf 24473267246) (lf 14914706987) (lf 14914706987)) (node (lf 8389164117101710) (lf 8597925945964564) (lf 8389164117101710) (lf 8389164117101710)) (lf 34288291535)) (node (node (lf 27829026447) (lf 99892) (lf 27829026447) (lf 27829026447)) (node (lf 48059033) (lf 66123834) (lf 48059033) (lf 48059033)) (node (lf 111255) (lf 26351274026) (lf 111255) (lf 111255)) (lf 66973427)) (node (node (lf 40185493) (lf 26883428376) (lf 40185493) (lf 40185493)) (node (lf 34276212407) (lf 34415134756) (lf 34276212407) (lf 34276212407)) (node (lf 117443) (lf 17623371272242) (lf 117443) (lf 117443)) (lf 34560929471)) (node (node (lf 24607805063) (lf 41480222) (lf 24607805063) (lf 24607805063)) (node (lf 28104298121) (lf 13491852301324) (lf 28104298121) (lf 28104298121)) (lf 29153899) (lf 214327))) (node (node (node (lf 27017941639) (lf 211325) (lf 27017941639) (lf 27017941639)) (node (lf 16380782793894) (lf 34136980526) (lf 16380782793894) (lf 16380782793894)) (node (lf 28105872017) (lf 17615046071332) (lf 28105872017) (lf 28105872017)) (lf 25303962933328)) (node (node (lf 21242377) (lf 62971939) (lf 21242377) (lf 21242377)) (node (lf 5660817756472759322) (lf 32264740936) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 23368217) (lf 25548061746) (lf 23368217) (lf 23368217)) (lf 32302651)) (node (node (lf 16001549) (lf 6415121812836382) (lf 16001549) (lf 16001549)) (node (lf 67470015) (lf 16246163167282) (lf 67470015) (lf 67470015)) (node (lf 30722629) (lf 17623374417982) (lf 30722629) (lf 30722629)) (lf 17695063007424)) (node (node (lf 31317118601) (lf 8949360036965416) (lf 31317118601) (lf 31317118601)) (node (lf 20747787) (lf 13081949796364) (lf 20747787) (lf 20747787)) (lf 121453) (lf 200005)))) (node (node (node (node (lf 75397) (lf 221519) (lf 75397) (lf 75397)) (node (lf 88621) (lf 14591636564012) (lf 88621) (lf 88621)) (node (lf 28105348805) (lf 8386131711779854) (lf 28105348805) (lf 28105348805)) (lf 34019330733)) (node (node (lf 53302923) (lf 11566789447704) (lf 53302923) (lf 53302923)) (node (lf 8201194005) (lf 62971956) (lf 8201194005) (lf 8201194005)) (node (lf 6128983214411523140) (lf 7331428127767588) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 65923827)) (node (node (lf 13904389) (lf 37778448) (lf 13904389) (lf 13904389)) (node (lf 34007775917) (lf 33878505556) (lf 34007775917) (lf 34007775917)) (node (lf 108235) (lf 31726819396) (lf 108235) (lf 108235)) (lf 34023008957)) (node (node (lf 83491) (lf 14177439082526) (lf 83491) (lf 83491)) (node (lf 30791797381) (lf 22315813896) (lf 30791797381) (lf 30791797381)) (lf 61197991) (lf 218397))) (node (node (node (lf 9705989) (lf 220075) (lf 9705989) (lf 9705989)) (node (lf 31859235493) (lf 27425544236) (lf 31859235493) (lf 31859235493)) (node (lf 32132931275) (lf 25271760916) (lf 32132931275) (lf 32132931275)) (lf 6597710796861000750)) (node (node (lf 21378702983) (lf 23128205356) (lf 21378702983) (lf 21378702983)) (node (lf 48064167) (lf 47771702) (lf 48064167) (lf 48064167)) (node (lf 45591) (lf 67193894) (lf 45591) (lf 45591)) (lf 17350255036628)) (node (node (lf 41759383) (lf 7470652178059288) (lf 41759383) (lf 41759383)) (node (lf 8471211567) (lf 67216908) (lf 8471211567) (lf 8471211567)) (node (lf 33880910028) (lf 6697973865543730) (lf 33880910028) (lf 33880910028)) (lf 8918858818762940)) (node (node (lf 15691170269858) (lf 41448478) (lf 15691170269858) (lf 15691170269858)) (node (lf 14114132549) (lf 38807564) (lf 14114132549) (lf 14114132549)) (lf 32407670473) (lf 211245))) (node (node (node (lf 52240007) (lf 219505) (lf 52240007) (lf 52240007)) (node (lf 10633247847109646) (lf 23385371694) (lf 10633247847109646) (lf 10633247847109646)) (node (lf 10892384785) (lf 8386957150813204) (lf 10892384785) (lf 10892384785)) (lf 8953355324476622)) (node (node (lf 7259959083474570) (lf 51211318) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 47796376) (lf 27699223616) (lf 47796376) (lf 47796376)) (node (lf 114375) (lf 67195946) (lf 114375) (lf 114375)) (lf 64868023)) (node (node (lf 56963721) (lf 27688737816) (lf 56963721) (lf 56963721)) (node (lf 25683648159) (lf 34415135782) (lf 25683648159) (lf 25683648159)) (node (lf 118467) (lf 8316593774820412) (lf 118467) (lf 118467)) (lf 34291441343)) (node (node (lf 8104385361822854) (lf 23129511976) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 31325522569) (lf 49313804) (lf 31325522569) (lf 31325522569)) (lf 32298539) (lf 212283))) (node (node (node (lf 27015844485) (lf 217469) (lf 27015844485) (lf 27015844485)) (node (lf 91699) (lf 47737908) (lf 91699) (lf 91699)) (node (lf 32401365649) (lf 27960320036) (lf 32401365649) (lf 32401365649)) (lf 34557255405)) (node (node (lf 27955371144) (lf 61475) (lf 27955371144) (lf 27955371144)) (node (lf 17070651) (lf 27702369356) (lf 17070651) (lf 17070651)) (node (lf 56988313) (lf 31990537266) (lf 56988313) (lf 56988313)) (lf 66451179)) (node (node (lf 5155429569463331854) (lf 11566109970462) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 35395) (lf 16795921606716) (lf 35395) (lf 35395)) (node (lf 64344805) (lf 17623375990852) (lf 64344805) (lf 64344805)) (lf 206083)) (node (node (lf 61166217) (lf 25813876776) (lf 61166217) (lf 61166217)) (node (lf 61710027) (lf 34409052172) (lf 61710027) (lf 61710027)) (lf 16805829165) (lf 211273)))) (node (node (node (node (lf 75399) (lf 217429) (lf 75399) (lf 75399)) (node (lf 8199099917) (lf 24472742956) (lf 8199099917) (lf 8199099917)) (node (lf 16245767640260) (lf 8390117441460238) (lf 16245767640260) (lf 16245767640260)) (lf 8882986311862444)) (node (node (lf 20193805) (lf 39880216) (lf 20193805) (lf 20193805)) (node (lf 10840916898629652) (lf 32243769396) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 29181184661) (lf 17623367602212) (lf 29181184661) (lf 29181184661)) (lf 8813030826419378)) (node (node (lf 28628560517) (lf 28491950096) (lf 28628560517) (lf 28628560517)) (node (lf 66157228) (lf 34154282096) (lf 66157228) (lf 66157228)) (node (lf 104091) (lf 31998401616) (lf 104091) (lf 104091)) (lf 34560404157)) (node (node (lf 84643) (lf 17475986548766) (lf 84643) (lf 84643)) (node (lf 8036632260609156) (lf 27952979976) (lf 8036632260609156) (lf 8036632260609156)) (lf 64868007) (lf 215327))) (node (node (node (lf 43324037) (lf 207209) (lf 43324037) (lf 43324037)) (node (lf 31724755626) (lf 33868019756) (lf 31724755626) (lf 31724755626)) (node (lf 32132404935) (lf 67184660) (lf 32132404935) (lf 32132404935)) (lf 34288819943)) (node (node (lf 27824824975) (lf 45172268) (lf 27824824975) (lf 27824824975)) (node (lf 50163351) (lf 17480549957690) (lf 50163351) (lf 50163351)) (node (lf 60999) (lf 6697972254930982) (lf 60999) (lf 60999)) (lf 17350255036628)) (node (node (lf 48049811) (lf 23393754136) (lf 48049811) (lf 48049811)) (node (lf 17062196783) (lf 16787446998548) (lf 17062196783) (lf 17062196783)) (node (lf 114383) (lf 8597929972496434) (lf 114383) (lf 114383)) (lf 13449173917023294)) (node (node (lf 85543) (lf 25811255326) (lf 85543) (lf 85543)) (node (lf 5912387943877872708) (lf 12941289080844) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 32407669417) (lf 216367))) (node (node (node (lf 70153) (lf 211321) (lf 70153) (lf 70153)) (node (lf 25681548943) (lf 26889195566) (lf 25681548943) (lf 25681548943)) (node (lf 15187876425) (lf 17623363407892) (lf 15187876425) (lf 15187876425)) (lf 8953355323415726)) (node (node (lf 2285640201) (lf 51216448) (lf 2285640201) (lf 2285640201)) (node (lf 8471737899) (lf 32262643776) (lf 8471737899) (lf 8471737899)) (node (lf 102039) (lf 6697972791801898) (lf 102039) (lf 102039)) (lf 25854794590296)) (node (node (lf 30235) (lf 8951419473799192) (lf 30235) (lf 30235)) (node (lf 13219822918814) (lf 55409726) (lf 13219822918814) (lf 13219822918814)) (node (lf 120483) (lf 7331843665856572) (lf 120483) (lf 120483)) (lf 9024756338244798)) (node (node (lf 5513169417) (lf 23397948456) (lf 5513169417) (lf 5513169417)) (node (lf 8177645701663940) (lf 60870668) (lf 8177645701663940) (lf 8177645701663940)) (lf 62248651) (lf 220475))) (node (node (node (lf 27022140041) (lf 211867) (lf 27022140041) (lf 27022140041)) (node (lf 15450533427) (lf 29748) (lf 15450533427) (lf 15450533427)) (node (lf 16520780028048) (lf 32792176676) (lf 16520780028048) (lf 16520780028048)) (lf 34557255377)) (node (node (lf 4938833749578622995) (lf 66143868) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 16793237045) (lf 33876408396) (lf 16793237045) (lf 16793237045)) (node (lf 42571) (lf 26355992636) (lf 42571) (lf 42571)) (lf 129661)) (node (node (lf 15277104901262) (lf 8948671500015646) (lf 15277104901262) (lf 15277104901262)) (node (lf 100933) (lf 16797532743742) (lf 100933) (lf 100933)) (node (lf 62245573) (lf 17624997095532) (lf 62245573) (lf 62245573)) (lf 198921)) (node (node (lf 7931188747) (lf 27692932136) (lf 7931188747) (lf 7931188747)) (node (lf 105037) (lf 34414305292) (lf 105037) (lf 105037)) (lf 6561611424266754092) (lf 218441)))) (node (node (node (node (lf 83595) (lf 214359) (lf 83595) (lf 83595)) (node (lf 14645746213) (lf 45118508) (lf 14645746213) (lf 14645746213)) (node (lf 106063) (lf 6625951826855956) (lf 106063) (lf 106063)) (lf 8882986310277292)) (node (node (lf 4830535838627795972) (lf 13426109218846) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 8470160935) (lf 17479207777334) (lf 8470160935) (lf 8470160935)) (node (lf 7755433910044820) (lf 6696735304340518) (lf 7755433910044820) (lf 7755433910044820)) (lf 16808995381)) (node (node (lf 28493292676) (lf 34129116176) (lf 28493292676) (lf 28493292676)) (node (lf 8740697631) (lf 17349552959600) (lf 8740697631) (lf 8740697631)) (node (lf 32815701) (lf 32810002536) (lf 32815701) (lf 32815701)) (lf 34021432029)) (node (node (lf 84517) (lf 7260508821941278) (lf 84517) (lf 84517)) (node (lf 54366919) (lf 67178504) (lf 54366919) (lf 54366919)) (lf 16270021223) (lf 197927))) (node (node (node (lf 51726981) (lf 209261) (lf 51726981) (lf 51726981)) (node (lf 8468059687) (lf 23369115694) (lf 8468059687) (lf 8468059687)) (node (lf 8389164252632262) (lf 17616115622932) (lf 8389164252632262) (lf 8389164252632262)) (lf 34288819887)) (node (node (lf 27829018251) (lf 51207214) (lf 27829018251) (lf 27829018251)) (node (lf 25683650199) (lf 54041658) (lf 25683650199) (lf 25683650199)) (node (lf 111315) (lf 8177090283216934) (lf 111315) (lf 111315)) (lf 33354359)) (node (node (lf 6414433838244998) (lf 12527377345560) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 17062194719) (lf 55396388) (lf 17062194719) (lf 17062194719)) (node (lf 6381115388755739682) (lf 8386961177345074) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 34560931575)) (node (node (lf 5299825134215644166) (lf 27421874206) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 28104298181) (lf 12941557517324) (lf 28104298181) (lf 28104298181)) (lf 16524007557288) (lf 219445))) (node (node (node (lf 4758337232222555140) (lf 217465) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 32128196263) (lf 28499814446) (lf 32128196263) (lf 32128196263)) (node (lf 28105874121) (lf 22860026916) (lf 28105874121) (lf 28105874121)) (lf 15195757137)) (node (node (lf 10876100105) (lf 55617571) (lf 10876100105) (lf 10876100105)) (node (lf 5658706694147429402) (lf 17343110508608) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 23374409) (lf 8316591358901290) (lf 23374409) (lf 23374409)) (lf 128635)) (node (node (lf 21247108234) (lf 34131213336) (lf 21247108234) (lf 21247108234)) (node (lf 17480430476446) (lf 61980268) (lf 17480430476446) (lf 17480430476446)) (node (lf 117349) (lf 17624179203132) (lf 117349) (lf 117349)) (lf 34560932545)) (node (node (lf 20354934523912) (lf 16515252381736) (lf 20354934523912) (lf 20354934523912)) (node (lf 8177645701663880) (lf 131084) (lf 8177645701663880) (lf 8177645701663880)) (lf 62772907) (lf 215361))) (node (node (node (lf 7048439726935172) (lf 219519) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 16654588003474) (lf 25801293876) (lf 16654588003474) (lf 16654588003474)) (node (lf 58963) (lf 17616119817252) (lf 58963) (lf 58963)) (lf 17624595028200)) (node (node (lf 47001235) (lf 20438855696) (lf 47001235) (lf 47001235)) (node (lf 17070645) (lf 32266313806) (lf 17070645) (lf 17070645)) (node (lf 6237280849675981850) (lf 31993158716) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 13378667733366844)) (node (node (lf 7824008685366414) (lf 6767377853209630) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 5840189336398889988) (lf 34421659731) (lf 5840189336398889988) (lf 5840189336398889988)) (lf 60132005) (lf 212243)) (node (node (lf 31587130027) (lf 33866971176) (lf 31587130027) (lf 31587130027)) (node (lf 14651005453) (lf 34422184972) (lf 14651005453) (lf 14651005453)) (lf 34019333805) (lf 216397))))) (node (node (node (node (node (lf 4650039322884967428) (lf 215375) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 8245123388097674) (lf 23100680236) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 5984586550283113484) (lf 27954552846) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 34020383405)) (node (node (lf 44899979) (lf 42803216) (lf 44899979) (lf 44899979)) (node (lf 7126927893) (lf 53516340) (lf 7126927893) (lf 7126927893)) (node (lf 108179) (lf 8316453114640420) (lf 108179) (lf 108179)) (lf 30729779)) (node (node (lf 13906453) (lf 23391656976) (lf 13906453) (lf 13906453)) (node (lf 16793233965) (lf 8954175500646478) (lf 16793233965) (lf 16793233965)) (node (lf 113307) (lf 31993683006) (lf 113307) (lf 113307)) (lf 34560407277)) (node (node (lf 12817) (lf 21221632030) (lf 12817) (lf 12817)) (node (lf 28641168005) (lf 34395396104) (lf 28641168005) (lf 28641168005)) (lf 62771943) (lf 212253))) (node (node (node (lf 68101) (lf 215387) (lf 68101) (lf 68101)) (node (lf 25412589221) (lf 26888671276) (lf 25412589221) (lf 25412589221)) (node (lf 6020685853485732878) (lf 6274520420209684) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 17075330607)) (node (node (lf 21378702987) (lf 13216730873896) (lf 21378702987) (lf 21378702987)) (node (lf 10915271640894486) (lf 27696602166) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 48729) (lf 31182082086) (lf 48729) (lf 48729)) (lf 6705727163172169780)) (node (node (lf 14433815) (lf 7469964983286808) (lf 14433815) (lf 14433815)) (node (lf 8740691487) (lf 114188) (lf 8740691487) (lf 8740691487)) (node (lf 58043085) (lf 32811575406) (lf 58043085) (lf 58043085)) (lf 9024618900871356)) (node (node (lf 23264053893) (lf 8949358694788126) (lf 23264053893) (lf 23264053893)) (node (lf 60657287) (lf 17617723096072) (lf 60657287) (lf 60657287)) (lf 15194165801) (lf 199979))) (node (node (node (lf 43848327) (lf 215409) (lf 43848327) (lf 43848327)) (node (lf 14910510607) (lf 12530330135598) (lf 14910510607) (lf 14910510607)) (node (lf 107089) (lf 17617457805332) (lf 107089) (lf 107089)) (lf 34288291503)) (node (node (lf 6132957785691270) (lf 47737891) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 50680473) (lf 66649146) (lf 50680473) (lf 50680473)) (node (lf 108231) (lf 31183130666) (lf 108231) (lf 108231)) (lf 64874167)) (node (node (lf 40185481) (lf 27420301336) (lf 40185481) (lf 40185481)) (node (lf 25954180767) (lf 34418280484) (lf 25954180767) (lf 25954180767)) (node (lf 117411) (lf 17623908145202) (lf 117411) (lf 117411)) (lf 34560925375)) (node (node (lf 31052357287) (lf 33864349726) (lf 31052357287) (lf 31052357287)) (node (lf 31327621829) (lf 16240641856524) (lf 31327621829) (lf 31327621829)) (lf 28628555) (lf 219447))) (node (node (node (lf 27022135943) (lf 212349) (lf 27022135943) (lf 27022135943)) (node (lf 16378768215182) (lf 17340694589486) (lf 16378768215182) (lf 16378768215182)) (node (lf 32401366673) (lf 23933772836) (lf 32401366673) (lf 32401366673)) (lf 25303962931280)) (node (node (lf 28089589385) (lf 62998128) (lf 28089589385) (lf 28089589385)) (node (lf 96829) (lf 52490312) (lf 96829) (lf 96829)) (node (lf 31765017) (lf 27963990066) (lf 31765017) (lf 31765017)) (lf 32298555)) (node (node (lf 9998691924977676) (lf 11566093717534) (lf 9998691924977676) (lf 9998691924977676)) (node (lf 67470013) (lf 34415141938) (lf 67470013) (lf 67470013)) (node (lf 30722597) (lf 17624179727422) (lf 30722597) (lf 30722597)) (lf 34560669888)) (node (node (lf 44386953) (lf 13766462829608) (lf 44386953) (lf 44386953)) (node (lf 54368971) (lf 13494268229644) (lf 54368971) (lf 54368971)) (lf 16806894157) (lf 202053)))) (node (node (node (node (lf 83589) (lf 211285) (lf 83589) (lf 83589)) (node (lf 8199099941) (lf 45115436) (lf 8199099941) (lf 8199099941)) (node (lf 31864494789) (lf 8386818906552334) (lf 31864494789) (lf 31864494789)) (lf 31869737645)) (node (node (lf 13904191757451) (lf 21917362200) (lf 13904191757451) (lf 13904191757451)) (node (lf 15719492133) (lf 61492) (lf 15719492133) (lf 15719492133)) (node (lf 6128138514200037396) (lf 17617730436132) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 64349875)) (node (node (lf 22292997) (lf 25807585296) (lf 22292997) (lf 22292997)) (node (lf 50428588) (lf 34146942036) (lf 50428588) (lf 50428588)) (node (lf 128723) (lf 67209284) (lf 128723) (lf 128723)) (lf 34023004861)) (node (node (lf 18979) (lf 41445406) (lf 18979) (lf 18979)) (node (lf 8036632798268098) (lf 22852686856) (lf 8036632798268098) (lf 8036632798268098)) (lf 64872167) (lf 220445))) (node (node (node (lf 18094597) (lf 197987) (lf 18094597) (lf 18094597)) (node (lf 25278370980) (lf 28499290156) (lf 25278370980) (lf 25278370980)) (node (lf 32132931271) (lf 25540197396) (lf 32132931271) (lf 32132931271)) (lf 34288819947)) (node (node (lf 23526186631) (lf 12530072972332) (lf 23526186631) (lf 23526186631)) (node (lf 48064151) (lf 33870641206) (lf 48064151) (lf 48064151)) (node (lf 42567) (lf 6626916315456550) (lf 42567) (lf 42567)) (lf 33887216868)) (node (node (lf 40185479) (lf 22588444696) (lf 40185479) (lf 40185479)) (node (lf 8471211551) (lf 14521860114452) (lf 8471211551) (lf 8471211551)) (node (lf 48719) (lf 7331292567861298) (lf 48719) (lf 48719)) (lf 9024618093459644)) (node (node (lf 8033879178167428) (lf 21237888030) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 10890807817) (lf 34398545932) (lf 10890807817) (lf 10890807817)) (lf 32407670441) (lf 216365))) (node (node (node (lf 43855495) (lf 210291) (lf 43855495) (lf 43855495)) (node (lf 10633247847107598) (lf 17478134035502) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 15187877449) (lf 8598063384919060) (lf 15187877449) (lf 15187877449)) (lf 8953355324476590)) (node (node (lf 7259959083474566) (lf 83514) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 25817600152) (lf 28504533056) (lf 25817600152) (lf 25817600152)) (node (lf 126687) (lf 6626916852327466) (lf 126687) (lf 126687)) (lf 17487962426550)) (node (node (lf 14863981684872) (lf 28494047256) (lf 14863981684872) (lf 14863981684872)) (node (lf 34275684015) (lf 55399466) (lf 34275684015) (lf 34275684015)) (node (lf 118435) (lf 8386962519522364) (lf 118435) (lf 118435)) (lf 34290392767)) (node (node (lf 8104935117636742) (lf 11842330056744) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 31329723081) (lf 49839116) (lf 31329723081) (lf 31329723081)) (lf 28087851) (lf 215355))) (node (node (node (lf 27017941637) (lf 219517) (lf 27017941637) (lf 27017941637)) (node (lf 7933291059) (lf 16517131430964) (lf 7933291059) (lf 7933291059)) (node (lf 32401363601) (lf 31181557796) (lf 32401363601) (lf 32401363601)) (lf 32409246417)) (node (node (lf 54600334) (lf 83576) (lf 54600334) (lf 54600334)) (node (lf 16794286651) (lf 28507678796) (lf 16794286651) (lf 16794286651)) (node (lf 47691) (lf 32795846706) (lf 47691) (lf 47691)) (lf 66975475)) (node (node (lf 25677346455) (lf 8948396622106654) (lf 25677346455) (lf 25677346455)) (node (lf 101059) (lf 34418292796) (lf 101059) (lf 101059)) (node (lf 61196997) (lf 17624989755472) (lf 61196997) (lf 61196997)) (lf 209815)) (node (node (lf 15965644998792) (lf 8457466018824232) (lf 15965644998792) (lf 15965644998792)) (node (lf 54367883) (lf 13494536666124) (lf 54367883) (lf 54367883)) (lf 6561611630829422636) (lf 213321)))) (node (node (node (node (lf 83591) (lf 218453) (lf 83591) (lf 83591)) (node (lf 14645746219) (lf 8949360573836332) (lf 14645746219) (lf 14645746219)) (node (lf 16247379040970) (lf 17624167144462) (lf 16247379040970) (lf 16247379040970)) (lf 8460567284127916)) (node (node (lf 10346570253) (lf 51195928) (lf 10346570253) (lf 10346570253)) (node (lf 10844766129644564) (lf 13218583966774) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 32940337813) (lf 17624172911652) (lf 32940337813) (lf 32940337813)) (lf 125557)) (node (node (lf 20440228996) (lf 32250060816) (lf 20440228996) (lf 20440228996)) (node (lf 97855) (lf 66123896) (lf 97855) (lf 97855)) (node (lf 128667) (lf 67215440) (lf 128667) (lf 128667)) (lf 34560400093)) (node (node (lf 85667) (lf 12528166399006) (lf 85667) (lf 85667)) (node (lf 8036632797480068) (lf 31174217736) (lf 8036632797480068) (lf 8036632797480068)) (lf 60657319) (lf 217375))) (node (node (node (lf 51712645) (lf 209257) (lf 51712645) (lf 51712645)) (node (lf 16243074880676) (lf 34136456236) (lf 16243074880676) (lf 16243074880676)) (node (lf 27836386959) (lf 6626913899537428) (lf 27836386959) (lf 27836386959)) (lf 32409243343)) (node (node (lf 27829019279) (lf 51206188) (lf 27829019279) (lf 27829019279)) (node (lf 64847543) (lf 52465722) (lf 64847543) (lf 64847543)) (node (lf 36375) (lf 8175715893671974) (lf 36375) (lf 36375)) (lf 33887209684)) (node (node (lf 41758343) (lf 39872536) (lf 41758343) (lf 41758343)) (node (lf 17062196767) (lf 16795911120916) (lf 17062196767) (lf 17062196767)) (node (lf 130783) (lf 17617465669682) (lf 130783) (lf 130783)) (lf 13449173914926142)) (node (node (lf 7394316839) (lf 13215377424414) (lf 7394316839) (lf 7394316839)) (node (lf 5911824443228325896) (lf 16239836547084) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 31332864681) (lf 211253))) (node (node (node (lf 9808646663) (lf 213369) (lf 9808646663) (lf 9808646663)) (node (lf 32128196267) (lf 27426068526) (lf 32128196267) (lf 32128196267)) (node (lf 10891858449) (lf 17624168717332) (lf 10891858449) (lf 10891858449)) (lf 8953285932850350)) (node (node (lf 4464141) (lf 52528712) (lf 4464141) (lf 4464141)) (node (lf 8202774059) (lf 50393152) (lf 8202774059) (lf 8202774059)) (node (lf 126615) (lf 8316453919946794) (lf 126615) (lf 126615)) (lf 13237654830239832)) (node (node (lf 15482395) (lf 32252157976) (lf 15482395) (lf 15482395)) (node (lf 17480567057582) (lf 58555454) (lf 17480567057582) (lf 17480567057582)) (node (lf 124611) (lf 8176268602279996) (lf 124611) (lf 124611)) (lf 9024755801373886)) (node (node (lf 14103629349) (lf 8948810281147432) (lf 14103629349) (lf 14103629349)) (node (lf 7614145052117128) (lf 61921292) (lf 7614145052117128) (lf 7614145052117128)) (lf 62248619) (lf 209815))) (node (node (node (lf 27022144137) (lf 213375) (lf 27022144137) (lf 27022144137)) (node (lf 32662972051) (lf 31487028) (lf 32662972051) (lf 32662972051)) (node (lf 16520780026000) (lf 67192868) (lf 16520780026000) (lf 16520780026000)) (lf 32408720081)) (node (node (lf 39660179) (lf 66160252) (lf 39660179) (lf 39660179)) (node (lf 16021037) (lf 34144844876) (lf 16021037) (lf 16021037)) (node (lf 63059) (lf 27966611516) (lf 63059) (lf 63059)) (lf 16807942717)) (node (node (lf 15281266963606) (lf 11978409008158) (lf 15281266963606) (lf 15281266963606)) (node (lf 11428729413) (lf 34415148094) (lf 11428729413) (lf 11428729413)) (node (lf 62245541) (lf 17624997619822) (lf 62245541) (lf 62245541)) (lf 206089)) (node (node (lf 5372023466279846922) (lf 28498241576) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 14649955853) (lf 34420609036) (lf 14649955853) (lf 14649955853)) (lf 6561611630827837484) (lf 211277)))) (node (node (node (node (lf 99979) (lf 217431) (lf 99979) (lf 99979)) (node (lf 14641547789) (lf 23116936236) (lf 14641547789) (lf 14641547789)) (node (lf 14919441995) (lf 8174064210298900) (lf 14919441995) (lf 14919441995)) (lf 122479)) (node (node (lf 73231) (lf 41436702) (lf 73231) (lf 73231)) (node (lf 8470160919) (lf 25817546806) (lf 8470160919) (lf 8470160919)) (node (lf 8600134121530516) (lf 17615046595622) (lf 8600134121530516) (lf 8600134121530516)) (lf 16271067701)) (node (node (lf 28494080644) (lf 5921852599843864) (lf 28494080644) (lf 28494080644)) (node (lf 17062723131) (lf 58527752) (lf 17062723131) (lf 17062723131)) (node (lf 47701) (lf 67227752) (lf 47701) (lf 47701)) (lf 34021431997)) (node (node (lf 7125357093) (lf 24469072926) (lf 7125357093) (lf 7125357093)) (node (lf 60658375) (lf 17616112477192) (lf 60658375) (lf 60658375)) (lf 16267923017) (lf 200999))) (node (node (node (lf 13491068014725) (lf 205711) (lf 13491068014725) (lf 13491068014725)) (node (lf 6319525391) (lf 45639726) (lf 6319525391) (lf 6319525391)) (node (lf 7825252091006094) (lf 6697969839011860) (lf 7825252091006094) (lf 7825252091006094)) (lf 32409231023)) (node (node (lf 23529856647) (lf 26659) (lf 23529856647) (lf 23529856647)) (node (lf 8668436843023510) (lf 55617594) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 114393) (lf 23935345706) (lf 114393) (lf 114393)) (lf 31780455)) (node (node (lf 78361) (lf 14588952212504) (lf 78361) (lf 78361)) (node (lf 17062190623) (lf 58542116) (lf 17062190623) (lf 17062190623)) (node (lf 118501) (lf 17617734106162) (lf 118501) (lf 118501)) (lf 34560931567)) (node (node (lf 24607806119) (lf 27690310686) (lf 24607806119) (lf 24607806119)) (node (lf 31325523653) (lf 34403273740) (lf 31325523653) (lf 31325523653)) (lf 16042568028328) (lf 220469))) (node (node (node (lf 20573393543) (lf 219513) (lf 20573393543) (lf 20573393543)) (node (lf 32123997839) (lf 32257925166) (lf 32123997839) (lf 32123997839)) (node (lf 32401366733) (lf 6274522567693348) (lf 32401366733) (lf 32401366733)) (lf 15195755089)) (node (node (lf 4463113) (lf 55658068) (lf 4463113) (lf 4463113)) (node (lf 5660817894048293930) (lf 27432884296) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 31765077) (lf 17617732009002) (lf 31765077) (lf 31765077)) (lf 33356411)) (node (node (lf 10765) (lf 8882974874460184) (lf 10765) (lf 10765)) (node (lf 98881) (lf 131283) (lf 98881) (lf 98881)) (node (lf 28627557) (lf 17624984512572) (lf 28627557) (lf 28627557)) (lf 34560926401)) (node (node (lf 44388005) (lf 22580062248) (lf 44388005) (lf 44388005)) (node (lf 8177645701662856) (lf 12943168136204) (lf 8177645701662856) (lf 8177645701662856)) (lf 65918635) (lf 217409))) (node (node (node (lf 11278859) (lf 221567) (lf 11278859) (lf 11278859)) (node (lf 32527697042) (lf 17343110479924) (lf 32527697042) (lf 32527697042)) (node (lf 42515) (lf 6697971986495524) (lf 42515) (lf 42515)) (lf 16593399697616)) (node (node (lf 47003283) (lf 21244165136) (lf 47003283) (lf 47003283)) (node (lf 16794286645) (lf 54063182) (lf 16794286645) (lf 16794286645)) (node (lf 114397) (lf 32798468156) (lf 114397) (lf 114397)) (lf 13378667731269692)) (node (node (lf 15897) (lf 23395327006) (lf 15897) (lf 15897)) (node (lf 5840189336935760900) (lf 34422185043) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 8601235784829092) (lf 214297)) (node (node (lf 31586604683) (lf 34135407656) (lf 31586604683) (lf 31586604683)) (node (lf 14649952781) (lf 34423760908) (lf 14649952781) (lf 14649952781)) (lf 31871310509) (lf 218445))))) (node (node (node (node (node (lf 69253) (lf 216399) (lf 69253) (lf 69253)) (node (lf 16103487915146) (lf 13766999697452) (lf 16103487915146) (lf 16103487915146)) (node (lf 5984586549879670796) (lf 67181582) (lf 5984586549879670796) (lf 5984586549879670796)) (lf 32408705709)) (node (node (lf 53288587) (lf 37783056) (lf 53288587) (lf 53288587)) (node (lf 15717393957) (lf 54041652) (lf 15717393957) (lf 15717393957)) (node (lf 109141) (lf 8597928093448228) (lf 109141) (lf 109141)) (lf 6669628066400871474)) (node (node (lf 22295061) (lf 37775376) (lf 22295061) (lf 22295061)) (node (lf 32799285) (lf 32267886676) (lf 32799285) (lf 32799285)) (node (lf 114379) (lf 32798992446) (lf 114379) (lf 114379)) (lf 34560407229)) (node (node (lf 33305) (lf 13215362738206) (lf 33305) (lf 33305)) (node (lf 30791801541) (lf 19094576136) (lf 30791801541) (lf 30791801541)) (lf 64869095) (lf 215325))) (node (node (node (lf 3412485) (lf 218459) (lf 3412485) (lf 3412485)) (node (lf 31855040165) (lf 8458016311513132) (lf 31855040165) (lf 31855040165)) (node (lf 6020685853485730830) (lf 8596688995374100) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 15195741743)) (node (node (lf 23526186635) (lf 44123688) (lf 23526186635) (lf 23526186635)) (node (lf 10915272581729302) (lf 28501911606) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 45639) (lf 31718955046) (lf 45639) (lf 45639)) (lf 34021435093)) (node (node (lf 14429703) (lf 21246262296) (lf 14429703) (lf 14429703)) (node (lf 17062723119) (lf 28366627852) (lf 17062723119) (lf 17062723119)) (node (lf 66435797) (lf 67230830) (lf 66435797) (lf 66435797)) (lf 9024618900863164)) (node (node (lf 30781295237) (lf 13215362741278) (lf 30781295237) (lf 30781295237)) (node (lf 8106588688450694) (lf 8177086256685064) (lf 8106588688450694) (lf 8106588688450694)) (lf 16267907625) (lf 207147))) (node (node (node (lf 52236935) (lf 216433) (lf 52236935) (lf 52236935)) (node (lf 14910508559) (lf 13217510224942) (lf 14910508559) (lf 14910508559)) (node (lf 10892384841) (lf 7331425980283924) (lf 10892384841) (lf 10892384841)) (lf 32138698415)) (node (node (lf 7258857692533894) (lf 47793718) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 50425000) (lf 26893914176) (lf 50425000) (lf 50425000)) (node (lf 126675) (lf 31720003626) (lf 126675) (lf 126675)) (lf 66973415)) (node (node (lf 40184457) (lf 8458288505067544) (lf 40184457) (lf 40184457)) (node (lf 34276212399) (lf 58543142) (lf 34276212399) (lf 34276212399)) (node (lf 120551) (lf 17624981891122) (lf 120551) (lf 120551)) (lf 34291445487)) (node (node (lf 6415535501558918) (lf 34132786206) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 28104297097) (lf 16790399767564) (lf 28104297097) (lf 28104297097)) (lf 28628523) (lf 220471))) (node (node (node (lf 20573393541) (lf 213919) (lf 20573393541) (lf 20573393541)) (node (lf 16380782793870) (lf 8954171205679150) (lf 16380782793870) (lf 16380782793870)) (node (lf 32401365705) (lf 25275955236) (lf 32401365705) (lf 32401365705)) (lf 25303962406992)) (node (node (lf 38083720) (lf 62971971) (lf 38083720) (lf 38083720)) (node (lf 8740173365) (lf 33875359816) (lf 8740173365) (lf 8740173365)) (node (lf 56994505) (lf 31185227826) (lf 56994505) (lf 56994505)) (lf 66976507)) (node (node (lf 81439) (lf 6766965536346142) (lf 81439) (lf 81439)) (node (lf 34410429628) (lf 34418287666) (lf 34410429628) (lf 34410429628)) (node (lf 26511909) (lf 17624985036862) (lf 26511909) (lf 26511909)) (lf 34560663744)) (node (node (lf 61166245) (lf 44069928) (lf 61166245) (lf 61166245)) (node (lf 61709003) (lf 15968178829324) (lf 61709003) (lf 61709003)) (lf 16806894125) (lf 204101)))) (node (node (node (node (lf 99973) (lf 212309) (lf 99973) (lf 99973)) (node (lf 6051088909) (lf 23116933164) (lf 6051088909) (lf 6051088909)) (node (lf 8318658068976836) (lf 17617456232462) (lf 8318658068976836) (lf 8318658068976836)) (lf 34019318445)) (node (node (lf 20191755) (lf 39863832) (lf 20191755) (lf 20191755)) (node (lf 15719492117) (lf 66123828) (lf 15719492117) (lf 15719492117)) (node (lf 6128983214411523092) (lf 8177090014781476) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 64874163)) (node (node (lf 22309397) (lf 27418204176) (lf 22309397) (lf 22309397)) (node (lf 66158781) (lf 62976112) (lf 66158781) (lf 66158781)) (node (lf 108187) (lf 31193092176) (lf 108187) (lf 108187)) (lf 34560404205)) (node (node (lf 20003) (lf 16513910204446) (lf 20003) (lf 20003)) (node (lf 7473132551373956) (lf 25268615176) (lf 7473132551373956) (lf 7473132551373956)) (lf 62770887) (lf 210207))) (node (node (node (lf 18106885) (lf 207203) (lf 18106885) (lf 18106885)) (node (lf 16243074880676) (lf 32257400876) (lf 16243074880676) (lf 16243074880676)) (node (lf 28105870991) (lf 31714236436) (lf 28105870991) (lf 28105870991)) (lf 32409245391)) (node (node (lf 27821153927) (lf 23128208428) (lf 27821153927) (lf 27821153927)) (node (lf 64843443) (lf 34139077686) (lf 64843443) (lf 64843443)) (node (lf 61011) (lf 6697285060158502) (lf 61011) (lf 61011)) (lf 33887216852)) (node (node (lf 48050839) (lf 7189452077160472) (lf 48050839) (lf 48050839)) (node (lf 17062196791) (lf 14526155098132) (lf 17062196791) (lf 17062196791)) (node (lf 65119) (lf 8316454993688626) (lf 65119) (lf 65119)) (lf 130687)) (node (node (lf 15690632610948) (lf 17475986551838) (lf 15690632610948) (lf 15690632610948)) (node (lf 14112033289) (lf 11704333781004) (lf 14112033289) (lf 14112033289)) (lf 31333388969) (lf 219437))) (node (node (node (lf 52252295) (lf 205173) (lf 52252295) (lf 52252295)) (node (lf 23533014671) (lf 25815449646) (lf 23533014671) (lf 23533014671)) (node (lf 10892382737) (lf 17617726241812) (lf 10892382737) (lf 10892382737)) (lf 8460704723606702)) (node (node (lf 7259959083209862) (lf 99898) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 50417816) (lf 14594330372160) (lf 50417816) (lf 50417816)) (node (lf 114327) (lf 8315766725174314) (lf 114327) (lf 114327)) (lf 13237654830239832)) (node (node (lf 79387) (lf 8458838260885528) (lf 79387) (lf 79387)) (node (lf 34275683999) (lf 55408700) (lf 34275683999) (lf 34275683999)) (node (lf 124651) (lf 8598068753628220) (lf 124651) (lf 124651)) (lf 9024756340350174)) (node (node (lf 8104935922943110) (lf 6415535471877160) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 31327621769) (lf 51415052) (lf 31327621769) (lf 31327621769)) (lf 62773995) (lf 217403))) (node (node (node (lf 22722978441) (lf 221565) (lf 22722978441) (lf 22722978441)) (node (lf 15449483827) (lf 17479207775284) (lf 15449483827) (lf 15449483827)) (node (lf 16520780028104) (lf 31718430756) (lf 16520780028104) (lf 16520780028104)) (lf 34557255401)) (node (node (lf 27955371144) (lf 61507) (lf 27955371144) (lf 27955371144)) (node (lf 8202775085) (lf 32265789516) (lf 8202775085) (lf 8202775085)) (node (lf 63069) (lf 67200050) (lf 63069) (lf 63069)) (lf 66975467)) (node (node (lf 25677346447) (lf 11840971626526) (lf 25677346447) (lf 25677346447)) (node (lf 102083) (lf 16243326232126) (lf 102083) (lf 102083)) (node (lf 61196965) (lf 17624190737512) (lf 61196965) (lf 61196965)) (lf 220075)) (node (node (lf 87595) (lf 26887622696) (lf 87595) (lf 87595)) (node (lf 61707915) (lf 16793084132364) (lf 61707915) (lf 61707915)) (lf 6561189211801688108) (lf 214345)))) (node (node (node (node (lf 99975) (lf 221525) (lf 99975) (lf 99975)) (node (lf 14641550861) (lf 13766999700524) (lf 14641550861) (lf 14641550861)) (node (lf 16247378252996) (lf 22050523156) (lf 16247378252996) (lf 16247378252996)) (lf 8882986311850156)) (node (node (lf 20191749) (lf 11566791020574) (lf 20191749) (lf 20191749)) (node (lf 10844766129637396) (lf 47739958) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 32939281045) (lf 17624978221092) (lf 32939281045) (lf 32939281045)) (lf 16271074869)) (node (node (lf 14588969297028) (lf 37810192) (lf 14588969297028) (lf 14588969297028)) (node (lf 8740697655) (lf 66649208) (lf 8740697655) (lf 8740697655)) (node (lf 8811378329097370) (lf 31736256616) (lf 8811378329097370) (lf 8811378329097370)) (lf 34560400061)) (node (node (lf 87715) (lf 6767927609027614) (lf 87715) (lf 87715)) (node (lf 101959) (lf 31711090696) (lf 101959) (lf 101959)) (lf 8671741968485542) (lf 218399))) (node (node (node (lf 43330181) (lf 199021) (lf 43330181) (lf 43330181)) (node (lf 31724755620) (lf 16515791380524) (lf 31724755620) (lf 31724755620)) (node (lf 32132404879) (lf 6697282644239380) (lf 32132404879) (lf 32132404879)) (lf 32409243311)) (node (node (lf 23529856651) (lf 17343525746732) (lf 23529856651) (lf 23529856651)) (node (lf 48058007) (lf 16519547359290) (lf 48058007) (lf 48058007)) (node (lf 60951) (lf 17617462523942) (lf 60951) (lf 60951)) (lf 126583)) (node (node (lf 48053911) (lf 7471614250740760) (lf 48053911) (lf 48053911)) (node (lf 8470158879) (lf 16787447004692) (lf 8470158879) (lf 8470158879)) (node (lf 114335) (lf 7331430006815794) (lf 114335) (lf 114335)) (lf 13449173378055230)) (node (node (lf 7394315783) (lf 8950045889560606) (lf 7394315783) (lf 7394315783)) (node (lf 5912387942937561096) (lf 34402748428) (lf 5912387942937561096) (lf 5912387942937561096)) (lf 32407655081) (lf 212277))) (node (node (node (lf 9808650761) (lf 214393) (lf 9808650761) (lf 9808650761)) (node (lf 32123999887) (lf 27694505006) (lf 32123999887) (lf 32123999887)) (node (lf 15187876369) (lf 17624974026772) (lf 15187876369) (lf 15187876369)) (lf 123505)) (node (node (lf 10876100109) (lf 53577292) (lf 10876100109) (lf 10876100109)) (node (lf 8471209515) (lf 33873262656) (lf 8471209515) (lf 8471209515)) (node (lf 8670640303869078) (lf 8597928898754602) (lf 8670640303869078) (lf 8670640303869078)) (lf 25854794584152)) (node (node (lf 41760403) (lf 39907352) (lf 41760403) (lf 41760403)) (node (lf 17480567057566) (lf 60925544) (lf 17480567057566) (lf 17480567057566)) (node (lf 124579) (lf 8177093236006972) (lf 124579) (lf 124579)) (lf 8989227831901374)) (node (node (lf 14103629321) (lf 13766462826536) (lf 14103629321) (lf 14103629321)) (node (lf 8177095005538440) (lf 62446604) (lf 8177095005538440) (lf 8177095005538440)) (lf 65920747) (lf 211265))) (node (node (node (lf 5921439234722948) (lf 215423) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 24474633362) (lf 14594320924724) (lf 24474633362) (lf 24474633362)) (node (lf 16520779501712) (lf 6626916047021092) (lf 16520779501712) (lf 16520779501712)) (lf 34557254353)) (node (node (lf 40708755) (lf 66668158) (lf 40708755) (lf 40708755)) (node (lf 16793237037) (lf 17344721121356) (lf 16793237037) (lf 16793237037)) (node (lf 63051) (lf 31187849276) (lf 63051) (lf 63051)) (lf 13378667733375068)) (node (node (lf 15281266963598) (lf 6415534129699870) (lf 15281266963598) (lf 15281266963598)) (node (lf 13578310213) (lf 16795923703876) (lf 13578310213) (lf 13578310213)) (lf 64342725) (lf 208141)) (node (node (lf 5372024290913567754) (lf 32256352296) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 14651005509) (lf 16799258171404) (lf 14651005509) (lf 14651005509)) (lf 34020383467) (lf 212301)))) (node (node (node (node (lf 83603) (lf 218455) (lf 83603) (lf 83603)) (node (lf 14645746189) (lf 17477865600044) (lf 14645746189) (lf 14645746189)) (node (lf 10622897679) (lf 8596276678510612) (lf 10622897679) (lf 10622897679)) (lf 15195756111)) (node (node (lf 10615529999) (lf 42810398) (lf 10615529999) (lf 10615529999)) (node (lf 10911423350197270) (lf 8950049110786102) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 8599858840176788) (lf 25276479526) (lf 8599858840176788) (lf 8599858840176788)) (lf 16271059509)) (node (node (lf 77335) (lf 6414433812757528) (lf 77335) (lf 77335)) (node (lf 8740695599) (lf 34415120392) (lf 8740695599) (lf 8740695599)) (node (lf 32815693) (lf 32005741676) (lf 32815693) (lf 32815693)) (lf 34021423805)) (node (node (lf 7124306437) (lf 8456777481874462) (lf 7124306437) (lf 7124306437)) (node (lf 52792967) (lf 6909074462504968) (lf 52792967) (lf 52792967)) (lf 16270021221) (lf 208167))) (node (node (node (lf 10228231) (lf 209263) (lf 10228231) (lf 10228231)) (node (lf 14910510631) (lf 12530313882670) (lf 14910510631) (lf 14910510631)) (node (lf 8389164252632206) (lf 8175713477752852) (lf 8389164252632206) (lf 8389164252632206)) (lf 34288293583)) (node (node (lf 27824823943) (lf 83508) (lf 27824823943) (lf 27824823943)) (node (lf 50687657) (lf 62971962) (lf 50687657) (lf 50687657)) (node (lf 111303) (lf 25277528106) (lf 111303) (lf 111303)) (lf 31780407)) (node (node (lf 6564361) (lf 39875608) (lf 6564361) (lf 6564361)) (node (lf 25954184879) (lf 14523743364132) (lf 25954184879) (lf 25954184879)) (node (lf 120549) (lf 17618539415602) (lf 120549) (lf 120549)) (lf 34560931519)) (node (node (lf 23532490375) (lf 28495620126) (lf 23532490375) (lf 23532490375)) (node (lf 27030030985) (lf 44585996) (lf 27030030985) (lf 27030030985)) (lf 16524007542952) (lf 210231))) (node (node (node (lf 22720877191) (lf 199555) (lf 22720877191) (lf 22720877191)) (node (lf 32128196239) (lf 45674542) (lf 32128196239) (lf 32128196239)) (node (lf 28105874065) (lf 6626366291203108) (lf 28105874065) (lf 28105874065)) (lf 15195230801)) (node (node (lf 10876099081) (lf 55617603) (lf 10876099081) (lf 10876099081)) (node (lf 5660817894048293914) (lf 27701320776) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 23374361) (lf 8177090820087850) (lf 23374361) (lf 23374361)) (lf 32831035)) (node (node (lf 31253) (lf 6133646834028574) (lf 31253) (lf 31253)) (node (lf 42966744124) (lf 131295) (lf 42966744124) (lf 42966744124)) (node (lf 27576901) (lf 8317006360119358) (lf 27576901) (lf 27576901)) (lf 34560402113)) (node (node (lf 22726658697) (lf 12529508576296) (lf 22726658697) (lf 22726658697)) (node (lf 104011) (lf 16241715602444) (lf 104011) (lf 104011)) (lf 61707947) (lf 220481))) (node (node (node (lf 19667467) (lf 99875) (lf 19667467) (lf 19667467)) (node (lf 8201201189) (lf 52465716) (lf 8201201189) (lf 8201201189)) (node (lf 109267) (lf 6909078220601380) (lf 109267) (lf 109267)) (lf 17624595028176)) (node (node (lf 7400970914441363) (lf 22586347536) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 17070637) (lf 33876932686) (lf 17070637) (lf 17070637)) (node (lf 113363) (lf 67205180) (lf 113363) (lf 113363)) (lf 6849877879488034876)) (node (node (lf 15889) (lf 11978426833950) (lf 15889) (lf 15889)) (node (lf 28642218693) (lf 34422236782) (lf 28642218693) (lf 28642218693)) (lf 29151847) (lf 218393)) (node (node (lf 31587128971) (lf 6415536008748076) (lf 31587128971) (lf 31587128971)) (node (lf 5984586550283113540) (lf 22048950286) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 34020383461) (lf 221517))))) (node (node (node (node (node (lf 71301) (lf 218447) (lf 71301) (lf 71301)) (node (lf 16103756350602) (lf 14041878652972) (lf 16103756350602) (lf 16103756350602)) (node (lf 5984586550283110412) (lf 6626913094231054) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 34019330765)) (node (node (lf 44906123) (lf 51191824) (lf 44906123) (lf 44906123)) (node (lf 15717393941) (lf 55617588) (lf 15717393941) (lf 15717393941)) (node (lf 15725791765) (lf 17617461999652) (lf 15725791765) (lf 15725791765)) (lf 64875251)) (node (node (lf 11422413333) (lf 24465402896) (lf 11422413333) (lf 11422413333)) (node (lf 32799277) (lf 55636052) (lf 32799277) (lf 32799277)) (node (lf 128735) (lf 67206206) (lf 128735) (lf 128735)) (lf 34023009005)) (node (node (lf 33297) (lf 14039999604766) (lf 33297) (lf 33297)) (node (lf 28642216581) (lf 22047377416) (lf 28642216581) (lf 28642216581)) (lf 61198023) (lf 217373))) (node (node (node (lf 18092549) (lf 207763) (lf 18092549) (lf 18092549)) (node (lf 31859235499) (lf 13767012290604) (lf 31859235499) (lf 31859235499)) (node (lf 6020685853350202382) (lf 23929578516) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 17074789935)) (node (node (lf 27821153931) (lf 51204136) (lf 27821153931) (lf 27821153931)) (node (lf 50163379) (lf 32260022326) (lf 50163379) (lf 50163379)) (node (lf 61017) (lf 32792700966) (lf 61017) (lf 61017)) (lf 34021427925)) (node (node (lf 40185491) (lf 11565286838296) (lf 40185491) (lf 40185491)) (node (lf 17062723103) (lf 32804497420) (lf 17062723103) (lf 17062723103)) (node (lf 66435789) (lf 67233908) (lf 66435789) (lf 66435789)) (lf 9024618898766012)) (node (node (lf 11842341913732) (lf 14589757518878) (lf 11842341913732) (lf 11842341913732)) (node (lf 102985) (lf 37231628) (lf 102985) (lf 102985)) (lf 6489131342348980264) (lf 208171))) (node (node (node (lf 43851399) (lf 218023) (lf 43851399) (lf 43851399)) (node (lf 14914706959) (lf 45642798) (lf 14914706959) (lf 14914706959)) (node (lf 15187877453) (lf 8175850916707348) (lf 15187877453) (lf 15187877453)) (lf 34288279215)) (node (node (lf 7259957204161670) (lf 47744566) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 50424984) (lf 27430787136) (lf 50424984) (lf 50424984)) (node (lf 108183) (lf 32793749546) (lf 108183) (lf 108183)) (lf 66973367)) (node (node (lf 56963733) (lf 8880500973279256) (lf 56963733) (lf 56963733)) (node (lf 34276212383) (lf 34403296806) (lf 34276212383) (lf 34276212383)) (node (lf 124647) (lf 8175856285416508) (lf 124647) (lf 124647)) (lf 34291445439)) (node (node (lf 8104935923207842) (lf 8882975679766558) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 31329718981) (lf 46687244) (lf 31329718981) (lf 31329718981)) (lf 29152811) (lf 210235))) (node (node (node (lf 22720877189) (lf 215421) (lf 22720877189) (lf 22720877189)) (node (lf 16380782791822) (lf 24442858548) (lf 16380782791822) (lf 16380782791822)) (node (lf 28105347729) (lf 25544391716) (lf 28105347729) (lf 28105347729)) (lf 32409246441)) (node (node (lf 27955371144) (lf 63014512) (lf 27955371144) (lf 27955371144)) (node (lf 8740173357) (lf 34143796296) (lf 8740173357) (lf 8740173357)) (node (lf 56994457) (lf 31722100786) (lf 56994457) (lf 56994457)) (lf 66451187)) (node (node (lf 16530959) (lf 22590017566) (lf 16530959) (lf 16530959)) (node (lf 99907) (lf 16243057796668) (lf 99907) (lf 99907)) (node (lf 62247653) (lf 8177094309748804) (lf 62247653) (lf 62247653)) (lf 34560139456)) (node (node (lf 31317117577) (lf 17477328729128) (lf 31317117577) (lf 31317117577)) (node (lf 53843595) (lf 16243057784844) (lf 53843595) (lf 53843595)) (lf 15195216429) (lf 209221)))) (node (node (node (node (lf 71303) (lf 214357) (lf 71303) (lf 71303)) (node (lf 14641550885) (lf 17477865596972) (lf 14641550885) (lf 14641550885)) (node (lf 15146256012484) (lf 8177087061991438) (lf 15146256012484) (lf 15146256012484)) (lf 8882986311862476)) (node (node (lf 11805197) (lf 42807320) (lf 11805197) (lf 11805197)) (node (lf 15717386773) (lf 66649140) (lf 15717386773) (lf 15717386773)) (node (lf 32940337861) (lf 17620146364452) (lf 32940337861) (lf 32940337861)) (lf 65922739)) (node (node (lf 28628560531) (lf 27686640656) (lf 28628560531) (lf 28628560531)) (node (lf 33873296044) (lf 33885845616) (lf 33873296044) (lf 33873296044)) (node (lf 128715) (lf 31729965136) (lf 128715) (lf 128715)) (lf 34560404189)) (node (node (lf 22051) (lf 21237884958) (lf 22051) (lf 22051)) (node (lf 8036082504795268) (lf 25537051656) (lf 8036082504795268) (lf 8036082504795268)) (lf 62770855) (lf 213279))) (node (node (node (lf 39129733) (lf 209251) (lf 39129733) (lf 39129733)) (node (lf 31720821924) (lf 45150252) (lf 31720821924) (lf 31720821924)) (node (lf 32132931215) (lf 32787982356) (lf 32132931215) (lf 32132931215)) (lf 32409245359)) (node (node (lf 23529857679) (lf 26217575468) (lf 23529857679) (lf 23529857679)) (node (lf 50163367) (lf 50364474) (lf 50163367) (lf 50163367)) (node (lf 42519) (lf 17616120341542) (lf 42519) (lf 42519)) (lf 32946899156)) (node (node (lf 41758355) (lf 23125317656) (lf 41758355) (lf 41758355)) (node (lf 8471207455) (lf 16246155302932) (lf 8471207455) (lf 8471207455)) (node (lf 48671) (lf 8386823738390578) (lf 48671) (lf 48671)) (lf 13449173917031518)) (node (node (lf 15691169481860) (lf 7472302250819614) (lf 15691169481860) (lf 15691169481860)) (node (lf 14114132489) (lf 43010060) (lf 14114132489) (lf 14114132489)) (lf 32407669449) (lf 210223))) (node (node (node (lf 6977933276680327) (lf 203659) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 32123999911) (lf 8950048037044270) (lf 32123999911) (lf 32123999911)) (node (lf 15187877393) (lf 8389843368857620) (lf 15187877393) (lf 15187877393)) (lf 8953355324464302)) (node (node (lf 74257) (lf 50415168) (lf 74257) (lf 74257)) (node (lf 8471737907) (lf 8881056097806400) (lf 8471737907) (lf 8471737907)) (node (lf 126663) (lf 8597241703982122) (lf 126663) (lf 126663)) (lf 25854794590312)) (node (node (lf 15899) (lf 14588961663000) (lf 15899) (lf 15899)) (node (lf 34275679903) (lf 58554428) (lf 34275679903) (lf 34275679903)) (node (lf 120515) (lf 17617736727612) (lf 120515) (lf 120515)) (lf 9024756340341950)) (node (node (lf 86569) (lf 11979752758312) (lf 86569) (lf 86569)) (node (lf 31329718921) (lf 54566924) (lf 31329718921) (lf 31329718921)) (lf 65919723) (lf 219451))) (node (node (node (lf 27017945737) (lf 210303) (lf 27017945737) (lf 27017945737)) (node (lf 15450532403) (lf 25786610740) (lf 15450532403) (lf 15450532403)) (node (lf 14390073069712) (lf 31986867236) (lf 14390073069712) (lf 14390073069712)) (lf 32409244369)) (node (node (lf 54600328) (lf 99960) (lf 54600328) (lf 54600328)) (node (lf 16021045) (lf 53538892) (lf 16021045) (lf 16021045)) (node (lf 47643) (lf 25550683196) (lf 47643) (lf 47643)) (lf 17488635880682)) (node (node (lf 25677344399) (lf 23126890526) (lf 25677344399) (lf 25677344399)) (node (lf 104131) (lf 16795922131006) (lf 104131) (lf 104131)) (node (lf 64346853) (lf 17624996046952) (lf 64346853) (lf 64346853)) (lf 222127)) (node (node (lf 7931189803) (lf 27424495656) (lf 7931189803) (lf 7931189803)) (node (lf 8247326714725514) (lf 34411153420) (lf 8247326714725514) (lf 8247326714725514)) (lf 6561611630829410348) (lf 216393)))) (node (node (node (node (lf 75403) (lf 210263) (lf 75403) (lf 75403)) (node (lf 8199096845) (lf 14179318133804) (lf 8199096845) (lf 8199096845)) (node (lf 16247379040964) (lf 6274108103346196) (lf 16247379040964) (lf 16247379040964)) (lf 8882779749193900)) (node (node (lf 20208141) (lf 21918935070) (lf 20208141) (lf 20208141)) (node (lf 93751) (lf 24459113526) (lf 93751) (lf 93751)) (node (lf 8600134121530564) (lf 22860551206) (lf 8600134121530564) (lf 8600134121530564)) (lf 16808995413)) (node (node (lf 28494080658) (lf 33860679696) (lf 28494080658) (lf 28494080658)) (node (lf 8740697647) (lf 34157427836) (lf 8740697647) (lf 8740697647)) (node (lf 24422989) (lf 32004693096) (lf 24422989) (lf 24422989)) (lf 34560391869)) (node (node (lf 91811) (lf 7190140077239326) (lf 91811) (lf 91811)) (node (lf 20746823) (lf 31979527176) (lf 20746823) (lf 20746823)) (lf 119401) (lf 208165))) (node (node (node (lf 51718789) (lf 203117) (lf 51718789) (lf 51718789)) (node (lf 89647) (lf 12530312833070) (lf 89647) (lf 89647)) (node (lf 32132402831) (lf 8597238751192084) (lf 32132402831) (lf 32132402831)) (lf 34288819919)) (node (node (lf 27824823947) (lf 45696558) (lf 27824823947) (lf 27824823947)) (node (lf 64843431) (lf 53516346) (lf 64843431) (lf 64843431)) (node (lf 6165082517612825622) (lf 17617730960422) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 31780467)) (node (node (lf 48049799) (lf 24467500056) (lf 48049799) (lf 48049799)) (node (lf 17062194735) (lf 34415126548) (lf 17062194735) (lf 17062194735)) (node (lf 54885) (lf 8316592432643122) (lf 54885) (lf 54885)) (lf 6885977045520137278)) (node (node (lf 13838868007) (lf 26885001246) (lf 13838868007) (lf 13838868007)) (node (lf 5912387943877872648) (lf 43535372) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 16524007557320) (lf 214325))) (node (node (node (lf 9808654857) (lf 215971) (lf 9808654857) (lf 9808654857)) (node (lf 25681546895) (lf 8880641365023790) (lf 25681546895) (lf 25681546895)) (node (lf 15187874321) (lf 22323153956) (lf 15187874321) (lf 15187874321)) (lf 15195757161)) (node (node (lf 4464137) (lf 54101582) (lf 4464137) (lf 4464137)) (node (lf 16524273195) (lf 34141699136) (lf 16524273195) (lf 16524273195)) (node (lf 111193) (lf 17617463572522) (lf 111193) (lf 111193)) (lf 25854794059864)) (node (node (lf 41760395) (lf 33862776856) (lf 41760395) (lf 41760395)) (node (lf 17480567053470) (lf 60931688) (lf 17480567053470) (lf 17480567053470)) (node (lf 8530729332999330) (lf 17623373893692) (lf 8530729332999330) (lf 8530729332999330)) (lf 34560932593)) (node (node (lf 14103628297) (lf 44066856) (lf 14103628297) (lf 14103628297)) (node (lf 8177644761352328) (lf 64022540) (lf 8177644761352328) (lf 8177644761352328)) (lf 62772939) (lf 213313))) (node (node (node (lf 7048438653193348) (lf 217471) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 32528492194) (lf 50364468) (lf 32528492194) (lf 32528492194)) (node (lf 43603) (lf 8597240898675748) (lf 43603) (lf 43603)) (lf 34557252305)) (node (node (lf 47000211) (lf 66684542) (lf 47000211) (lf 47000211)) (node (lf 32799291) (lf 28508203086) (lf 32799291) (lf 32799291)) (node (lf 63003) (lf 31724722236) (lf 63003) (lf 63003)) (lf 13378667733375036)) (node (node (lf 15281266961550) (lf 11978410581022) (lf 15281266961550) (lf 15281266961550)) (node (lf 5840188786643076100) (lf 16799283079276) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 64342693) (lf 206095)) (node (node (lf 23533541003) (lf 44101672) (lf 23533541003) (lf 23533541003)) (node (lf 10891856397) (lf 34421659660) (lf 10891856397) (lf 10891856397)) (lf 34019333837) (lf 215373)))) (node (node (node (node (lf 99987) (lf 210267) (lf 99987) (lf 99987)) (node (lf 10562741395018764) (lf 25814925356) (lf 10562741395018764) (lf 10562741395018764)) (node (lf 6020685853485732934) (lf 17614236567572) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 15195754063)) (node (node (lf 10615537167) (lf 41453086) (lf 10615537167) (lf 10615537167)) (node (lf 10915272581735462) (lf 26891292726) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 8600133718083732) (lf 25544916006) (lf 8600133718083732) (lf 8600133718083732)) (lf 16807930421)) (node (node (lf 14430743) (lf 10878093638680) (lf 14430743) (lf 14430743)) (node (lf 8740695583) (lf 28358748172) (lf 8740695583) (lf 8740695583)) (node (lf 47693) (lf 32811051116) (lf 47693) (lf 47693)) (lf 34019326653)) (node (node (lf 13569905189) (lf 12528182651934) (lf 13569905189) (lf 13569905189)) (node (lf 60661447) (lf 7331286930716680) (lf 60661447) (lf 60661447)) (lf 16270021193) (lf 216361))) (node (node (node (lf 18619911) (lf 211313) (lf 18619911) (lf 18619911)) (node (lf 8468059663) (lf 6767929756511278) (lf 8468059663) (lf 8468059663)) (node (lf 8389164252630158) (lf 8386819711858708) (lf 8389164252630158) (lf 8389164252630158)) (lf 34288293551)) (node (node (lf 27829018247) (lf 34356) (lf 27829018247) (lf 27829018247)) (node (lf 50687641) (lf 61498) (lf 50687641) (lf 50687641)) (node (lf 126681) (lf 25545964586) (lf 126681) (lf 126681)) (lf 33353271)) (node (node (lf 9857674860046344) (lf 25809682456) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 25954184863) (lf 16795915315236) (lf 25954184863) (lf 25954184863)) (node (lf 124645) (lf 17620150034482) (lf 124645) (lf 124645)) (lf 34560929519)) (node (node (lf 24606232199) (lf 32253730846) (lf 24606232199) (lf 24606232199)) (node (lf 31327621831) (lf 12942094390284) (lf 31327621831) (lf 31327621831)) (lf 16524007018664) (lf 213303))) (node (node (node (lf 27015844487) (lf 201607) (lf 27015844487) (lf 27015844487)) (node (lf 13080233331854) (lf 33868544046) (lf 13080233331854) (lf 13080233331854)) (node (lf 32401366729) (lf 8315216164049956) (lf 32401366729) (lf 32401366729)) (lf 12955629021876304)) (node (node (lf 21242381) (lf 55674452) (lf 21242381) (lf 21242381)) (node (lf 5660817894048289818) (lf 28506630216) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 31765065) (lf 25279625266) (lf 31765065) (lf 31765065)) (lf 33355323)) (node (node (lf 31245) (lf 11566092144670) (lf 31245) (lf 31245)) (node (lf 50691773) (lf 14526162962482) (lf 50691773) (lf 50691773)) (node (lf 28625477) (lf 8599305972654142) (lf 28625477) (lf 28625477)) (lf 34560669936)) (node (node (lf 61166247) (lf 24471694376) (lf 61166247) (lf 61166247)) (node (lf 20748875) (lf 16791473513484) (lf 20748875) (lf 20748875)) (lf 8812479994762410) (lf 222127))) (node (node (node (lf 11279883) (lf 83523) (lf 11279883) (lf 11279883)) (node (lf 8201201173) (lf 16519547359284) (lf 8201201173) (lf 8201201173)) (node (lf 108227) (lf 7331290688813092) (lf 108227) (lf 108227)) (lf 17624595026128)) (node (node (lf 76309) (lf 23123220496) (lf 76309) (lf 76309)) (node (lf 32801341) (lf 34145369166) (lf 32801341) (lf 32801341)) (node (lf 113355) (lf 31188373566) (lf 113355) (lf 113355)) (lf 13378666925963324)) (node (node (lf 33311) (lf 8948808938970142) (lf 33311) (lf 33311)) (node (lf 27567426181) (lf 35657736) (lf 27567426181) (lf 27567426181)) (lf 27577895) (lf 220441)) (node (node (lf 11980319310986) (lf 11980289629228) (lf 11980319310986) (lf 11980319310986)) (node (lf 5984022775292528652) (lf 25270188046) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 32408717997) (lf 210255))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x71accbe20f8bc271a5d972998c6e3a68ea22678d8e1a881667295c7b29a87322309c79764cd7a36a5bfb29a869a6fe5d8f1859c2d762ca6a31b81623a6899e7295b3b29a81826ce491723b891524bc92e71b8702309544b2d08b4a5125d871cb876d760ccca75fd0aa3ffd0ae4214ed33ff90e24288da9001c0064138ed124dc8fa292893575ec0de23581d975dc2960968589722c7327225d7303781dd75bc9a20a55d4f36a8c4275390b1409d0524095d6b4388ffd758dd623315c370ca9c35759c66e3d85d6370c907d754ca667545d5f254894e1525d5b23b89b60868d3a28d891971bc8fa71b4f3323e8f31755cb4a26f80aa1cb889a1db5d533ab8c723a85d4f331908b4239089752ca4e3008e41751ca2a3909ca230087dd750ca4e3905d3f2d08da974ec70224b5d370c2925d403ca4e3934f832968f863e0905242b900e43a884627a8e6d3d8c366152449712590ee4238f61744cda2431dd124315d337088fad74bc9c629088ee0828d2e2469d2b73c8da173ec8ee0829cf9749cb3e1db5d231f18a29747c21e0105d1b31c8ecd745cd4a2ab5d1343290a5743cf1241490d5742cdba34c9d071788df1740cd8e72dca663ac9cb573fc8ee73ecd2e2465cf704d81c970fca0627d9c3d73cdb5a4295cef03280b60105ceb35c9c11739c542738c5ba737cf7e736d0ca3e45cd723b86e62444f7b4388f79734cc7e731507741d8f79733dc324285ccb1cb902f438902e25b5cc73608d8a2ab493727389353eecfbe3ee5cc343b900b423900972fcc0272ec8d22095cb73728e9d6c0cd7a6c05cb31359b2572bc9be2cf8da972acdce3925ca7231887d728cbea3748e410d4cada0d45c9f29a867e72680820bb5c9b29a867e71090ba0aa8041725c51663c5c931509c8f42b8f813bdd0ae3bd5c0370090dd722cc6e21c5c87299868e3a78a260b95c833768dd62ab5c7f2408dd63485c7b058887571dc8fa291893571cc8fa24d5c6f1be892d71ac7ba20a5c6723e892d718c1ee13a5c5f299869e31c8ea5716c2661ce89a9715cc7e3218aad713c52e1959c4d714cdba1758df1713c4ee1789c4b1359a51711cc563188aad710ca6a19f9c3f09a82e570ec2ae05182e13e2cfbe3e25c372e9840570cd0e24375c2f2938c023935c2b0e18575709c65269d5c2343290c5707d0ce7058919407d01e37c90ae4335c1b1358525406d01a4328fd5705d0ae4075c132968db66ff8e62703d0c6702d0ca4395c072c18e993cad0523ca4f074328f05700d0e23ea5bff36d8df142ec2ae0b9434301683413ccca461be89313b8c0b23cc90ba3b84b272c98b2226a5bfb3638e9d427c3262c9909d6f6c326162856e26a8b266f644f72a68aa207d84f53bed0523be5bf72ba892a3595bf32b48b716fbc6b61855beb38d8ade30b5be70438a296f8caea3555bdf2e3848603f83e56f6c09a0e45bd71ad85896f4cace3098a8a2dc5bcf1cd87b16f2cb0a2ab4afb32b8af96f1c73a0105bc307b9bbf0cb84f56d9c9ca26a5aef2b38b71427c09a0e5509b01b9b6541dd0e242850572b98c213f2c6b61634eff427906d0d7c3220d74edf0c89aed2f5cede3bf4b830c88ae60d64afb2e08afa2f54e570c88e552f5cbd629c906a42e9055395cada0d64e473918a0239547271b58725351c09a26a46f71b486f63518fca41d90996eec08e0e45bb70e2838e0078a8a10350732bb8ed70c883512f6ced641c43eb03d87f62f683e96ecc32201c8af20d65baf2c18b71417ca723b5905d2e8c6da024886e2c687492e7cb9e2e88a293d1cf3642f8f4530cc32230c5bab1b580722bc871d6e9ce863b25ba31b580722bc87213d0d0ba3d05b9f2e98c2520bca46206482320b89fe2085b9b4278fc56e5c32201c8af20d55b932ee81121025ae734584f52f6cbda3d090ba41a4c3313a84ee0048a7e0d74c2b30a8a7a30c4f1b4388f19065cad62db4193064801e0655ae36b89add60ddae660d851a6405ae7145851e61e544f01e8afe0dc53974e58b465135ae36b88cae6b9572f5c5971e120972d6e3d7165c484725c75b8b0448a296e1d71e5c2847e5c55b832ab8c663095b7f25d8972040810a28a5b7b0418ba61035b7742a90ae3ec4fdf42c8b7f4238fdd2decb7e29d8b796dcca626ce478f1279b6d1ddc78e1dd89a96dbcbb23265b6b6c782f21edc2ae01047ab1ed897a1ea5b671b5892a2ba87256d8ce823b25b5f2eb8baa28a5b5b43290196d5c2ae0455b5340790ae3c25b4f5538bc65555b4b1ef87fd6d1c7d62205b4329989aa3a38a293b6ceda4035b3f29887321f188b221d5b3b1cc887d6cdc7c620652d316192d16cccd1e13d4ca32ec840d327cca22a28c9d6cbcf2a41490f16cacd922ab5b270a885de16e5b2304384096c7c25e0aa82f16c6c4b60e65b172b48b6d6c4cbee3038aad6c3c5d217e94316c2cbf23048aad6c1c62a6c0c4d61505aff13585ca1495afb2718da16bdc29603685896bcc2e60aa82256bbc06a0d75aeb07b84f1) (ReplayFast.packedGroup 6 0x7d2c2ae05b82e17d1c74a26a502324490222035f4336e90397cfc60a6205f3b3bc90b57cdca8e35550db16e8fa33e890d97ccc3d233c5f2f1f388297cacffe7c9c04205481c97c8cd123555f1f1cc88717c6c9ea2015df72fe9df57c5c7be40e5f1325f89a60a55f0f30088d23405f0b1cb9c9905ac16a05d80411bbc08e1bb5f072d29d916cdc8b66cd5e4735f9e4579cc8d679c5f032bc87257bfc6e21eb5efb23381d17bdc7322385ef31b889157bbcb9a3095eeb1b89ee73499c657b8c99e2205edf1a682e57b6d00a43b8e6974add2a2464deb77c8de97b5c83e7308e5d7b4c9a60b95ecf28c820e34f89197b2ca1e20a5ec7363869a3aa5ec336d9eb335c9eb17afc0220894f274028f257aecc463995eb725a8da17accc423975eaf01988217aadb121f28819316caae1f48c5a21c5ea74399c2278a5ea32719ddd7a7cdb67a6cd723975e9700b82253b6ceda4355e9336f9e8f35c8e617a2db5e21a87dd7a1c73221d5e831f3881d79fc72e2105e7b26082f179dcade3085e7303881dd432c26e4325e6f3858a2979ad04636a5e670ba89a62898ea9798dcc220f47fb1b989161fe90233fc9021797cf7a6c05e5b2129cc2399501b28b86e64068915795c83e32f90933b69091794dcf62105e4f0978041792cd72791cdb63985e43288888178fc6a60bb5e3b2ba871d78dc7c621c4d673128849356cd6629f8d5978cc25e07e4a736d78c99001c00629c5e2f3638e9d78aca4236e85ee37c5d972ec8409762c0722bc835d759cdca3a75ca73728e99727ddfa3a65c9b1ef883d722dc6671ac06e1c75c5b1f188756edcc4619b8e696e0d0ae33f5b6b1cc87a16c6c05e01989316bcc26e02289a9513c14e01050e301a8939432c26201050bf2959c6924bc8fa24b50af2e69b810facabe0fa50ab7629d95425c26a7264ac309a9c9d1bdcac21bd508f29a9b6941eca6a6bc506735f9d65416c8be72250532989ca50d0caca0d0504f29a9c59412c32a6ed4fbf0ea944d1bbc3266c643730c683710f9c31e0f946d31b486ed1bcc6d21bc48432958841246c8ee246491323b8911398ca5a39842d329782d1399ca5a3994e5f2968e5d39bca5a39b484f295884d212ca56212483f295883d211ca562114fa33ef8fa13ddcfbe3dd503f414903d3bcd0523bc4f134148f113f8d0523f84fc342f8fc13fcd08e3fc4f574238f553cfd08e3cf503342b9031411d0ae42a4f6f42b8f6d40dd0ca40d41e343281e13fad0ca3fa4f6b4328f69342d0e2342503b43890393e3d0e23e34f5f4388f5d3e9cfa641e50433e990653f3cfa63f34eef4138eed3b9d04e3b94d0b4258d0929cd05a29c49f341189f140fd04a27c503b40f89f140dd04227c496f40d896d40cd03225b4ef340e896d078cef20785e2700b9bbd71bc9ca2919c6d788c2520b94e6b2968e696becd7a6be5d3b2929d39701ca667015db32749db16cec8be6ce5d533729d5142eca6a42e5c630cb9c616f7c31e6f75bbb0c99bb96dec32a6de5ae70cb9ae51e3cb1e1e35b472989b456ccc32e6cc4ca30ca8ca10d6c3220d647171b587151c8c6d61c84d232408d216c8c32a6c841fb24181f90d5c3220d5434f0c8834d0e5c3260e5439b0c983990ffc32a0ff43930c983910e3c3260e3438b0c9838924fc8fa24f493323e893124ec8fa24e47df1b787dd1c6c6d61c6471f1b5871d21dca6221d474b1b68749103c32a10344030ca8401102c32a10244070ca840521eca6221e4873298887121fca6221f488329888813aaca663aa4e9b2998e993a8ca663a844f30cb84f113ac32e13a44ef0cb84ed6bac32e6ba42ef29a82ed0b8ca6a0b842e729a82e53a7ca663a74ea72998ea5740c6827405c7f3609c7d6e4c32a6e45b1f29a9b1d787c24e0a55e1b09a86920bcca6a0bc5e171cd89a9784c73223087b1783cffe01042eb29a82e9782dcce3685e071a69c3d780ca8e2dc5dff08f854974ec8fa3539d39701cd8a7015dfb3538d4a7115df72fa9cc570ecb0a2dd5c1f298873226a4fff29a9c393f1cd3e7074eff3bf8fc53f6cffe3f64ff74148ff5707c8ee290860a7075df340990d5707cdf20869c1d406d01a1d85def73c8da577ac146054804173ec9c62909cf9779c7aa1e98ad22c38b71778cd7a3685ddf35c8db6290860a34c9d1237c5ddb4298d99775d43e7759d356dddb761ae43530c88351775d43e50c85d27758a660bf830e4b791fe0949dda162869a18599dd776c62618b82ee0579401775d43e50c85d25198dbe18d8a5a5178d723989dd370086b9773c9be2d28da9772cdd23738aad771c8ba2065dc32818a263945dbf42b8fd976ecbfa76e4f173ef8f1576ecbea2ab5db72359d7176cc25203782956cecc766ce5daf0bf92dd76acdca1a79d51763ceae3729d8d769cd7236f8636437cdaa42890e229690de3985c0b36f8a5a1968d7e3984f937028f91768cdbe1969cb1767ca6a05782e20aa82ae73b81c9766c25229a815e07682e202d80ca0aa87b5)) (q (ReplayFast.packedGroup 6 0x3039506543820a28d951615e94d235e85867fe83060bd920a4c59f9e62294fa1b989166d690a636a588b038988a1a1a07a05789a682c81da72d83be2d688c213384be2ec8c91622c0e23e2951215e94d27ef947662383ca622898226889a61e988c25428c4a6279cb6624588b54494e2194a0ae0768162542888e312989e62260af3ff9512460917a230950a312989e78c82ee0548076010589f1af86c282b588f51d95121ea88c254294e23128652627988e1a38c9d7e7cf8a544857a53495167ef8b2e2cf94fa03887aa230950a82ca07a53894761948c4a7e7a0ae1b08eb262460b326089a21eb58935479476327989182bd8a61b2868e1a18c9d82acf8a543820a28d857a534951635e85867fe8d2674a4c0f3e29512543820a28d857a534951635e9fbe3038d2681583062cb8b3e48294fa038a09723387a9303c20a30386c23aca096547609f0c19209825d4e21969855303ca4e5388c0e3918e427e78dca196951d303d18245e8c1a2fb8c0e50585e66219f9e385865619693165479cc681860872068a1e752606b3728eb28198e4180cc742056887580aca9a35760271769a557cfc0e280a5ecf35e9d1178cc2aa09782e5737c5021505357135935561dc8d607752770aa9e31491c2a61788dba81f5063195824681082a63e1cf863ca82d1368cda24318dfd3e2c57a491858641882f64a5926e49e9d5a3e2a041491c586418923b0bd92a9418dfbe161857a418a086491923a1af955261d957e1359cde49d865a58a5cdf72d8d8213b984d61dd60e26e962634f9ece40a8f7680952a30579b7948ed0624e09cde15e9fbe418858682192464a886ca48e85de55f523b58398767cf962a3ac8d5a48e96257cfc65a55f5da30c19229737c57a4189551598ca4e3068e4d4a8c6261a3955249dd62a08f9cde55f524741885864aa523f306882948ecd3e62050637ef858615e9ffa41886c21b1923a4a59ffa34e8a360869d2a35e926d48ec20648e8d3a28d9d2a35e9fca3ac8d5a7cf955548ed57608185de61da0924de954a80c865261994b213a825e81e5063161857a598906248e868e4de820634e9d5a40a8f764d485de14984d64cd523b15e858659890620819ffa48e92a2552523b34e8a367f29d29418d06249d8d3a756821a49b902a49e8f7681a50631a3924648e923e3b9cd3a756821a17784d669f40b32d380b23b99061598c57a1619fbe598821a34e8a367fea09e0868d3a7f2a095598d66255292764a8d57608f9fa2585527749a92a249d986b7688f9270256635989cb636084ee4a59cb626982064de954a55da03261a865259ae09281e94b1598cd5a2999296081937a552961255da0328198d3229082a27ec8dba61b966a59896663db89f213b84ea1ee8d1e829c2aa28a60a31ef8845827dd2a62a8d6a72d8d59826c30648360977fe8a3674a60930c19221823cc06393608b2878ea1821c206086929d793c266793608305782e9737cd7e1359cdd81fc4d61959ce28106053372a051624c66e624607b1a1a07705782ed81cc97e2609c857cedf3a36a606f11a9b7a115606b13585de14960672818a021a39ed2818c68e3a7605f1a182ed732ca56732605b31c8cf1815c9b677bddee246605339286be72d604f36e8bc637d6043091a041812c7de28a5f7304f9f720b4604734f9895408ca2e1b99021810c6566c0503f40f90d580fc6520f799b580ec3fe10284aa7edcdda3aa5ad72469a7f7ed8525647dad669f850a647603712a83fd80cd576135954980bcbd237d602b2da88d61ea60275459fb255f5d1334c9d11808cd3234b950d807cc0611a601b806a01e65e842e5de601f105841a5e4601b632975e10898b1805ca8e357601367d97ae108998d803c06a802caee0d7600719a865219b9359800c06e1c95fff7338da97fec9b627192957fdc7961df89a97fccb0e2c289a97fbcaee3575f7f2b49f7d725c4d64835a8b6a29fee7259a657fbc502142990d6a2d92a6a29ab53e2cf8a40a5feb29a8a661ac5fe708f9b017f1dfc648a5fe326d9fdf34e8a2e74a5fdb26d8a2e34e8d7a74a5fd71b989157f4ddf26ff5fcf34c9e0b36d9e0a3985fcb35c8d7a5565fc74aa83024e05fc300384057efc58608b56d723181dd5b2d6865b584fa5b25a8b13e9a897eecf8a43d5fb74098f717ecc5e27065faf26082e57eadcce7025d137449d09724cd7a702865a1359c9243a5fa708f9fa3135865a35f9cdf7689cde1505d2f35e9d2d7e7c6c61af98997e6c73222f87b17e5cc723a95b373009b357e4cc6e78d5f8f31c8ea108dca4e300881908bc236004822d7e2cd2e36847fb26c87f97e1cc4639a5f8304180417dfcace3915f7b06088817ddcdb63f150572e990557dccf262125f6f36f86623985f6b4119af97d9c6de28a5f6331b88717d7c9a60bc5ebb1989eb9741cd723684b672d68b662ab4fcf36e9d053cbcfce3cb5f5b685890e6184c833208c7a2ab5f5771c9c6639082227d4cae21c75f4f35e8da5) (ReplayFast.packedGroup 6 0x4d5da0e16a999131fd3560b793568459cb61848eb23728ea236289a6740a15231f9a0e14c94e219585aa4c590ba0bb840a1bb9935854c38e6838532654614f51d83de538614b2ec8401851d20a846c2fa4c558af73b81dd4d5e116135a13e4d59cb625f85c6362898a2698eb23728ea27408a66465919a62b85862f5927a292a11a271830608182f63159b5e2e692124d4829a39082ee3e08d261bb9b1a83781de0f58b2e6c59f4e23390a655b8f0683f58af84584d684f93ca0cd98ad83dd2120be935162bdcb64f2935684586123628eb2740859284aa0f60e3948e0d998ad83dd3ca46691963728ea231c8c7e55e9cc62d098ce63585322b3a0f662b611b2928dca7318d4e8468e4184fc61250ca1161849d0284f9421850c3aa62b613f13594154d5dd0284ea1154c7d31e4d5933d84ed51655f84d655461371959a75840c2a68108656840613365d99ce10798c584bc02e08c60f736289a625f8dca0c9838e0e58c7e002802200a8086731829608c8a4a83d612b269897e0d38062849c06a0a561234818306498611f7198231846c97e82d9c662b8a10d844e1125e361173ac9d0282e99d9844c41a631610f00e803e731610b34ea055841cae63b561033df9cda16c60ff28f812e0b146ef2c786ed83eca4a2fea0f73538e4183ccb6a7e660ef1a38f8183ac17a05b8041839cd022178cf1838c06a24f5faf2819fae24e60df01a807224c60db2a180162aa82263559c71835ca7a32660d30e68d8a2c78ea9833cc6e2318cfd832c6fa7cf588f77e988e33e49e3393988e392483f278883d831c9ea20f60c34119cad82fcade35560b7719a0b671c60bb13b8d1e3468e9d07bdc7271981ee82dc06e08960af2358b6a1ec606b2359ba97efddca7c85e631cc885e1ec5d2f2c983996e3db1e6e382f24238a221d088756e3c9a20998876622c7d60104f3328882f13b4c9ca3cc471322a81225e745432a28b6d0b7d51615e94d235e858649989c6460917a0b7830648280ce0bd93166e39476150950607281de04d816222188d2233950a54494fa1cb8c4a2cf8ed221245432f5917a46082de16192661c4830648282f64c59b8e51d80ce54589c615e94d207281de04d8162150950a27288d61c187be74b9006402904643b988a1a39d926be8b2e349a0b27198a060b95b8f1a1a069150d4fa1f8823e35e89c6221854254288da295872e1ef81ca04d884240190322799b8e5479deb3ad868e1b25b8f19b8ef5150c16207242df161926615e94d25458d7a27183064829b8e18986c20bd93161a1868e53894765478dbe0b781ca07583d2038888653e85425418ef654288c6544988a2cf9ffd3bdcc4e1cb87be7988e6d150d51e23488ba5448c9e5428c422cf9ad90b7c62608f918245e8136054816205182de0b6950a0108c4e39b90ea43b8ef6723900a15084d207e81fe09f80a2077888674b884a1ef872e54188ce53e5d2f22188462108c4a1cb951223594f96e3c586499918245e82f64c58f8378c8f81623cdca77d9c9d615c37a12f4f8377aa0a91c4c6be16192660bd931678c830648286c615e94d208f951635e918245e8bd674ba06a51d9fbe82b81360548162051988e542804203381de22198560b9898226987123e0951d1c4e0668189cb624c9c7237587123555857221950a7ef918245e8a0628998565478ea2818897e36089321c187121c39c46236585708f8f833138f8215283626e3827a61560af07280ce82a588f051988d82ade320bb82ea09987b581ade3281e815e09982ea07282ae033804174bde32482822601781ca0579d2e51d5fbf19494e1623c3da05785c60ff861254694e2623840e36e82a22ed85be3a89cda54790e67025d2f538865268358937318ea53e2c14a055804102ec0ce02e80412f5cf8a6249516543857a5348bd674b95197e7cdba37c5cd33a79cd23a85ef303881d9624cf8a16192652f5cf8a1618bd6499588f05781463284fd71cb901a1d88fd63fa82b66d24c0f0f481dd2f5cf8a16195167fe950e28d820a3038eba0bd93162f590e670c9b5a7bc98912f5cc0e3ae8f8a543857a534823e5458d7a23b85867fe8bd6624988e76a951e296902e827872a1a19f3e05794fa0ba872e288950a31d8881624c20a28d901624689160c18d264829f3e53e86e65418a4e3009d4a2348a1e206588f3e29476303950e28d857a534823e5458d7a23b85867fe988e5478a5a624866e40b950a1ca94e20a88dbe40e8e6e1ee8c3621c88c6827589f0418ca1623cc0e3ae8f8a543820a15e94d27ef868e53886526264bd73ae950e0828a3608f918245e86e2245902a2f5827e0c180a248281ca057816251d950a624951e372868e8188ea26238d8a3608c562ba8aad624cc4e19b8e6e36f94e1303cf8a543820a28d857a53485865459ffa82a8c0e1b889164059c320bd9316624868e1a1988a51d5893460917a623951e70294e1623ceb2372a06a8188ea22e68ae2731588b5448d7a6ed951d303cf8a))) (q (q (ReplayFast.packedGroup 6 0x8aacdca31c8eae3a662a7274829603985898a8c8aa223921d8a7d0e673685b98a6e0a24248cc5753cd727534d9f367894e36b629735ca2933109f4339a9cc28285b470a99f4137ac9b637a417305c9b458a3c25603082957a1c8c27a1628b35c8dbe3109ed58a1cd8e36084f18a0c26a1a482ed7bcc8d67bc5fd728b9fd587bca960c9832a2a88c92130534718a86364d16103135a101813ca3a813607f0a9a07d814ceb2814603b041a039406c9b240661832719f4d5abc2fe5ab4643190a1ed6edcd7e6ed425f09782e1342dffa58348f72719d91078c8f607848f323c8d0916dcaea16d616f2c1a1817b7cb1e85b416f1f5816d416c26a7b7434329990590c5c3160d0627f3468a9a2a38c9a3478ea974ec9ca74e5e8f36f86367a3588b21f887a1d098896d9c8fa6d95e8b28a810a7a2627b022877a1d262731b586da2a48a82272a27189dca922a08b7689b8b71407cd3e407891989cc7a21e980e22dc58d723398d589ac6d62a98a82273a2433559c6537acd2e37a616b325888180dca263935b6b1b786da890a26289a80de80d8eb23aea17e47391de46991ee0a789be35c857e464824676486724288f1a70c82d239a813630d8c426da60372a98a92890a16a15fa26a0a188fe0a486da89880da4538a820378b76006835a00a839688089aa36586ca3a591de80d919185ae242898a26a036914e171861289c91de46091be85a916589cc6d629289ce0a2893189ae242161a26985fe17e473626b898a2420068a922a0802a453a26a0d6a26e2dd970e15f839589bc8d6635626b453a2420068a922a0802a2dc857e0e5835a5c362671b586da27487ad898c2fa443625f0bd9141896c30644342372348235895c3325d9843210562533c582c5893e196116624b29988fe1b69f63363a24908dc6d61b78235635c6d61b680de27487a55c9c8c61b786da7d8570f5c3972663583a2651624b09689a9891c30a44962430bd912580dcc7e466868a45c868e450a036418918180dc6de1b6813604f9b6b22091ad37fc14e1f5887537aca3237a89191c8c8be6da45b724a872116cc5b627b85b137bcdee2768dfd7eac10680d56b32719faa764569f4b782f649756775a7967610c96b188fcc6a3178aad88ec8166ea6237002800e0664fbf19792e10c6c31a3ef623326689760a5622f0ca840a2a7804188ac2fe4e262270c2924976bca6a76b6223157a21f2c4838d886e202885d392591d64659d842e5a762132b683ce52bc0620d543c30f094ad883ca8a30961eb4e182f64ab56af0bd927d58dd67658d83ae5ab61e32c483954dae1ea4da5563199952552bcb120218395527cc4252b52ff2998a6a4bf9562878949d876cb1e0e3568b0238389558d5624bfe1da4bf55632998a6a527934a19d9561525d68a58d83a259d52ff2998a6a4bf949619392ed4bfca6629a863218d92fd882c0860e462070218389880d6765ab83a65a252c328389f68234b972e592d619a93c12e5c67619b92c12e4cb922e5903e37e61ff019871d87ec30e47d61f729a82fe4b361f3193864218d932587bc6721969349527ca6629a948a4bc866652761c701ea1c587ac65655861e70f6845d878c65e1989369877cb1e0e461db2998a6a192864618b9359875ca663b244af12b8199874c65a19992c1873d39e4e986664ae61cb29e8b71871cb020dc50432fd8aad2d3cb4e4108f3986fe1c286f43034b392560c091f9870c2f649561bf29a92cd86ecb1e6ee5a47682998e1209a45811c66219d92d914fc21a811453b14f896a14e61b7041849a10160831a1a0816d5cc4e39955b7223889656d416f05b9b5586cc7922b580661c8502326c902186bc1ea04080412becab62be61ab2318cf57aecdbe7ae60d3023a0d1869c26a19f82ed868cd7a2d28da5867c9ce03282220a5619b5e498ca10d99ed865c46a10061930198ad61e4871d863cba62b9844a309618b2d08b3e4f66187112a10548ed23a4e061572d0a1430d999455c4ca4a29387254eccae22ba8e454ead3b22cf93a95c3d70e0eb83a65c4570f850970d641d8e610b97b151ad8e210b97ad512d9ea5e8842e63548df31b88de34053974e4944a4e5946962fc05e03c577f0b392f55d9d76662f977e107976162fc42a85557675f3990610699a5105c416108842e62f44175e184165d961833339aed85fd1de2cf91a585ec02600a9cc585dd8ce6808432677617347391a622591ad85bc49e0e3616b0cd8f7734e8f75859df7e2dc615b0f799a1855c43662e613f2f5859131fcc7e3ac86c984ac2de164611750684d650d5cb719586524b94f77756821a40a8f7614a53570f798b131fe15a31fa11672d86123ac8dca3a8898a7408a66164a12a4d58bb2102a156003802e2928e3a08c94d2639850614298a94d5dcb6184a15a7408eb2164a12a31fa13e84594d24d593ba858c336639615f826926d856cc7e8459cb6184898a3ac8dca3a89d022998bd6292a1564d59529855db922eca1536c88a29) (ReplayFast.packedGroup 6 0x53b93d292e90a67088fce55764e734c94ed8ffcc0a11a609771ba0969398ad28ff652b0bf9589939c9ce2918ed21be80de08787a66f187ce9396527949a46d73cdd5a73ca46d949d0a670894f51d9c72e2228765947c2f60bf927e56394ee1828d3294795a253d90ce411a46e4f48582949651f0bf94ee947a52754d924655765230238395947cd320bf82f649f85824f4a51e4299c2278a955d947cd3292ea51b76d9589945de1e0104f63091866a3d865132b88ade719650f34c9de1942c13e941cc4a42465032718d7a7ce64ff3a78e9a31c86a1211c99e25f8b6a2115c5b22e9c5993ec13607564f74118d9993cc0da0774d671cb8d6593bc60693164eb17a8df5083ca3208364e723386fa20764e32cf953d937c13675e64db23587a57c1c9be7c164d70a982463c68f7a3e382d215285be04d83620f684c5934c8d20775c5334b9c51933c8d22084b372cd8005746cd8e1a59d19191c64651e64cb1f188ba2095f8b26d9f89931cbca37b64c31c19b1a83780757c2c88a7c264bf715a44573fca3273f64bb2d28d9d825c6fa037a09592dc89633164b32618a2992bc9be2cf872e23b9f3992adb76367649f356a49d929c61a6ab64a32de9a8d927c61a6ad5f233568a1e2809f221c28ade206649b31ca445424ccc642488498e0cd8e8e05eb72549eb5925cf6e1495be324c9be271c64932358d017bfc72a7bf645f254a45d915cb3e26f904636b896272b63cb26fa3c9558c672558556b1efa4554f1d3c62d09569923c2568e6648b5ec9732068980983cc0e683c647f91fa0225465e173649e151c5cae21c550ab3ab90a974cdd321ae648735e8da1920da766268506645647f8088d3a584647b2f099a5701dc062db64775c3939191cc3760f5646f2d08d9d91acbba1f764672249b49918ddbe1d8495f2579035917d0467ad645b30da445915c89221064532cf88f5913c55626a5bc71b69bc5904ddca904644b2b88ace1e85eeb432a3aa7074daf4119dbe36b9eea1d8644736386963aa644336386967e5643f0d1845d90ec95640d64373638e99407d0ca363a399083c20e40764332b38b6d3b8c31a01e8ee190bcd2e37c4d6f35b800590acd8a3aa62fb3728eae8bea2a9746ce9e7468ea9909cd4e71c6423258901675a884d6dcc8c26dc641f2cf88a2331641b3728eae8235d531a59d51905c88e04f9a593c9c88e04f82d23c99a59904ce4e3928d4a6c2484703887b10b3c2ce2115d7f3679d7e32f640f1ef9d6a40ea40b2559c99901e406557864e561640718c866656b631f31ba31d900ca868ffcaaa35563fb077885e07263f719794998fcca7a2ff840e11763ef2ff8aee1175f3729d9f358fad0da3f363e72a08aa6355637729da3758f8ca922a98d968b863df2a08a922db63db7fc8b6d85aca921b68a9e1b7a169800ca7680063d705988d98f4ce1a11a5d2b26d9d298f3d24655263cb2cfa3c17c0c0727c063c72e9840d4ecd3b21c563c335c8dbe19990dd859dc0685963bf01a83598eecbce3325b7b1289b798edc06a8d163b30f78bce66263af14099dd8eacd923619b098e9dff26bb63a30e2838e0258b2505fc17e027639f044840d8e6c73a6d963976e48a29275cba6102480f0c8832a115480320089d620363938e4866619595598e4d58619c95298e3ceb28c5638b7339cad8e1ccaa2d093a98e0c38215d5cff26d9cfd37acdea55262eb28a9b5e8ba637f2e98c1d8decad27cd8b718ddca8a3074d133448ddd8dcca7a2a68d558dbe35682f636b1a09e2d8d9cd8e3a9636325d8a298d7c37612f635b2b78ae224f635729f8a9a3075b472979b458d4d2464f2634f1ce87b18d2cba610063472b9835d8d0cc36133633f0599b718cec0be076633770589f18ccc166075632f4338f6e14a632b2f4860637b63272bb83598c8e32219986765236323561865e5305fcf35c9fcd7dadf6a433631f23188798c6c74222063173728e4d8c4ca621cc9b658c3ceb61b2630b04184cd8c1cfea1ff48df2378cf18c0c6667a462ff31b8dca3a6a2fb77d8e4d049cbd204988057bdc7ae7bd87a98bdc3862ca4dff1cc8dfd8bccaee35562ef21e88821cc88e98bacc8e1f7602b29ea0298b9c68a31f61f30f785bd24bce52272892d7c6db1a0a55d834318d9d54cc62e31286ba331908a3ed535b18f863254c534787c93464d65a9317d8d3237c5a6f3129a5a4248cc1696cc4a82859a77608da9666c9da7c6559f6ef857553dcd322f18ded53acb562d89c81168c5a234c8d2e53a45a353d8d3a567459f16799b269b85a66a4459f16899a61679999168c5aa1689a598b8c6da23f89a9787c9ce0879e1d8b7c3ca1e180758b6c1560e0a2ad8b5c97226382958b4d8e268f841e66362cf5eb890e5d462cb684842a66062c729e8a8a2dd62c3095809d8afe1063b58aee39062bb1b98b4a6b457475d19ac20eb99158addb921328c7631787dd8acd9e267d890e6145d6f25e9d6d8abc73a0276277037a276899534718c9345)) (q (ReplayFast.packedGroup 6 0x32f642320a88221f188e5901cc022328819825c9023575f930599ee722e9edb1f1887978dcc1a3945d2334e9de173dc7c692c888173ccdba2f2a4e972fc8ca33d5b2b2989d21648c70e24c476f2de970d02ac0aa1db591b1f188b27c758a336386823a94a0b0f784911dac7c60d043f73938e4a2fe8d5d0b3df920bf96ae0b383f628280a203694ee0a293d22d2876a565988f34e988d1dad3d22d2919e468874e29389ce71d89323498d4a35386e21da872a1cb959222e87c678d8c823f78eca2de98a13f7ca4e72f476b26f8d9e3f78769513c3366484a0b0fd89be0bf94ee513959634e8a0a7b99535282d91a282588f7569b5a4298d9d282c2fe53b944e5658d3a28295a273c93d1513c3f65ab82fe28295a253b944e160953635e9cf672b544f5ab89ce75d82220bf82ce46791a2787988e56488ba1f181ce80c944d623c2fe5ab91a24678a0a56883f62cf89ce7879d76088872e225a50a8259499282c2fe5ab94ee0fd89be282959634e988e778a4ba7a49535623c2fe5659eda53b4a0b0b382fe53b919e4689f922829536091988e56b9fa25574a0b0b396ae0bf919e4689f9230088d2293825a8679e1e23e81ce209882228287ce1f280420249b29646c5825ab574b5d2991a0e899716cac25a273870a26a8d866ca63bb179955d825cf8a0725d5395890e50fdc2fe0fd9d5253b95365659fdf34e89b67b9dde27b6d0a66d69d59754e4220fd96ae0bf94ee82595a10fdd6ae0b382fe7e489ce0fda52a03798d62339c6e1be9de64678b590fdc2ce0fda52a83285890fdc2fe5ab82ce7e48a4e2348c02096a19e273a52a03786fa78787a620687ce4679bc50b3c2fe56382ce0fd82fe53b95365658d7a75442cf0b383f65ab82fe53b959634e9d5a6d690a692e9e9316093d10fdde920b389be0fd82fe53b95a254d8b3e35e9cf636a5e930fd82fe53b95360919eda7a495ad7b6c2fe7e483f654d82ce26f874e5ab94ee2738a4a3728eae7d58d267789cf74288f7a810955d0fdc2fe0fd958d727c73e26a43f70fd96ae0b389be16082fe4f495ae2d2a3c25575147180a0fd0fddf9229296ae09689ce0b3874e26fa19e16082fe23e8a663728d8e892919e26a91461ca9c9e56888a291590064219fde8ee959250f87421cf9cf642c8b7e1db876202886e27879c660108d4a35387d66c28aae32083f62ef5cf722893d2273a456421a3ba50f919e1d388fa92e8d267199c726ec871e0878ae201087d628a810e1175c9f37289ce2929c9d451cdca2738a4a1d38b3e2d291464f59c9f3ab9c9e7d542cf0bf9cf656395ae53b8d727b982fe73d95ae53b82ce54d82467a4dc925575b2f3109eda72642cf5ab82fe5629f9274e88fa73d95ae27480de563825a16082ce254894a6cb95a2946959222387be8a2955d6cbd6ae0bf829e75e81369019e926cb82d10b3d6ae0bf958a09685824f49f9274e88fa73d95ae35c89d2037958e90895a22d08daa4289d6a70ca51a564888e31087be0b38e69946ca62784a45b7fc8b71908d6ae0bfa519905c06e1e95cf70bf9cf65625ee75659d5326da58973dc2fe5ab9d5254d80de53b955e73d9061754d6ae27480de0bf94ee563825a0a581fe75495a27b9a0975658d3a8255ee70bf96ae16093d2274825a3639f923728a6623e8a4a6d99c1e1ca95927f790064119d7291b87727b95fdf223a416726a45a5265d5336382fe53b958e7e48dca5ab82ca3ab9d529618e9a42a949a5658c36564813e26d9fde75687be908658b0869fdd961de1e2738a4a23e8eae3728a66363a24a3a68e9e42a8c56153a58200c82b281265833728eae83e9dfa71f9c457a4d5ae9019e9255758a35f982b6628657f36f90dd95ec66a3c96577179943d95ccb427644f873e18f6170bcdca3ab9c2d95bc20a246656b005803a08950ab37290a97aac0e29474b5b29388ce0389c6e1be8d4a1ea8b5a7aa8b65959dc7224f89ca6ea656373685bd623cdca3ab988d957cae21c95d4b1b991a916dc06e16d464735e9cad18fc63e191588f234988e7524fa73e98f39956c93278e9c71437cd7243765572938c1a932655301a834d953c14a072654b07281de2308199930c9d2088a4c1951c32e0c98575950c1ca0778136221884194fcc06185535b193935994eceae31c8c022348cf994dcb4292a65333498d3a71b92958e0c26e8e0437f0dfa2ad8b6cb4233140bf02f826e8b6652f352a4bd947c8ce07764e71d8a4a73f79cad7e4c2fe56a82fe7e494ee26d8fc636e955d825c5824f49cf253b5f930bf96ae565a51e0bf8a5e2919f928258a42929958a26f94ee54d95a234c860a0918d7a7788b3e36890a62f09c2237c89e67ce872e9329591929e51e8259f923b382fe1608b7a53b95a2862860a9296097233a0957e4e51e0bf8a5e234a4e68258a4256289be53b953634c860a777824635e9de256b90a24299c2237c89e640b872a1cb9f9256460973b4822282564e794788d20bf825a160a19e290a09694aa4e6) (ReplayFast.packedGroup 6 0x519b7a3e0806a115a3c611a477f03781ca04d857e1df9626545860a4c1477f26480de76d858694792e63b680de077a47e76d81ca1619b7a1b28ebe07f8d5a230888604d857e94789d23e18fce0558996531806a2c8a5a6267877e12a8eaa36c8dea4cc8b4268c54c75c39a6e11a4b2301a9319265c3968009631264c0de07788c222181ca04d9db615f858694785c64c19b4e531858615f80de072813607781fe76d85c64c1a51e6d38fce3b6a47e1b186be294828235688c2274815605281ea2c8899601aa19a08c931a1308906264877e7a28db237a93325b7cb4268d4b2342783962c88b1e5b7499704d8fce265970d07ac1ea0ac4fcf4ef93ae41893c9265e47e2948d5a2cb877e69b845e0fc84aa1f796de262899628a8db23f38de95b7cea68e496de5b889a96d3d3724c5937e4b395ea4e15a6f8dd9aed3f3e47e4be8fce55da07e5434deb55595426d38de94c1d38258995524c1957d3f3c9b62469dee7058d7a43395565348fce54a563342783962c487ad580c10696954d71848eb2391538f3b680de94789d22a18a96005803a16187264cf82320a5533f03789d2268a0b29368b713b6ddb60378eda16183220c98a962a1914a2dc970d3b6ceda161a2754ced19a46491de479918249191414c7c60a17b94e14c3d51a17795814beca3e29095e14b9d3724df93164e192ce4b4c60a57a4edb0379e1e94789d276d81ca0778886230a61e161857e4ce8f8a53585c61af86c613a8f823b6968a4b992d24cf931e4be836665752e715f92e6521952e1979a0d4b9c0de07788c2072813676da51e091930d3b6c9d2787858653586c61af85c615f813623e8f863b692e64bd823a4b3938e00781060e294f68c99bb20d6931a7198a7629e899e2808c9a3aaa00668354f78e9845d4e3dbc6010931a023970e5259ff24e354d796981066f1931a11a8ba630787028dd9aee1eb531b6ec835a2b687ad3e1d4c63e194f6091829e4c64f8758094d635e82460a78f85535c60a535560353d82460a7860a542947695e9505531d4c653d8d7a0a78f86580931b52f866a4c64f8752d93ea19a8f85580d6024e893de95e93e1580cd7a58095065298d323d8907691b56032f195ea5429a6e51d55eb34ca52553dd5565209546534954255393be34c8c4a2f18b4275f54c72598246520954655393be2d0a5094e3daee2dc8a7a2b6845e4d0c106103533b03789d21c1a19e088893a8dea0b14ccd51241895794c6d61e57e8f265785313523947649194bd4c3d30e521952e19793114c3d30e52494c64c1c6564c1530f19a930e58095ea58c829e3c9530f55f930736e82a67458f1e736a13a16e52e73b692f64b9931a4cc938d4b9d3864cc92e64c393064009c22813533335e935236e82a2135932f1949ce53b6d32e4cc93024ce92ea4d0935a3b694f54c4c29e52095465508f2655352e74c392e64c6935a4c4661f03781ca7879d3a292a4c23e28612161835a81b63a7525a3a65c3661b2e084620d3661726d950d980c68e31f951a985897e15f82521a382e62868e5a29a85ee534a61a11b86520b7a3a2980996e1b19961985c68e31f951a987951615fa616534661f094868e0b98a263aa8a1a28190ba78c8a6a2739f1a26a8ba245e9bc5986c2520b98a0678c951e460917a51d8c7e05a951a5459f1a985e02235e950e984de2a983d0ce4119f89982c062395660718886c9980d4d251da5ff0d993ad97ec2de4eb638704183fd79bc90623e823153fce3e79b53ab8e193aa2d294fd97dda3632d9a257c6c9ce0889f19345cd1613b65e70948ffe0b881da0aa9ced745c2a609186560b44fc33728eae6fe4f37292a0fa7458e412aecaba0c686d23f08f356dee5e611a9b7a11565e701a8b820d6846229e8106128840d10cc432979630b100a30a10265f32ed8409809c4d680965ef15e839197ac87221e8742061619b111834d10cc4325e9842e866443310c84365e465e7636975e10ea199978cb267d165df2ed8401976ca4a3728e41975c1ea08965d31929f85973cd7a3d8612b84a858d972cd8e3aa65c726882e1730ce6a730884d970c2520bb65bf112a34596ed58a22b95a1704c94e704613f2ee8405696e13e163535b2239a594d1d35a4d161a326fa1a17e3c68a7e3484723588457f5c9b27f5628f274a28d097c2aa097639f2eea39d79ac9be79a5d477d99d45836c89e3314b932e28b917d5c03a8364ef72929f550fac88a3bd431f0c783e97b8dee23a965b733f881633c65b31f28bbd96bcc0a232882596ac7361e865a71188b8211541731cf8171968cd3e93b659f803a3b63944d632b78d61966c6de1b58829965c90624084f17e4cc8e7e4631b1f1a3197e3ceb67e365932f28df5963cd3600165872c58d9537fc8c237f4b5f2d7a585962c98215d55271979525961cb522ab65632f4880594ac7ce045651b30288261f2a39e1185f6723f9f6593ac42266464b33728eae3a68c6e3188a6623e89ce77e89aa009874932fcb3e)))) (q (q (q (ReplayFast.packedGroup 6 0x9a869a0bba42a8f181624168a2678c8caa91694c60b7858253b830a499645b89f9bbd90ac69a09a82ee538815e482830e90a63c71a6826a0bb920a538a3c690ad4ee980a3eb0c192658f1c30e48263af4168a267b163a7057a2818dede4e26a63771cb87be95062eb03681c9226c72e2268849796cc4e796629f36f8e65049c7be0495e0b34b8d72782602f290860e80b491708289158a5d01675a9f098a4c15e3e09b1a072608b28da56d7b8e08a7b8627728f812291962532928a2973dca4e73d5d0f74382c5817c25281761fb2eb87dd4b5ca2228188ce1bf881d4b1c6623138dbe39b467719d865e19892d519dd2c619d93cd878cada91661cb2bba3bd866cd7239a61670e3a1da90a61532b38c1d849ca461be8819801c69e0608eaa2878a2622089a20bc600335c9e5d7f8ca3234b9ce97f6ceb69105f6305a84a278c5e5f34e9d29753db922e9a15156cc89e75340270098032063559b2409bbd53cc2520b8548b04ea5054c9cdba34c85f61358d7a4bb89de6a49d12430895279752ef35e85ba739a45e3e552eb34f975918cc6324bb932618b92e94bbc62a18e92ed06bd9fe6818cae68041a706b81a65bf463f2999f6118cc63218f478310a98b1168c5a256c959a34f94f1022c782022874951fd70a06d974d4bcd48a4bc865651f547b16a847214c94797e8ca6639da2e97dccb0a1dd8b797d7c1628695df334b9e2a77c9cfd7a0c2ae0b85def372a16575fd2f6725c2f64985c4f02d80de0a19f456f6c3be878456b8e8856a6f65bdf290860e9645b7b1cb9f716d3c6861b24f9319885ea3e49f6d325cb068728c956cbcdbe1969ae3135a29e702596f0a885e687c56e75b9a3a265b45eb36e85ea87c5a7336e85ee0a885b963bc6be1b19a0d63adbfa60bca26416484f40d900a255884d026c09a0e450db36e90da37c575b36e84d6178a3e95b8c4ba33f45db176a10158cdf5e3aa56036c6a55953dc26a0b954d7198a57d531e5ca363a1ba15d538f174a575045c7da2ef8a26045509f1048c253d3c98215a8f49208cc0a2084f4b427839602589a93ceceea04c4eef3bb82fe0be92153bbe1fa4d8451314482b60ae9791144d7520af985113fc4fe1448eee14584fa61b451b0ad82ba5d844ff3ce84fe642850e63a44ff13f851a63b4f3b60b983214098393bbc512619850a620451314785121419a61105c01e00380e9050d766105843a109975903fc0fe6f781423bb8f49000cf3a3d3837200083e54cfcad62dd40c32749bc601080c21e953331a38c7d4c6c162231a5e54c1c25605482e14b9c0de2748a461be8ed2233a4c21e9821e7a09bc5418c6be1634fcf47c830e49f4d07482830e53b46f72438d061bd4f873729e8a3a64f1f15384e93b6c3a26544deb4849c964824ddf3778dea60f84fe63c4deb14484fa61c4ddf64398861419a652c8cad235549970039601264c00a00882328a3477f2239b2d0d2c5de69942a7894902901dc58689d857e4e380de07281360d286122648996037a51e3b6857e76d81ca04d81de230834a4e3858689d861226482a62748a521df80761b28e1a11aa3267fb9bb22bb806a2a3933e0a54077037858615f9db6072834a2c8a51e3b6813607788c24e3a27618489920a99b7a1ac807612884612c8c6122748dca31f8eb2859868a6de968a75b8ddd0a9d4d24c5950a541951254394e20918a5e3e187be23b8a2e0a986563c78f2640d947636fa2e65474a5313a9c6207c82951dfd38e161a2760d2861226480de07788c222181ca04d9db615f8eda9478a522c8807607f9b7a31f8dea8e4877e3f39546550954e8a595593f3c24641893323f3958537ad3364e093724de938a35f9fe101dc34a18480de072857e16189d28a380760e296321269bb2115407703789d20a5824e08e9d6e8a3858615f81ca2c8938e89d834a18489920779db63b6a51e377878637a845601d9f8137ac1de230888607281360cc8b82863800e95284c2189868a37a93064b98fce4cc96194b9d55254a92e65525307585962a56192e71778f753f3cd7e7e8956e8a4957137ad3364e093527249389377c7ae6ec970d2c8c9d285b86ee5c39bb22e0a0b28494a5318494d639186c22c893364d4938a1968a51264c0de0729db2094a07a2644b238e48a53670a3ae682477f57d961a84e962a3109a710d2c0de07788c2072813676d858689d857e4e38eda94789d2356877e76ca28e75b82968b59f12294899a09384ea2658b226ec931a0d2a0b2003933e2cb82b29528a8a2a38b061f78a2a377868a3a986c637a938258995525459c4e55f4deb91f8d9e4288f1a61792e637a8f875349d165384deb67d84fe6754b232c8970e0e5838a126a3761174b231e19a6e01d9f8211749974b38fce4fb477f03781ca76d858689d857e4e38eda94789d207f82821df815281e814626589921af86c63e09e2201a8a1a2c894f64f993be4f793ee7f693ad2c8cd5a113840e3288a7a2a28b725c393ea4fba47e6b84993) (ReplayFast.packedGroup 6 0x46d1a646886d6477811a46a8d2a08d88d24798dba17582a2208916620b90c23e38d3645c862e1734d37234823647985d620b8a9e00d86d6208840a34d482f2908dba1b586de78a8df634b8bc220b91bd34dd0c270c9e8e47b82fe31c91421a7815e1324823234882134ad6e64684b37291a269046d1ae46896e647789be046914e2d282fe4508b367c28c3634a9da647b4d2b8eb85892cdd1de2d2888a26f872e401900a4119dbe43b9d9276187627a3919202b86e647b9e063f0912689a91bd04ac8fe1b689ce18f411b47782fe450888a1ef872e2a780362a4802a17482a20c291260368252046812a40090e67c288427a38c3604d91ee8eb82ee1a7840e45c839a80d412b3c18fea895411b0c2912609480da29a87be26f90fa1cb86ce0ad812a04681ca950815e400900645c9cda6d69046723862e7f591be27385828b891824648d6a7789cb26c08daa34a8d36371824a0908b35895ca3e22282c66d281fe1b9829627391bd80dc88a1ef872e7c2a03621061172328c0a84960db34ba61180dc48a121992d7a9c20a77c5ddb3729f65765cdf27089dd96b8cb3e836596b09a82ed657db6a45059478989141050e256050542f50b98cd64dc5ee81359332898e415b9c30e44343cf0f3a6095a3ca1628389a9511c9f627e9ff150dc0d2077542f5e5841a65f542b281a035507d4c218b9585501e0de39553ff2929ca271986d62ab53972929c65456cd8e3b2502f0f1a3253f4de4a34b9ea525bd48245694c11d9c72e23b86e640b896e3f4900a1d9515f19f86861a3862653094825239ae251d515b4989fa651d4f7f98a85213bcca6a057a08281e8ef228682ae26089a63d28a8a2c7840a1324ef3057a08212f84ce0ab9d9514dc53614b8591169c16271e8a220ba45371699db69979392094a07a500836650d8d7a169852e29a8f7e457915a501942a4c69f0626f942e42890b6295872e3de939614d9fce50e8eb61a3a0725b94537456852e18993fe14da50a50e8ef23ad968d4e5d15a14b853a18993fe78ca50a50e84ea3ad995d3dfd3960d9865250784d63df541f50289be535941e3ad868e980a5253dfc53a3df9cda69c543750d86520a8a1154e5cb4a51145a74e4825281ea65e50083663788ffe0ff852e999939676c9c6264c995e64d862265a85a6182940564cc25281e94023ff83fe1b086c650c993265653972de93966516667094a07a14ba2075a2a206072665f094a07a51893329979465998ca4e6ca665f4ff94325059ae30a88dbe1779ae1996ddd27ae66570b88a2271e665343b900a7c260c72cf90dd7a6c72e2258c428319e99993c20628d9e5d800c21a8005ac71989ac5800ca36800664b2888819970c69a09a82e62899d1990ec69e057a5c17b5cdb635c888e1ef9ec2310a43a7b5664704882c5990cc428a29e9940fd03e813663f430a04d8a2e28a90ee43a439663b26d8d2e921663734c8da18ddcd7e39a47671d980a28dd6633837a009978cd4697857d71b997d5829c906829662f34e9a7d6cdca4e6cd65e728ca5e5419c23e419662b3da8f7d989cf7a6c153ff19b865a4ff5a7f75685de0869a7d988cd8213b661f3158bbd6e1c0ae6e165e726c8919658c8ce20959330d9865264c85a6658595b0d99959964c55e876471b01b871995fc8167d4657b0a2909a1eb65771a39f8e7178a267b4611750d8dba506a1161789ce3738853995bc28e0a089a9952c38e8768d8a72965270bb82ea2698a26818650b0e3968a0e28a92002a0a9941c9ce29a82528179f1a8f88169656c65265664db3e59c8e14e5f6700d803e0ac9f65919c8be7c763c735e9c4987cc2fa48861e72a38b75712c21a712610b8419072391507b2729c6671c870641e51ff0c191fd712ca368424f3b18a9c49278ca4a37289e12d3c9ce719431b2bf875a0138abe2ae831a2f38b4d3cbca468384acb0199f5123cc16a42344db35e8d2a13688f11bcd05e3ce45cf173a1f10c5caca1bc8f2e0c550f78f1951e538a1e6198947643d92668e9a09d879d0f6499a1e682750f743d857e53b61e78e9947687995128f1951e5389eba43b900a09a90f653b867e0bb81367108dbe45e91827d78f82919950a53e935a4b59505919c136058950a225872e79650f71ad8d0687995128f1951e53886368e9947643d9eb98a5e2967f561e78798626538a3c6547867e53b95167a390f743d8fba17486b9879c26a0bba1e6057920a341830690ac57e49961e709a82e6289829a70f82ee8f1951e538917a460947690a94ee15f92660c1920a3e0816254295161988dbe35c92c64399cda6d69c2265b9416823951a2909cfa78a950e349a0e217b8df616f8bc287960e301ca0e1823ceba184a08d90ae3c654794e2198826a0b98a220a69c3e0bb8dbe296917a46086b6174830a34192663e081627c6950a543951623b8a367f89e8e54690e640d87be3f795058f1d4e21a6905a2899bfa90a94768f195123f08eb6546861a53b85d6917c62e67763c7)) (q (ReplayFast.packedGroup 6 0x2e3847a8718f460f958273619bc93f3cfce49f83064854fcf0c28fcd4bce2ce5e64f4f2698f4d03fc48603f4abb18c92f1013c04e2ae46f714386f528ec4466b341c30709825049ca3a04954372339435822cdda98760773ada5750c5c68e949405b0168315245c9ba245431f10a831d415c44a41544b312ca59180dc54e13b600726ea0897fac3be8884b233438b210dfc26e0df5f5b1a5a3817b8e16a029502f018902d7b5c11291a5ec3044a13d5c9d7260295eb31269bba2a2a1b57a9c6569354daf26f8dad24bca4a24b5d8f7409d8d7a6ca569035e433aba2fd781c88e8a65e030f4a2dd3bdc9ce3bd4a2f28ea5611feca2e1fe431f2e2831d748c9b67485ddb293a405558c0e282b437f031837d193c64e5584d4701a8225025dfea0e680963515dbf094a19e3e044b712da1b9769c1f66b95b5f13d9b5d761c30648b5d4b48983064a95cfb8fa920964ac5061439929648ca4664859437d69a4d0e9d94263483a66865c53057a385703cba66fa5b6b0ca800e00d810682a5adf78c9bbd6b3ced60d38a7a0038409651e3860ff82ae0ba58d70c19219627e2c633c41272248125035c9d20358295609c1b65e7576b13383fd5bcd1fa0c192551bfc82623986fe20a56db0e785915b3c4aa62756331af9e3146bc6c661882b65ec51a705784cd45ac6c65da50fb5aba2264d84fe329f9e013f4cc8e8014d6f1a78c8e0609ee28018e7258c4c3f32382521a7818280182f22679e4130ecdca3ab8ea12cdcfd247947c35c387c127cc2ce3bb40a7029919923fd00643a9e9920de3e6089893d1f0c4324e446eb1b5801a00f82268f989391b3cc4e1928e6908dccd63349a2508acb4676140a702991dd080ca66651411b36f9eb1029c22a04691ae29591ce0a8823627c91e636e8a4217b916a47b96ce30f8c3a31291721a28b3646f88ee26d8d2e77c9e2a080821643090d6433903a3f8902641187c220d89120299de246440a726d90fa1b388fe1b6863e16089d2453a17e4699d8636686ea0298d6d2cdd1e64738a9e2a0812a2cda26a46491aa3078a061738bc678896da19591415b3c9f247985ee2908dba08d82a208a91ce46b8a565b391be2cd91aa223a40e98f56cf27c91e636e89b63f1918145ad1e62959ec27b590e646a9c222cd8df23f4cd2e46f49f308d822a473811a46b86d63f491ee27c8dbe7ac91be43a89ce29290467199182349986a91b9192160914d3f4d1ce46b8a9e00d8a9200a8eb24cca2e64508c9a45c819a312813e60949f308a91ce46b91ee36f9eb24399b5a45a423708a91ce04691ae44989f208d91ee36f8d727ac90ea3f498d646fa64e4604fd341189c685f8da927cd1ae046822a27c91264798dba17b9ea646f8a4689691e61b586de2078a4222188ce85f91a627186d61b7882a2f08df643590ce3f8904676188f602b919215e914d27cd1260a88a9e4738a8246a87be2238a3e27c91ee08d91e630785ee2f185ce5bc86c65b349f32958dbe99042374cca25d08ac11a46b8a563f491260a882f60c19142443822a46a87be28f82364cc91ee36f8d726b79ace46f88ee27c9c1645add5a460423728f87be0a8912629591e636e823646f88ee8cd9cf908dd1e644982f64509b6a47b9ea2460422b1b586de08d88d220891e645a8dba290822a2919c526da881a47b8bc27929c0e37d422b47991260068aa600f8a8208a91be3548d2e082985d6dac6d62a98a826da5c531b58aa62a09ade47b9b6b3ada06681ca2416b7c65a19891928e991716b3d6e66358982469a07a0fa917145ac5ee1799169651d33277658d727296e729286d6006803e089893154cc25281e4fd3046953246b96e63f491426da93393f4c57e094a07a45c91923f48eb64cc868e819a26a94991be3b9a6013f4d1921948d7a0948a6a89b91a61b591ee8f88dbe4b183ea27390e646a91be73682362088fd265b94615b9c57e0465533651811a54c825229a801a2a48a8200a858615f835a8f8839627482922dd96e554cc03600a8eb654c56f71a39e215b9d70e45355331a3a576063a52540fe01a91d4d2b9839c51046c11a4688d2a891a26e5b94d2b468811a34a91de46b91ce0a8903e46fa27222188ce46a87be28f96f689185d2037a2662cb82fe54c914290e91715bdd1ce46891de46b8a562a78a9232491ee3b28dbe7a38c4243996f640d503f0a88a5623b8a3640f91ee36f9e8e0c290e6449903663587be46a503f40f89d2891503f0c2912689291923b9918134dc30e488482f274863d046d1de20b903e29286d66b389ce7198d2624c81fe468811a8f7a17e4608d3604a8d9e4649adb4298f6a6bf5acf89191a140fc11a473811a40f91de85c88da8f786d64698b3e6b39d4a46f503f20b8a4e468811a8f791ae174a17e85c91ce34d8a663729f660c3830a4439126094953245c869e81d4d372a78a9247391ae47b8c923b28c426b6482f0468ece47791e6460a3de34ca3e685f9add175c23e94045cf36e8a561ef903d) (ReplayFast.packedGroup 6 0x8e8828a5c340fb5548d32461918e4628dca28996f64ce85ee36c8b2e53a93be395833a0cd833e03e990a55240fb34c85ee0a88a4223b9d5a69f9c4a0be901640a9c161378d766d18f1643382c637e80fa2e187e61bc590b3758dca2858a0229989ce891a26272082827fc4e572808dca3758a265bd933a46294ea39595523ad8dda3dd954a273a2627318d56711990a1af8ea5395d5520cca2f23958f768389549760dd8278a5e9717b82a2135865616ea4963e54e7b08e8df20168e7a7a58a0228996f63758dca36c857e13ba3de89181fe17b82a28fba13a554938219582fa16e922a3e78f2a74581360a281c98fbca4234c9d0a4338f6e411a46e8fb9fb24cd63ef491a3eb16193bd8f7cd5a8e08d3e0869df28f3c5ee0a8a13a554938269886560be862216e922a01d8f965719c169796383583a3ce4de5e9728996f615f9e0d39ec05a28996f64c58e7a0be920939ec05a28996f64c58df239e86568f74e7b0169e9628996f64c58e7639e823a37c85ee0a88a4236ca3828f7c57e5346383545951235ea3825059cf24308f8e17a9ea651d6383545951201d94fa2cf82de1b1a4a17a5ce7a08e8df20168a265bd85ee372857e4c594d219595166a786220be920a01d82de4ea8b7a6b04e7b08e8df20168e7a1a2951228996f617b8dda37293160be920a7a5951601d94fa2cf82de1af8b7a6ab5e971889416100a14e66b5e0f586954e491937d665cbc656845f7416a129016c5f60168a26665852e163599743e905a54d4e8f0039e9517dc5f62808dca375a2466f089ce783861a08e8df2016a36217b8dda2898a1629982524169e223a48e8e1a7809654d949a1359a5e665995517dcdca186823a37c85ee0168a261688d5a17da3633bb95a60b3936117dc5f67885e0f01694ed4c1c2524c19e0d72ec4d654d4df3016955e37c9cba55e63370bd935172ec23a5389cba09d82f64d4a2de8bfc68e3ad8dd63768dca2898a02416a08281c9e320c586ca696a0b64d086228fb8d558b7c3064845cbb55f927a34c860a2908a262878db228096f64d48a5e0a7a2de55d88ee0869d5a405902a705903a3c590ce0be82c637e92121f98bc272e956d8b7ca265bd93520a7919a46589ce15f952a09182fa484a29a523866a8b782d23c89c8e973a2cd8b7ca1e04d813e8c795718a6ceb63768a021a28c726a49891061c6da02997260618c6e2204df3016955e538823a2908db2182a29a55f8d3237c90ce411a46e8b3c5864f2629b1828a422898db255f8d3237c90ce411a27249e9afa54a905a4d462730bd9279709d076973505f1359c25277c5e2271823e1358d7a1949d122779ce5000d05e000626b09da129899c3d6164625741692396fdca2628082e678c898282d5a93944a26508eca2608e9a925bd9bf56a4c23a372805a6a4a25656a626733ca2632b58ad2719625b2ff8cf108ec23a8968dca897c2f64e1423b08e8a26416858d08eda928968dca2898db21a3958258985de0a8a25e820905a0b994be555823a19484d635e9ce5897cdca761625b37292ad895cdca36c857e56093865899556177a07d6fdc05a37295a93a2ce8a3758dca2878a022999be2895a5121c09bf620a470329d8a16280a0b6719802207987027d162572808dca7d586ea3a28dd63559c8282d8b1a079968d6a4cdca546405b372805a546a25601685fe37286b61869a922899e2239e99f9895cfca289905a0169a930bf9315025cb260255a534ef84d64f245f739e9ab5016cdca1ad861a694805a8958dd6289905a13b85f63768db26a48fca7888e921a794ba55f955284e9cb269799969365a932908db234c9a9243390463678b2e0c2830e34c8a2641685f61ada25a49e932649b625b3758a2641684ee3728a167888e7a3a3869e6ad9a661628d5a7cda2f237a80da0f589ce02562570169a5217d8db22908f3a74c9a913eecfba1ae4f3b0bf9381016ca263ce905a01686b643e405b0bf8059891c9ce6f8405b2898f3a4169a5217d86b60168d324e0405b372861a67d8dca1868dd62808d5a355a2f22ba8ad22b7890a2739be20a28059743ca420a89d0e78a405b67a971a63299e21d683ae10c80593cec62669485f637286b61868dd628984ee0bfa2463ce8fca7889335891e2460bf9351891c6261ad8a26890c2e6094858d694c2fe6948dca4e1456b1608569694da523729581694cdd6289905a13b8dca17c86b61869a521359555694ca264168dca5558dda3728db218a9cb26948f963a4869e7239a5e14e94be665c48a11e980e4d09995889cf8e3ea604709a815e0bc559b24195993efe0463ef9439888c4a28e152bb4e986724ae56d30b096d1871c35600389d586ec3ca39561b7019a55d013c75a013617324088fa357616b2e68c9984fc9728d8442784fa16a5de84265e4616b10e842a65e613f5e9998a10899ed735dbaa8729c65061c02a00d818526cc9b273560af29889862198a291a8c6a290d86ad6f2c02200b81852f6cbda2f84f47))) (q (q (ReplayFast.packedGroup 6 0xed9d4a5d98bc61bf98d649651877b48ea5445c05a083868a39d86ca44596ce0838dd614f80a67158dca1889186016820e1a280fa3758dca6fda2f22b7845d461c0fa289905a69651170838a26016868a0ba4b5f290929a4a79d0a433904691b8bd649449df3758dda715989114fd17a03e911e08e8df201680fa95a820e1a2832a2a1832e3758dca0818d562d78d32475420f03e89de08b85f60168df208e820e14f82f6445926a491929d445c21a4459df249c51170868d3e36c9e9514fc2f61a08dca49892961978d5a14f420f03e8a26445820e4169249083c5f644589de08e8df217b8a26083905a4de420f36c89ba083511703e9a5a277c0fa44589de49289de17d813e03e805a08e8df229091864a992aa34c9d0a433904691b857a495518727785f603e823a37c926e49192a9277c23a37c805a17d89de0bd911604f912f15e8e89277d11617d8df208e8db20bd93364bd89de4e05117016868e03e8dd6372982e2898a020b99e326fd89820999f36355a2f22b49be20e682266c6a26517dd11603e8a2617d511703e8e573959315061dcb606193013c8c6524bd4303752830239e9fc53a2d3824df92ce39ecd32237cb4276048370bd937d137c536508413f03e805a3758dca2898a023ad813e1a384de60ba0720b982ea26982663a98c6e8bf818e3a39be269644df01680fa7f684de69647e70c9832a13044df0168eb604f9c5e25f8a2635b80a603e8dca2809f568a6413f04f80fa69684de04f80fa37c823a3758dca1f9a12a33382f64cd8cce08184ee17b84d661992de4e08e8e34ca5f26988d568bc8ade5d947e703e813e2808dca20da12a016813e3ad80fa37c87e608e44df04f805a3ad80fa37c823a3728a0218884de20d88de1f9ccce0bd933608185ee0a88dda36c84d608f938244e8d3235e85267398f6a189865242992f68608c722cb87e5333d24a48e924649b483700f801a1b58835237c0fa04fa129137c13e03e9a590e4c4d61374187195865e51b413f0168eb603e823a3758dca2808d8e1a0813e2a1a56a95189827d58d56061918644e418744582f644b413f0168682375813e3ad8a0237289822379be235682626ef80fa37c81861b2862211183922ffcb5e0ad97be5f685aa5e24b5f625984a16a986d0e4e47e48e418701686823ad86ca0168682375813e09b9fda3ad98a23188a1e0618a02372898271188de6f88e7a0e4862237680fa26882626ef8bfe2d78cce8fc845e003934203c81ca35dc95e35d4bff3568e8a5c38f2213f86222ff845e4d081ca5bc4f234af82f64934e8b3a2800e8fca6053a2c0ea03ca492235a44939ecbd601648df0169fda3ad98a231b813e3758a1e0619c46363898228080fa08ba26209882260178a661c08aea82c8e8a09ba5123a3819a07288dd2e1c00a7af413f375805a3ad98a22879fda0619c462e180fa37c813e1979c95257c2f6257413f3728dd60168eb66288c6e2879fda0619c462e18e7a3c88c3603e82f648d813e7c888d2257c2fa47c413f08e82f629780fa37c82a22908db24a492624a0928604f888a82887be6de895e4005237016868203e823a2899a0a463cd328954f230168eb66288c627f6868236380fa08e8dd63728a022998f2208b8d5a461c2f64a58d3e08698a93c8e39a2729be26f0a5ee15d4e7b03e8e570bd92652e1d3160168eb66288c6e3189fda1a080fa08e8df23728b8634c8d7615e86ca1888bfe39592367608b2e2d2a4924904e57016857a1a08d8e03e823a3758dda3728a0229982064bd92ce3958e7a15d9b326f0802200b80126f8840e06689ca4db80f26e14e7b4b392f66ee8392882801e8e6840e6e1936d395cd3208b8d5a6174d77492830647d4b8703e8a2689547e789698911bcc21a6b544df1948366738433b302882503eca0201680fa4608a265bd931645e8e7a3ad823a37c85ee3758dda3728db2545833a1a29fda31c9f96534989225f8d6a1959a92356a0226a686222ff8cf22d794ea53e93ae8689ea6428433b03e805a5458a265bd931639e8df2287947615f94d20be920a0ce9d163c89c8e973a5f90cec13604fa31e54240fb0168a0228996f637c823a3758dca03e81fe086a24615fa38103ece7a0168df208e80fa28996f64e0833a0cfc57e4cd433b34c8a265bd913a4508db23b9937a7ec89ce3d98f8e72c86528a692f503ece7a0168a265bd823a37c85ee3728a1e36c80fa14ba07e19582fa72c8f9e3ca9d1604d833a273933a475922a8c7a29a57d813e52e433b37c823a03e8dd614b84ee36c85ee81f805a28996f63728d5a8e08d3e8f340fb016857e0168e7a3ad823a37c85ee36c955234c80fa0cf84de552833a14a44df34c85ee0a88a4223b9d5a0be901640a9c164839b463c590ce0b18dfa2f087e634088d2550433b2808dca28996f64ce8dd6891833a8fa433f17b8a423d98f6e75a90ce37e82fa2f0920e76d8d0233c953e23188d230d95467c295410cec39e273918a2858a660cca29a) (ReplayFast.packedGroup 6 0x2018ffa3c5a0fe07f94fa037a28e9309c7278782963848e361af899a31f93ce51da54e87b80414f3c46e44ba3b14f0c8a21d38bce04b8a3e32a87be2018fe63fe9d6a3c59e7e83f813607f8e56236950e273960207353bb28d88ee53882a25428a56541888e04b8bce1ef88063f9903a36f93a71af8c7e547539f33e8cf2235a2c54c8c6be31f465f19786624c850f71af939e43d9cfa8e9a1294e7d4e2184939e651925251d539f4cc951d43dc6be43d539b0a8929d4d2c3fe8e192db04382e143dd18245e90f54a7cdbe0f786627549f6d43dc2520b9829a28182ee78c933253885c64a790f6547951651d94d281e816a9419c0a482950e43990ea0478a363c190460b181fe16180d64eb9f0653e529f09494e24cc90ba184846e0ff83de1b1857e66da03e4a794d94a6c52e4a6865a19c92d94a6d29a50e53032929d8a98c93954b8ca4a24f43bb01883ba0d352bf5d4842a6164783639999210697b1107c9ba10784361e0441f5d7841e5de52bb4a79472196946d4a7c66219b94cd49cd272633529b4b89426135a13549cda02107997d49ac00e84b51175669115496ca7a29f9e2610252530f7866265f524f2b68edd44bdb9210083fe80a810e44b52431999a0d48dc0620d3518f13b84ea2a6802e102518727d8a0e390512f23e8a29445dda628a50db3a3a5d68124df32b68b71344e3ae12d82ed105c082064818e0ab9e221054bf72918a6a0ab87ce37c8a2a3068bf634450cb2939e353bfcefe4b34f4f0a890d919dc6768734f473d1939a4e7865a4e94f473d1866219493c13d1d3ba19b93cd3bfc2fa47e4b972e592ba4e64ee33068a4e9084e8b04e9e5939ccdfa094868e0bb96f60aa829a28193be4f293ee4eb914e4528a420948d323b9975a4f986527c6816a4e84dfb4b38de20b28df74fb93ae4ef93f28d492cd37cca467cb4ddb2f1a63535bc0d261d4d5705881d5342c7c67714b5f4579e212bdc3362aed8b2631975e10a89ba38d98e282d850e08b982926ed8da662841a5e944ff2af84fe3bf8be1248c5f217494e51c0da524eb46ff6c8a39518cc6322ae86fe194866a4d246ff549932917dc30a4aa45ab8e8a475167de8a0bc453f292a42513fcabe01586d10e8c106063423b29da20d04fc3aa11e813d083c0f60e8841a3d141ef293882504fc04a3b840fb293881d022cae61148edd016ca2608e8df2016813e08385f60228d6e14f80fa0bd912e13f40fb08e8df203e813e08385f60228a2635b853e323805a17b8cce15e81ee646859d14fc20e0228a2635b80fa48e408b17d80fa37c823a1bf808a333923a13fca4227182f67b39335022c6fe17d805a04f80fa37c823a3758dca2898db2280857a02284fe16aa25634c8e7214f45ab2808dca37580fa016857a02286fe17d813e37c823a2899be2272a256167cd3239c92824a98b3e760453f3f18b5d13fc9ae6f883033429ffa26e92a907bd2864a995ea495408b03e822e3759bc207f81ee36380a617d853e016820e1a2813e08e8a260228982272892224985762de83867208af60cc918e17d823a37c85ee290852a3db90ce7e7408b03e822e3759bc236380a614f805a083868a3768dca2808a6613f87028bc823a37c805a03e813e083868a1bf8dd66f08a0208b8dca376853e0298d8e13fa26229987022ba8a7607b85f628583023d3a5e202289a903ad37e0bd92a5022ca023728dda37580fa083805a1a2853e0298d8e6f084fe299822e1c08aea29d9f5a07b8a1e20a85aa6c6808a03a859e12681d516aca1e28081ee3728dda37580fa083805a1a2853e0298d8e6f084fe299822e1c08aea20aa26204f9ef6167849a072459f3759bc2016820e1a2813e08e8df2372845e188859e05085275148bc651643033a380a615d90ca017a0b22878a0220a88da077830113fc22e2ab8d560e1a0b6079857507bcd8e02985f614f805a083868a03e8dd63768dca280a0be07b85262ab9c56624838615d84c215e86c6260826286184fe82d822d149c20e07b9f5a3728dd682f8bc236386fe17d805a1a2813e03e823a37c85ee2908a2636c8a6615e8df607f822e1c08982272857662fa2560c08d3207781ca37e88da12690ce3058f6e18885266a685aa66a4df7016857a2f08a0237d41ef2f086fe029853e083805a3758a026f0857a07b9c5637de35a17d80fa08e8df217b8a422898db28958d3237e90d64098e8907bc05a0839b3207c857a3759bc2372a0be2f08d8e1bf80a614f813e03e823a37c85ee2908dda36c8a162808a6637d90d64098e8a07ba35a24f897a2ab9f728bd4e8b17d805a04f80fa37c823a289a25634c9d5a2d78e730bd8e891bfca261bf905a3728dd682f805a083868a03e9bf669646ff4458a26083805a1a2918660b8a26083805a029853e1a280fa28082e678c82ea260816a1bf86c6696a0de11a46ff0838a26016868a0ba80a614f9e3205a8e72375982e13b9116820813e03e823a37c85ee3728a1e280862280e84c21678592)) (q (ReplayFast.packedGroup 6 0xeb942e19d83365df97f90ebceba1b28186132942e19d8336637848e5fe414b3ae86ca3858e3600e861215e8c5e0eb814a0ee969e7d781520518157029819a4589095052c14a059815613080a60c983861399db90eeceba1b2861215ea1063178c020eb818638d8e3e1719d021208ce6077808203ca1920ee879e0cd93964519e327d7814602980420cb8ab9120ceba1b281860eb861215ea1063858e3e00e8c5e7408cfe23181c602983ba5c38326154808e3e0819a00b9b7e2bd43af3ae86ca184857a841803a3178c662a883862c48cfe0718f9e4e494025d1972e12083ae68d448364984826304f9f1b2861215ea106740818685883b92a8cc660048eba1b2861215e8e3638f803a31785c613090f6260826a82d8aa25a7923a06183362664c6700680162fe8eba1b28e1638d803a15e9dba3618d221548c6607180d22dd8cfd319c03a3ae86ca184857a31784c28418aa231994025cb8edb3b698e5319e1620614aa31b2861215e9d024e481860eed3a24e48fe64f2403b3ae86ca0ee803a31d8c6a05281560298c6638d8e163358aa295a9dba077805e1394aa33e78eba1b2857a2a8803a31a83ba0528c760298c66300a1fa3358bfa3858e3638f815606185c642b91460cda1be45984e676e912a0bd9111139caaa36184e60105167005801276e82b224094fd451c99a48e50af71c92e207789ca87f4c673e78eba1b28aa2061861215e8c5e171841e0cc9d8a41ca55248e92e2266cf761d9d37a15bc2f64a5414f142850e60f403b3e78aa20ee8eba15e86ca1849d0226688c6053803a15b8352340403b3198a6238f8e363858c022fe9f6600e82b27a2898a5668766263a54500ec03a42b8d86139c4e6348499b7408eba15e8aa23e791460ee84b61b286123298a762c18ed67c3856e38f8e1626690f6008802e066499b263899a09b9e8a0408199451ceba1b2861229e8bea3b5856d3e7caa23ae857a0ee84b61b286123179d0229a9e327109c3e09aa3a67d78a1a43d8ca66d79ca280a857625f8f9d2a8ceba15e83ba12d86ca1849d024e4969e78c9c4270f826a8e99f5e4598a268af8aa27288ca643dca8e364959d2a8e3a609a9c3e78c9ae615d897e3648ca629e8aa280a8f8235b9b1a2dd970d0eeceba1b2861215e9d0286983ba40890f644bd69e15bceba1b2861215b818543dccd6075456f317856d408c34e01881c915bd27285886750eeceba1b2861215e8c5e12f8c7631a8326154856e02987663ae86ca184a1a65a78eba1b2861215e8c5e12f841e0ee81c91d9ce363858765317cffa3fb81d602188d600389d61028c5e6274ffb04196ce275939e10240873fb81d607288d603c801e021840a31784cd3fbc3fe8e181d6072801e00388d603c4fe70f7997e198a3224ac93f64e282060cd9e324d58d466104f9f29286124c0a0b638d841d3e6c8c621d4e6f89c935127ac2f64e249b30869d5a6d491451d9cd2276e41871b185c653893a636f818626c89ea199951635c876651da14e65b8f9a7368f564398e6e4b18c3654288c633e8bc2300950604b843d1d9d3a627a818626c86c643d951635c94e21998e560a88dbe18485c60b786be15f94d209187663f9835249c83da16f8f963e79cda7238f2a439854a7458e6e0d881368d0476727a818626c90f6395857e53482461af93a61b1951635c94e21998a5a38d8e1630087665419d7204b94fa3bd950e1c597d51d9d50639588d623194fa3bd950a26f87665434fe77c395069248d0233c94fa2318c36542a65239b49eb43d931526cd0f6851418754494e24e98612061846e1af89b1061c18651d49bb0c192310a9c21a28d82a675649b31989252311a14a681465f05aa0a90fec9ce4c041871b194e243d93168b9951e1998e5685186120618a4e292950e4ee880a197418743da1460618e560fe8807037a51d200c29607f82c50fed32253e94e243d9316547a3ca545418743d94e2184880639595060fe950e06194768b9951e2029316199865f541950e2f394fa228812e4088d262008fe63e386e65478dbe05982a217185be0f6865e26c86be6ae49b376289b9202c8c275c480322886e6200465f5478a5a54388ee5418a3e40e87ba7a194fa1c588a21b988023fb9c167f581fe65041872f3812e28f94e20a890f618485c611b83de10f8f523d68f8e3c48ff6409a0fe06189b2390a34a19785be27a880a243998d197c62631f865d26ccdb2372865e65b418728f90f639594e21848d2638d89b253e857e37f81860ff86be66c43fb43d95062f3812e3958a6253882a218485c627383fa51d83de10f8f5a3c4a0fe07f9c723848e3644b97850fec9ce2f3812e28f94e20a890f617181660fe9c724e581fe1b8a0fe3c38ff220288021ee88a27a194f90fec16618489ce4c088fa2988e1238d9f663fe821e26e81ca0ca86fe0fe9ced3fec9ce3fe80de5804ffb05981c9201d50643d93ba395950e273950a0298caa53882a218485c628f812e2f3888e1ef93c2) (ReplayFast.packedGroup 6 0x881915673b83ad011c01616186123ae83c233c8cfa011918e8529ace8b9953212980862a19415021c6122ec9ede6b3918e06180860cda202631814e6388e1238e96721bf40871c099d9011ceba005861202183c233c8cfa1af8c7e23185863788fe607286ee2bf81861079d8a41c834e30c83ba011846e055977a663a2ca65d998a61087f61bd4aff4e49a0e5c38c320ee95322bf4fe70a180ca0a481c60d382ee10794162a1a59613b8d163468a8e4619c4d33ec57e00543c3005857e3ae801618485860218cde09c8cfa1afa2c63fea30a0f081c933eceba0058612161835209c841e2ffc61216183521af8c7e13794162a184ee29fa1e52a1c92692044df54c994614d84de4fe4087005858618482723ae8d0233e8b563f983522dda2c629f8a822a18ad21af857e31f84ee0219a0e2af8aff24994152afd31a54c8ca5249d29a508431b2938b764cf8ad2821427376d8015021c18684c814e8b44017005861202181133018461005c0163ae811209c8f9a0c6969e676887358c84e90c6d432135942109cc11209c80861078c022fa9bea06180163ae831a718831f0c78872249841a6394927639850a5eb4873639850a663431f84499750c6c11209c80861078c022fa9bea0c68bd626588fa1af9e723858e3e2fe81860058eba71c92e242b89762609f522318cd60049d4613a82b281e8872844831d21cc8726918bfe5234873142879f143982912dc0a62ae8a620589f650ebc1de5c38cd61308f450c7d8b6667851e611431b005859109cc11202180163ae9d8a30c827241c83520d3a106408a5520188cf212d86be31f83ba11b83ae061815666399761439841055d2be0c7879e5bf976e5e697a205583191e7d7ea14397b90c7c42a673850e68f42730448bd63ae83ca7c388720f181ca1af82de0058c32762808632a8272508969e057940241797b26649a160c79a4109cc1122f58eba0f29f0e21c83b60f1839e762808632a819e09c879d21cca4a2faa3466faa0e11e7d77a8b2805666299865c5992e2af875a02c427304486be2f583b60f2801630c9d8a0c88eba09c92e238d8aee3528cf219d879e5db978e51e97951e7c42a680994a51e99cd09cc1123ae808a5ec842a69040b301e8afe02c411304480860058eba21ca01a444912a2bd9aea44b82de1e78e8e6a28d4e24996e609c8e0e7ef914633c81e62c782d702e83d509cceba21c80868069112005811244a8af66ba912e0b796ca6a289265b98d4e3a3879e29288fa7c38e4e2fa848e76e87de4368a2a002801203383d62c982720b586c9451ce0e7ef8cf22c68b165a3512f0058872021a01a0eb5113021887280680163ae911244acbd60eb51132bd84ee377a12921cceba21ca00e67e82ba61848737628eba391a3b621c8c0f4b88bd52aec6de2ae48733aea109044c11221ca2120774873021801680688720eb44df11ba21e13748730448c0d137d992654847268344831b686de21c80a50ebc4de5a7411333988c60298086005842604483ca16441133ae9a5a7df8a4a39385921e783ad021c0166968a4a12080163ae80863178592444a22212981127cc81c9444ceba02186c93fbe3924cd935219693893e7c5de18094313e6c186505408717184820f680160219c5284a8f9a49b927a492a1024aa4f9b005a12a1af8c7e44540871af84826e48a4a3fb80163ae808638d8e123528d4e3f98f9e16488d633c8f9a0ef9769021c6be31f85c63ae8a4a1208fee0059ca26c88402102a082265808639082de36c9112445e3360bd93367e99389444d26e49e924a81f92a9021c00e04180853fbdb923f741131208c022fa840a041811207588d63fb8bd629289963838f99425c106075438b0e2970d3fbc40a007800e04180f20724fe733e9faa0754f9f0ca86768524f9b003810e3a3a13e956448300584821644c670bd9379120ceba18486ca3018e460ca8bd62928d4e8238a1e374848212884a62ae83ae33c448389393421204c5f8d2a5de3934b5733e8b063404af72928dce3528e492aec6da3e680a52a8d90667e49973a3802e0038a4a82d92e22729f511e7c32e454a56a377467731d80a688f448f2319b810ebcb5677241575bf976e0ea97a1052c1d25b38cf9005c0161af8156005814a3ae83ae3018e46120d02e072414b0528eba15e801619e84120eb84123fba019055c0160558412120a2221afa019120ceba0eb43bb84183523b58cf28398a7629e8ca5055c01619e867e3ae814a0558c061848e4615e899640ba32600296d6066415705580150ebc6be15ea109052c01619e814a055c67e5a7414b3ae8c0618492c250a8e46116a24e80aa39e374803b23ea251005ceba1b2861215e8c5e00e814a33c8cfa0d488d6231a2c602983ae107969e29a9c4270f826a8e981460548a22289815639080162b491166098b762c485750ebceba15e86ca184803a0528cf20d48c5e740a1a6132912d052c03a3ae86ca184857a3179d02841814a86984ca5a78186))))) (q (q (ReplayFast.packedGroup 5 0x27381de0e5c28a58040330c78eba00580460538bea00c8cd60e58c761b2857e2aa8aa62af86b10e5c6ca32996e2075431f0538e0e38c8c0600580461618eba8418bea2fe831a15f8cfe23180a60c7832a1029ed62ab801e04389020e5a21a28a431f00580460538c06161a1060c7857e16195320e3a01a4e4970e0a285110c7ceba33f8032005804615f814e301858684186ca1ac831e948839602d81c90c7c4c6071903d00cceba833814e2fa80160118eba5c993321b28a662fe8e320c682720c79ca625f89a6262899e77da10e00c87de0ac9b410c7c57e1b283ba0c7828a0a4838a580a0950c7ccd6077414f005804615f85863ae86ca391814e3408cf223184b2029831e0eb89f627e8a4a80a83ba0e281ca12e8ca64cc934288da5a6109a61a91d43bb3a58d0e36543af0058eba01186ca15f814e34088c6029831e33c8e4e8e38a162838dce3748ca636584ba072838b0a49c4d0c7ceba33c8e4629d8a8e2a58c6a3188d5e29289ce39386b20949145053ceba0118e46005857e16186ca09c9f7e70e8b768058b0e29289ce5018e4e345968e0a08286807814e37794150c6c01616182723ae88d27c38c022d58319011c2723ae801601188d27c38c022d58c023ae85860c6414f072a222107404701186123ae80161af858615f82820a28c7e9549c6205393920c7953213782ee05483890c7d41624998ed053ceba00580461848586954828a05381ca3fe841d053c04618482723ae80162fa9bea385a3b63bd926a102857e718814e0c78185053c01601186123ae828a0778ce6072857e71886be31f85868ed814e4e48afe5d1a20654c8925053c6123e64047005857e011408714799d5011c0462fa8c021849bea0058eba161a106021818605386be31f83ae0cd983e64a98f10ebc5860eb95321c099c24f2a1d24fd43af1008f4650b4157595967a143967d053c0160118e1618485863aea10638f8bea3009bea021818646384ea00884ee2a383961af8d1a81484b60cb82722fe8b7650b83ae0a480123e081f6093802e96596ba63989aa71394fe0cda0ae8ad8b95021c04638f8e1618480161618eba8418c0209c93922ff814e02186be96584ee34684ea21c8c7e2a3802200b824e07d83965c39a0e88082923ef89aa71394fe500a0ae8ad414f1848c022fa9bea3ae8e163bd87165039412502a2ba50640873ae801609c8bfe184804638f8e1612d85868418bea1af8c7e9208a8654c825278c85363ff8402) (ReplayFast.packedGroup 3 0x77800a005804616182720538bfa2dd8b0e2a39c3a0c68eba032828a0a18292511968e95683f5002ceba0029a4e0538c060e594163ae801609c8046161857e0538c06841800a0e5945e4e49a8a34e9c6213b98362bd8b4a51043970538c0600580461618eba8418aa100cd46a67d400b0538c0600580461618eba8418bea2fe831a15f86ca09c8e3200c8a8e2a48a96357848e0c7800a58da215002de1e27388fa2a58a9207781ca335800a0888f8a100a01a16a400b273a55a75b9f120a5800a0038b2a09484ad0c7c9ce0e540330538e320058bfa0c682720c78cd600c8d5e)) (ReplayFast.packedGroup 0 0x4705888c621e9052288a5c5002c14e0028ce6)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,141381939357200680925007990306),(1,276136600307031751799606276),(2,34020360849),(5,17418424758417),(9,14179608895631),(12,16792828307501),(14,8918855859934362),(17,16593392058001),(19,3699591022661129),(22,130811),(29,13838564274833),(33,8597225983199765),(34,31859231381),(37,1163753641890060562943638),(38,15832234676391),(41,105667),(42,3027142627265470812689),(44,529875304121149771747844),(46,3500750621911618697),(47,13837222617735),(48,984109663875323186975876),(53,13833189533829),(58,32253751408),(62,17413998744772),(63,2002345645007969798),(68,17418423458474),(69,8390129939455115),(70,13449173781487163),(73,11689812091492881),(74,17552106155673),(79,1025688344169342310921),(80,16243074091053),(82,4620181697859494536),(85,4402949392941738532),(90,3500961729889246852),(91,27827715723),(92,16386294111883),(95,3735959045364322439),(97,17411981207597),(100,14179607584911),(101,16524007542981),(105,35660303),(107,8390129542029886),(112,54534665),(120,14675322630318099),(122,21247109770),(123,17417757629130),(126,12252775786643),(128,17557481424577),(131,3908425483557385),(138,3027304756852862243336),(139,55652501),(141,32409246288),(142,16524544678060),(151,41756302),(169,4263158245241868),(179,25807876639),(180,10066995192540174),(181,1097381408486153161089674),(183,50680372),(184,21381065870),(185,25543128214),(186,25543128206),(187,25543126158),(188,13078081645710),(192,55652441),(197,17626462240398),(198,17418427925137),(199,7755226541011593),(206,8494579929420973),(207,13284105546782),(208,17555867407561),(210,9020142422616626),(211,23129574020),(212,31317905573),(213,15691170269828),(214,30645766788),(215,30646815364),(220,10351220965264902),(223,13837221043335),(226,2273100658112838574729),(227,15829952975015),(228,1126334332071501910554),(230,15829952974470),(232,7259960828305030),(233,8177090298945577),(243,61164169),(249,10492233332577802),(250,1173570162493812407343),(254,17414661163673),(255,23399061130),(257,16103756617354),(258,31452124810),(259,31452649098),(261,3717663103425519241),(263,31720032301),(265,31724753965),(268,31724750893),(288,62496963),(293,13483181986302990),(310,14539545719369269),(313,2310247085608601717892),(314,47802002),(315,63532211),(316,32528492178),(317,61695643),(319,1145665436783329171469),(326,25275942933),(329,8458291192846892),(334,21311373730854),(335,17416820206228),(336,16524276779208),(346,2051487104196694068889),(347,28494047263),(359,605593606955883048860464278),(360,17345812687424),(361,14251959336593),(364,11052161512006698),(365,32935873173),(371,591339711614090814191130),(373,2183407864999603737),(374,2181821884297139231),(378,5660923447027194394),(381,39907393),(396,13218612853823),(399,8986886527348377),(400,13215379258935),(401,25854793257527),(403,13218600484383),(407,3501490389229839492),(413,8531211577286306),(424,4620498492505021598),(435,13449173369913903),(436,11406618723912196),(442,17346355103384),(444,2092913248070298162),(447,4511848055746156715),(448,24471692840),(452,27946949137),(454,14595962014357),(455,15695473642116),(456,8495405637407428),(457,15696548432516),(466,15833181032070),(473,28495654996),(474,17555867409097),(475,4330504083888738345),(477,4439755275991616150),(479,2291988142534986814),(480,34404386861),(483,16524806543015),(487,5780423222519332),(490,15970888681608),(493,3500504126356786308),(496,2180901767656221788296),(503,16108059989642),(505,31993716387),(510,1948551218563944980),(512,1343147090984925848941580),(513,27567403665),(514,27835839121),(515,49371811),(520,16588959996561),(523,8986473002528409),(525,32253730841),(527,11759150581194310),(528,11757088458443790),(529,17006110003857),(530,11759150178274318),(531,1029557300732077436670850062),(541,14321487285390),(542,16383207117966),(543,16383207115918),(544,16383071587470),(550,11759150042456590),(567,4406377166698025),(572,917894696594267584400516),(573,25854790888985),(575,14786179920862793),(580,11970670340647492),(581,23376992438297),(582,11970670340647444),(584,31490621),(587,1197068967148828546660524),(588,15147331848340),(589,17418832654996),(590,16796599290004),(591,16797136160916),(599,39919647),(603,8949360849090094),(612,28506927751),(613,4566244124846534795),(614,3824622076416780836),(620,4263160526952986),(622,34129116185),(629,31854777994),(631,2365785760026263641762),(632,2365785831290912209058),(634,34132786201),(636,25811284511),(642,5444222899332078094),(651,5985183859571448332),(654,25412063397),(660,14867881603720),(668,1135576492943257451977882),(680,34409105453),(686,32397664910),(688,3501596492101915268),(690,16313948932745),(701,17626206939836),(702,1145755686969908156450),(712,33887742697),(713,8142874722520726),(717,17345813475957),(723,16797136160921),(725,17624594501328),(726,2337357418841753601169),(727,13284240077358),(729,4367733621030212258),(734,32273436840),(735,217929),(736,31853726340),(737,39922311),(740,591367652369285510092314),(743,8354875116201114),(744,32130567823),(757,55673513),(758,7336230560174479404),(765,1201744657267633807507083),(771,8918440048153236),(778,17349582624940),(780,24474638501),(782,17557486951614),(783,17551295594137),(790,1145039672863351646028962),(791,4620602808129378475),(793,28495620121),(799,34291942078),(800,4602202692574348450),(805,8953355324185768),(807,17487022103726),(808,32123737738),(815,6633563740605292617),(819,3284190121668930072),(833,50405428),(834,8318657934755985),(836,4600369248871464598),(837,64318643),(840,17212950832818),(842,2256065243976598075),(845,28491950145),(849,22185847442),(853,27971632785),(854,66185940),(856,17350255041236),(857,6020790444393520654),(859,32399237765),(861,41496720),(871,50497644648),(872,1155105406568379756604),(875,1990149329748907025011270),(886,591413968056357267732533),(890,24465401360),(891,26130208839740),(892,16524007526565),(893,17341779885096),(894,12529534827048),(895,27835835019),(913,17626207213756),(917,41496628),(919,26267917806702),(920,26267917806654),(921,26267917802558),(922,26267916753982),(923,41496634),(924,4600474733264566824),(926,4406376749885993),(930,1173568825486730616337),(931,39922315),(934,17626477227246),(935,17626477227198),(936,17626477223102),(937,17626476174526),(938,17557085609150),(948,28642218644),(949,30646816933),(950,17614509199881),(951,30646815381),(952,4566101186588007056),(953,8326480686645),(955,50412688),(956,1783539954434531475089),(958,219929),(959,22590070824),(961,213789),(964,219933),(965,221981),(966,211743),(967,50161298),(968,6132946891992606),(969,1043666891110413513750),(970,219935),(971,16796194523781),(972,13975596903566),(973,620167088555655035264271522),(974,41480257),(975,217897),(976,199467),(978,2273100658525699920039),(979,2255887531376670258),(981,217901),(983,211759),(984,10915271640109599),(986,213813),(987,215861),(989,8326480947748),(990,211767),(991,10946470014896148),(992,6838846670840452),(993,620176561048315331697783951),(994,3500961728144154244),(995,211771),(996,2292234774044760602),(998,17411981269044),(999,45120053),(1000,195387),(1001,188199),(1006,58133347388),(1008,17557486923423),(1009,8606332267061),(1010,47788097),(1011,50409616),(1012,17556538482335),(1013,491976252709082385125956),(1014,189257),(1015,17418427929745),(1016,32677941928),(1018,213837),(1019,34139094079),(1020,217933),(1021,219981),(1023,21380014731),(1026,217935),(1027,9024618898758332),(1030,1876493624525753364),(1031,617602501568634256439709316),(1032,11842341905038),(1033,219989),(1035,64309897),(1036,7588219999861902358),(1037,7516303143849202714),(1038,7444245549811274778),(1040,2236333553466789681826),(1041,215929),(1042,12530343563431),(1043,8670227179323015),(1044,8495816743920270),(1045,17349582608037),(1046,34273574554),(1047,4618383289124416047),(1048,25685224600),(1049,10915890115400217),(1052,32928518309),(1053,193335),(1054,2254473452774064205974),(1058,217969),(1059,1792762621681473227908),(1060,2039504470084979726),(1061,27962188427),(1062,32936921749),(1063,8460567284127789),(1066,8989433311101073),(1070,25543126155),(1071,456370537719474817843784097350),(1073,195449),(1074,8918858810620077),(1079,4476815299096638),(1080,8599858836490885),(1085,8140671258537106),(1086,50412696),(1093,17479216163353),(1110,17694120313015),(1111,25954172462),(1114,13288269170700),(1123,24474638507),(1129,8386960789421713),(1131,50690708),(1151,23123220505),(1165,23129574025),(1166,41496696),(1167,8916791991044269),(1168,17617720735263),(1169,4406369501080095),(1171,31317904021),(1174,30782871723),(1178,55650955),(1181,23932512403),(1191,2291984497710488090),(1192,16309508973199),(1198,12530331975220),(1200,9024617687382189),(1204,4406376754604585),(1205,14114511200901),(1206,11772410535051),(1208,17418832677012),(1209,7508385767961233),(1210,1154581824209887717914),(1211,577246830782345415255066),(1212,16793897839116),(1214,66164829),(1215,29980974143),(1216,17415074568357),(1217,1792258112626897789572),(1219,66123837),(1220,8878435210124319),(1222,4348766559171064465),(1223,64061),(1224,34291942077),(1225,2256061597810978357),(1227,577218151754020396217366),(1228,34291942047),(1230,33874078878),(1232,31452649103),(1233,17479216169535),(1234,11980319309462),(1238,11759356201950734),(1242,4582423495455047223),(1251,25814923835),(1253,17418833472196),(1254,4476532222090797),(1258,8458015777018420),(1260,4620602260527876796),(1265,4330504077833441338),(1279,620167033233612859359996578),(1287,17478134039103),(1290,17626205091995),(1293,27567399557),(1298,15968194580525),(1299,4619860076718742057),(1310,6415521378227751),(1311,19094577678),(1314,2039291714448416273),(1317,15346766516265),(1319,2328006850205146471982),(1323,15691170269833),(1329,1206512725327685582138511),(1333,4476744293709359),(1340,21381067406),(1341,25549422234),(1356,13286388871825),(1368,8494304110138001),(1370,11757019469455886),(1382,108211),(1388,2292093699009584657),(1389,14045646463567),(1402,2256064898359388713),(1421,15972892217385),(1425,29979920429),(1432,9024618890623149),(1434,3825854014374829081),(1437,16247776430125),(1442,12530342776463),(1451,50409503),(1452,4476744286105113),(1459,62740111),(1460,8599511862618637),(1462,47788073),(1463,17623356334633),(1465,17415074580120),(1469,17549412349081),(1475,15965241806889),(1476,17416687291012),(1481,34288797329),(1490,2143575159334322085929),(1494,1155014416064719907354),(1547,34291412639),(1557,6697079466695815),(1562,17061146165),(1570,2198916836179791387780),(1571,16267651637),(1579,3753831811286377098),(1583,7048439730082438),(1594,34426678943),(1595,50690622),(1606,31998188233),(1607,4620285322802012213),(1608,14872049166469),(1612,9024618093459611),(1613,26130208037435),(1616,17624986626133),(1617,13080099640991),(1622,1755653094604706176553),(1623,34008302238),(1624,8318657665536657),(1626,25549422222),(1627,11056284949044781),(1637,8457460246682176),(1638,11689678545656332),(1641,2183901755377496144),(1686,55667864),(1691,8882986311588008),(1692,21594709194290),(1700,4620181838129901781),(1713,4620072972759627311),(1715,23130362021),(1717,1071571583011992658964),(1718,6795514099936291348),(1719,32530589343),(1720,6633563740597686801),(1721,64317074),(1722,32528492181),(1723,16524545215656),(1724,4439367835577029255),(1725,3897878005008640145),(1726,25854794034713),(1727,5552520602782034452),(1728,5588725115503012374),(1729,5588619768545176086),(1730,4566173758381447842),(1731,45122109),(1732,4566173758384342178),(1733,16868545252552),(1735,25543124622),(1737,11056284949047858),(1738,8811239547181722),(1739,4472546357176858),(1741,17418428455620),(1742,16589229743775),(1743,27836912270),(1746,5984022775561750540),(1747,17618139438751),(1749,13449173906783279),(1750,213845),(1751,8425243860378803),(1752,17694120313023),(1753,8670639898856598),(1754,25546276491),(1755,8460704180427947),(1756,16383071298190),(1757,50617154620),(1762,4511425704489727115),(1763,1922197203003926977668),(1764,53303467),(1765,26486067365),(1766,203589),(1767,8460566472513707),(1768,28506688165),(1769,17693180526783),(1770,27432946341),(1771,16524813650088),(1772,51728549),(1773,26267915415087),(1775,63530642),(1776,63530645),(1777,7085755747341444),(1778,11978433962127),(1779,8178677569393288),(1780,8460567143602344),(1781,47796289),(1782,31320526470),(1783,26130210415149),(1785,4511425704497862283),(1786,8636489138272940),(1787,49633345),(1788,16868545252520),(1790,17626477194911),(1791,13378805574973500),(1792,196417),(1793,4620675245452675272),(1794,51304494647),(1795,8636485107800235),(1796,2292234641046010940),(1797,215893),(1798,5552520259184650772),(1799,8670227180917398),(1800,213885),(1801,13272830728491551),(1802,4439682704594263702),(1803,17557486934716),(1804,211839),(1805,16309915047562),(1807,29712019103),(1808,25952075418),(1810,8330921683509),(1813,4602202692570930850),(1814,14252498297486),(1816,47802005),(1817,16797136956100),(1818,15695473642133),(1819,32805067465),(1820,16797136956052),(1821,16796599294612),(1822,14252096437905),(1823,34289608370),(1824,8989294401258658),(1825,9024755789545110),(1826,2254617815286635663509),(1827,215863),(1828,4476738245257750),(1830,11759150178277958),(1831,4439684908055109270),(1833,17626478013678),(1834,9024618095294652),(1835,25854794588745),(1836,11056284949048885),(1838,6767914991249971),(1839,8495820645178057),(1840,1173497823424394329102),(1841,8989020060222626),(1842,7444104398663094806),(1843,196473),(1844,2365785724841891552930),(1845,2033040466503014632085),(1846,213819),(1847,2861375151289443052054),(1849,577218187818277337052182),(1850,2292234987865406524),(1852,13378666519098925),(1853,2338025114115746641038),(1854,39919668),(1855,23381431069204),(1856,34291942071),(1857,25855600683096),(1858,13378667592840757),(1859,4406026038945804),(1860,2256065243977381429),(1861,19661703626254),(1862,8989365795647151),(1863,1968078747563299769476),(1864,25854785908277),(1865,3027449752200130366472),(1866,4265433514420756),(1867,2051487103508289498246),(1868,51154025532),(1869,23125328428),(1870,34017225417),(1871,13237654829445161),(1872,9024618900871373),(1874,32252174448),(1875,4511953608862423211),(1877,11548799724179985),(1878,45665790517),(1879,21314999447078),(1880,26334755082320),(1881,17626478013630),(1882,211791),(1883,26749511816),(1885,7613041099483272),(1886,16588411839118),(1887,23395381294),(1888,8606205399099),(1889,33860679705),(1890,51730597),(1891,8989433310572204),(1892,25854790905911),(1893,591423245649162930270268),(1894,3753832705850946193),(1895,3500961729891085457),(1896,37810201),(1898,17557486919327),(1899,29975675436),(1900,13833995626641),(1901,32399241873),(1903,3843905729190507153),(1904,17418838702235),(1906,8918925657080994),(1907,25854794568233),(1908,51422460988),(1909,25814978604),(1910,8918235100058308),(1911,8744182526005),(1912,25854794051639),(1913,2264057218816747327624),(1914,17555863730335),(1915,4620675451611084968),(1917,4602590272175834274),(1918,2356526148985556403362),(1919,10915272581729305),(1920,8212348089477253),(1921,3983407167871502),(1922,4477021453331006),(1923,4329870072479774261),(1924,8177645567419016),(1925,4169151857939541654),(1926,12599194104974),(1927,28628559496),(1928,25543128217),(1930,51035564091),(1931,17626477198519),(1932,49888915),(1934,16863704746628),(1935,4582425151189888142),(1936,2356526006800659085474),(1937,26267918564407),(1938,26267918594622),(1939,6836922120737924),(1940,6021920192726864966),(1941,1044226431070402024518),(1943,4265430291343892),(1944,4313618889333612168),(1945,8988395661241998),(1946,28947171037257),(1947,55388804),(1949,8883330312688812),(1950,14937669579918),(1952,21380013195),(1953,14252096430734),(1954,2310156276534588028047),(1955,26267917517371),(1956,13218741518376),(1958,3811454284453059009050),(1959,26267918594670),(1960,8744182508057),(1962,27567411857),(1963,16245767606917),(1964,11842745355919),(1965,50497644567),(1966,26267915417135),(1968,27291900075),(1969,17557083483807),(1970,17280321821380),(1973,27702433451),(1974,16383207119502),(1976,17487010552974),(1977,16383072346766),(1978,160651715967745555081009472017540),(1979,8460705125734572),(1980,16588416033422),(1981,2217796243169519673480),(1982,14114508577928),(1983,8177644745035333),(1984,28507736741),(1985,25854782762537),(1986,22967089928777),(1988,33191962760),(1989,3811453721503374023194),(1990,15146913442949),(1991,16383207118025),(1992,17351061119181),(1993,1792258112076066132100),(1994,1792258112351080091780),(1997,66185959),(1998,1118157381129707490326),(1999,16588423123601),(2000,1173497823493786729486),(2001,1163827537165161588665478),(2002,27824827531),(2003,13237654558650423),(2004,16313948932740),(2005,8881609098217112),(2007,14250883759761),(2008,3500962348770598532),(2010,26198391418393),(2011,26267916727855),(2013,8744173873717),(2014,8388132652801695),(2015,17626204326588),(2016,3500820990655270020),(2017,13449173378825263),(2018,25855332248661),(2019,17557084275375),(2020,17551303466641),(2021,9024755802143919),(2022,8495405637407368),(2023,13378666921752635),(2024,1216004459163160929973386),(2025,8735306836505),(2026,32123213455),(2027,4403303646150344340),(2028,5552840766824147476),(2029,17556546639550),(2030,196407),(2032,16103756617349),(2034,34139075191),(2035,4477021453319221),(2036,12006615063509052),(2037,23376050819604),(2039,16262655541),(2040,4477021452532796),(2041,5588725115503012377),(2042,31322889383),(2043,32946890917),(2044,8213862748890262),(2045,4439755275993715350),(2047,26335830921304),(2048,17077414453),(2049,45664479769),(2050,32928516740),(2051,32928516757),(2052,16792829880365),(2054,25277581357),(2056,28486988405),(2057,1921854358909299223085),(2058,64345812),(2059,26130210396717),(2060,14321487258247),(2061,63536819),(2063,4618382739368599085),(2064,10915478337514015),(2065,6697629890983057),(2067,13378666515167291),(2069,2183901960995908116),(2070,9024755129766063),(2071,13286388871822),(2072,9024756340327071),(2073,17626469597855),(2074,8493823476189841),(2075,12942660946063),(2076,17626468549279),(2077,17555863723679),(2078,13286388870289),(2080,13286388872337),(2082,8988608013636778),(2083,8918858411901613),(2084,28491950105),(2086,24465402905),(2087,37775385),(2088,11759150178277902),(2089,8811378326978195),(2090,6838846670838916),(2091,8811239142405263),(2093,8600134121500818),(2094,17626461465779),(2095,33887216877),(2096,28947171041865),(2097,2292129434345443902),(2098,8494098489365137),(2100,4602480794114018959),(2101,8460704186473646),(2102,8606205913659),(2103,15147331832453),(2104,16797136145029),(2106,3735817413582200452),(2107,4600510672747176580),(2108,8494304916230809),(2109,41492538),(2110,9024618900081365),(2113,31854776485),(2117,8494098489643693),(2118,41445393),(2119,4403268667925931140),(2120,23393804334),(2121,8318177032639689),(2126,47771699),(2128,8174195730832937),(2129,41492532),(2130,32123738283),(2131,23367539243),(2132,8882986311865036),(2133,4185189390204296745),(2134,1755833379534121229869),(2135,24467546166),(2137,4602480794114019495),(2138,8460705126259886),(2139,32140284584),(2140,64342227),(2141,8316593789500461),(2142,17556679805063),(2143,32264783465),(2146,13766475702889),(2147,16524537583269),(2149,8319617449154212),(2150,26267917540414),(2151,14657823253125),(2153,25952075406),(2154,8495820645179025),(2155,3500503850672786564),(2156,31328406153),(2157,16315023723145),(2158,61164164),(2160,22588444703),(2161,8354387356111013),(2162,32927468181),(2165,34556985024),(2166,16448428265639),(2167,16447352950406),(2168,2217814469500096039574),(2170,33864364156),(2172,28491950111),(2173,29974626856),(2176,15972892756009),(2178,15828877659785),(2180,31317904009),(2181,7859057367009320),(2183,16036111405223),(2185,164667),(2186,34132786241),(2187,6063482661833860),(2188,29970737288),(2190,16314620021413),(2192,13219688693402),(2194,17552508808857),(2195,8319617449155236),(2199,33864349721),(2200,16042431721685),(2202,47736857),(2203,16588422853265),(2205,22825489696785),(2206,15833180768905),(2207,4602237942708659886),(2208,24607800974),(2209,34290362002),(2210,242912603879045441714371445683738),(2211,27017947271),(2212,1040916718497013514714769),(2213,3876132708717076),(2215,26267914632251),(2216,14175569224269),(2217,7085277397200020),(2218,17557488263855),(2219,7083486392946823),(2220,8598481078889020),(2223,4620604874008121509),(2224,6977933679333511),(2226,8317003665267213),(2227,25944159272),(2229,28360124552),(2230,12956179180855337),(2231,37778457),(2232,16934844335766),(2233,34291942063),(2234,22722978446),(2235,4331843775197945998),(2236,33887216805),(2238,2356526006798912675490),(2240,26267917514271),(2241,7515246648598497292),(2243,17555863731388),(2244,16933634019990),(2245,9024756740372668),(2246,16383072345223),(2249,32927468164),(2250,13378666917816877),(2251,13413225292122132),(2252,27971640977),(2254,14320667008135),(2255,8388202044153489),(2257,31854774916),(2258,31855302827),(2259,8177645701632135),(2261,17349986081484),(2263,6697629893874318),(2264,50412608),(2265,17626474052791),(2266,17626477200055),(2267,17350254516940),(2268,66185963),(2269,26267914632247),(2270,595841864647958121852769412),(2271,8882986310277291),(2274,26335830925897),(2275,8989432643420860),(2276,34139045407),(2278,8670639898832007),(2279,53304491),(2280,4006810749039628455),(2281,24607800977),(2282,4566349675407170210),(2283,34288004767),(2285,31854774933),(2286,25786612269),(2287,30645766805),(2288,4476744293709343),(2289,8329037639221),(2292,9059802587159204),(2293,4330823221704991375),(2294,2217814681019461767318),(2296,8952115276639382),(2297,66185923),(2301,6767365236487711),(2302,32132375176),(2303,16588957899428),(2304,66185891),(2306,11759150581194317),(2308,620166903853462719644654242),(2309,3898442266671648901),(2310,8989433314506925),(2311,12956179180853833),(2314,25952020504),(2315,6849877880154925628),(2316,16524545215688),(2317,17626477223095),(2318,17546996429457),(2319,16241060827781),(2320,17626474835631),(2321,17557083483823),(2323,4439367835580985011),(2324,13237654147853849),(2325,3887010409665836392521),(2326,4602130050979814546),(2327,6697958698415663),(2328,7587727005259697220),(2329,16593392080073),(2331,25854794064425),(2332,8175373521340552),(2334,4273677879862145104),(2335,33878504053),(2337,1155105335647731218487),(2338,34397032465),(2339,8670639898833543),(2340,9023792384938641),(2342,17557084270255),(2343,9024545067427900),(2345,22624979182153),(2346,4265294457764924),(2347,1118157697788652851734),(2348,617749200095169698253582998),(2349,12955629020814921),(2350,25854794043945),(2351,2356471999337510821538),(2352,15146926027397),(2353,13378666927257645),(2354,16247378778769),(2355,16593123117201),(2356,32400286344),(2359,16588411838991),(2360,7049397632553526),(2361,572496741619840273648708),(2362,17615019072013),(2363,13378666927254061),(2364,27961668241),(2365,14820951574237272),(2366,54600207),(2367,2365785726085150895262),(2369,615175205051901308508648082),(2370,3429151252303135903),(2371,13237930103434805),(2372,16317309628629),(2373,1968078747561822850180),(2374,4349224923859868845),(2375,27567399560),(2376,15829951401615),(2378,14110350187659),(2379,617749236988200448027352738),(2380,3700034214865168920),(2381,2183831380850931753),(2382,8989433310568081),(2383,17418436313277),(2385,16930540701334),(2386,4620675443810980007),(2388,23129574037),(2389,17413864512145),(2390,3970782161138690180),(2393,8600133716494996),(2394,42807445),(2395,8670639495393941),(2396,13237654151786025),(2398,2263913103353794081429),(2399,16314620021380),(2400,2356526008107134444706),(2401,17487962431158),(2402,8670293209736358),(2403,76837976435003962367519381523460),(2406,31733160643),(2407,4566454059484138133),(2408,13378666517260845),(2409,12942525943940),(2410,8178677569393348),(2411,8494579525980845),(2412,8812479994763946),(2413,9023792653376197),(2414,8458018987737105),(2415,31854512772),(2416,8989358008655519),(2418,17557083487415),(2420,13449173378826799),(2421,20843670148),(2422,9024756742478037),(2423,33734351019),(2426,2198916836731160961162),(2428,33733826186),(2429,17623379141231),(2431,11552267722279),(2432,4600473150700680756),(2437,28485923380),(2440,34290363571),(2441,7444102815021820438),(2443,8326480685618),(2444,8635318493599909),(2446,2256064556781828151),(2449,5119331438384654353),(2450,8318658068973723),(2451,8330916686361),(2452,26334344288841),(2453,7296999017226894),(2454,2291808919853495855),(2456,8918854247750298)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31968,get4 s31968 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31968 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6bf853a16c824209289da3708dc62b1836e0f882c601480051d9c6f634d876620286f6172825a4de94b255d85d218b884257585824f986ba2d08faa70c9eba585869a8eb82ee30d81360589e0657b484f1a682ed210d57618b825a00586ba3ea8f5e70c9eba58589f61a6a3ae1bb82ee30d945604d8a0920fc152027480b1bd85ca1d98d36202954a4dea43a5858b7655d480b8e993791d9c2fe1bd47173728ecd173c88e64d8c4a17346f7005959502fc26a811815e02f92d6423439736f8a5a0e545d72958d7a2cf889672b872e42885d675a883d173de9a43045cb00595960c29295137c72e52244cb41d9f050c6cbce518401755d80160c684ca1378b9658544df09496f63ad857e0aa9c8636084f23ada07615f868e55294b2417950d132c31a132800a2c344cb55d801615f937a584954a317960d0c6d60a55d80162e584ca0c6933258544cb005857e31980150c6d5760058b960c6443f2cf89be437431b55d8b0e582937a58585ce13285ca0c695d600594b231f86263ac9d02583954a0918f2657b86f610f94561848bd64f9a54a543836617780762dea18a659443f04b85e62f383de10f8f523d68f8e3fd999a13746f7005831a575880a1bd45cf55d960a005857e0c695d6584871655285ee36ea04e4308f8e72c950d132c4ca8b99615132cb0e58480160c685ce05985ca575957617b960a36e96161a28c8e13283da81390c23e385be15f87174de865655246f722895bd173d5ee58485ca575871603795761bd8a3e17b960a1efa04e17390c22559d6a794471717288da55d95d61bd8a3e17b960a1efa04e17390c22559d6a93e88411bdc88e58246b343990ee40d900a90245eb29687be3139b56439884e43b45cb0a782a24d3456f27f8a1e39244af016a369005c4ae55d961215b960a00585c915bc31a575960e4a5822e54385de081856e5858abe1d9a0927d785ea57b900a43b811915bceb231f86be62144af4a5957658384ae15b8eb62ff961515bc5ee58392960c695d60c0960a81390c24339d6a4118306488856e4de85ea552a50e95c82de4f944af378960e12b929517ae3a67d7a1a652c95ee04d935914dca421828d32765431b0c6957512bc22e5438d5a91f820662a431b0c696162e586b24a582a20c6961612b960a583876635c85363ae961282488d217a8f925158c0a2088716118453736f9b4e52c9f6e19890e6736996e14d46b34a5831a58584ae58286b23ae86f52ffdea254346b317192960a8831a58584ae582960e1d98d7282486b2515929e17ac5ea52c431b12b960a0c68eb65838d5a91f9a4d0c6c31a4cc8b0d2bfc412188453751586b282444af14d84ae2bf8bfe5158612319d60e552950e61a9616584a47e7608b422f58e712ffcafe55285362ff8c665854bff1048dbe61a8bfd319c5364c8841218885352bfc57e12b499b06082ed12bc5362668afe12b4bff7028f9a43996127089bdd12bd54a515929612b961619698ed12bd60e35e91be46d82f64de93325848dba6f790c24338f8e41184de0c19cae52c922212b95bd2bfc53626694564a582a2171960e2bf96161d98d7209a929e59a4aff14d899a7408621266d29608b950e081899a5528abe13582f64de868e78c84ea1b19871266c99a5858d8e1a0805a1b18e9d266c6121bdd50e5849ea2583453726694561798afe583857e5528b965858bfe4de865631994b20f785365848a4e3ac86f514dc2a22908535319e2e65848c5f491950d2ffd60e15f954a179868e4cc9e325438d5a91f84ea1359a612e5c57e5528b7761a950d2c3e1f24de4aff51592962dd954a3198afe58585e64cc8b0d2bfd2962bf960d2ddd4561798b765859d022c34b7758392960a89456179876635c929e52ca3a6824499b2668bd615f93e6552950e5838b4261a9616144961291f9d81266c99a144961217b8b0f583929608b8d5a91f950e08198812bfd6b22d08bd64f9499b2669a592afd2965859fa6552499b2668bd61b293e619f960e58583022d0a3c24de499b08b85ca5438caa2af8c1a955846a57b929658396160cc8c4208185de61f899a8e98c9d2afccaa3af45cb48883064a545bb18a85ca13585ba1ae4a873ab86b276345bb88985b91bbcc1a3729ec61a68252363a5462938ffe90ea59a1bb905927dd05a2898ece6fe46ef2888ca23e0882a4b586ed21cc8d2077828a21c49c378c816a0bb498b0f7861665e487330288d22089db221c492735f929d21cc6ee1c5c1de075a1b25b38cf51bdcc5e66b46b31aca4d11bbdba211746b32348c0a208a1b234044af1a184ad17ac8d205781d516acd8e1a08eb60168e9d14ddcf23e885e9144ca4e1848c1a8e344df194996d12dc6121b244b32089bb28ff44af50d8f81123d56a7bf9b4908ac8969298229100c46a115a5128df43f719f8f810f0e4f623f422b27080ae08a43bb0ee960631294c90eecc4652743af8379cd68c9a5650e5c11a1efa2890a1e01a115939109cc0ba076414f018845d) (ReplayFast.packedGroup 6 0x17486ef18d83037749e8d053c0061ad814e4ac8fce43e911e449927a17486ee1a7a3a60578ef649b82ee0ba862a2608a060728f3a03383024ee92551bbd27a498862e05385d24469126448911e1ad90fa3f392b232a805a49986ba3ea8fae3ec8f7a3e38f063da9046084926e8eb9bfa09a869a33e859a3b38f820d186ee6774213001862e1748d7a1359b020849cb14f3dff62db46ef38a845d053c6b65ab814e4ac92a64928fc23f2414f1ad8fce43e86ee44791264ac93ce63aa3a61a6826a8eb8f8233e8ce2334814e07753cf00192ae49e926e4a792654f0ca3628f95d5014c9b634b80514eedb7695c44df2278b3e13753a728d821a797464b974864a7744d2b28c8d29120c482622467719d9d9912dceba12d4ef31a18ef14e7c9b678250ab00290a919dc6da19d53571a4a0454d3c44e703491728d8915410c9ce4104f872998f854cfca3298e53270a3a5793bce3a63bc52eb253941d4b6c32694252c70ca9f614afca6273d448b655980e1229a5d4a7c62a4c9529b6f187b14a5e0de1154c5b2678d86316520318a863a48052732568369459cd8293f51571a789dd124c1361244f3b0578f268a449e38988b6d248df1a27040070c3800517dc25a1a489c1092cc4e09245bb30088ca46da125001c5f62488006583957e48a85d245585ba2788f39371ceae45949e355f94ba18b91d64779dbe1a6962a36f86ba7008dc516ecf3a17d800658389ce47591de24886b60949dbe8678ffe1a985ba3ab89e244b8616718821e0a28c0696080427298cf2054899e7faa2c116ed55255f82a255f962636e85ba545515748a85f64558f39494cb1252551db2988d9272751d32ab8d4e1c28b4d46fe0de11751b71f38ed21be88ca08780c1461c70e20846772a08aa619d51673639ca63188c5637289e23cde53e3cd4b0f3ab89e1248d61a45994ba17d91d64778006090830e48a8f3a76f86262c3962a248957d2c3d16652e85f647591de00182420c3922a3ce82523ff9dbe189a19e27386b61a6957e17486ba3ea8f7a3e3918644ba13a2c35187554957e18989ce47591de6e9912e84e821e71885b214e804211e84760549811459c5f63ce830e48a91578e9a43a454d57e554962a61a9515451c8fa273863e8928d8e0968a6634d869a2c6a5460169bfa3b38a4a4519b5e326886e1d09b1e4239ae60889c71451c25a15ac56a15d512f0949af544acdca292853e94b9c71277c9de734511347a86a647b9dbd3fecffa8a050e361a93ad436c1626dc4f4f2908f4d42bd2a63f9962141dcbbe96c89fe7229c710cec8d20ce5043088992140fcc4a92d501361a92650f8c3e25604c5f71f8c5d3fec21e08881693f9d54e5449fa655e4fd3313a6526d54fbf01c87a93eed54e52d83664fa487721d80a53e8dd8a4384f5356194c20f794653c9c3260ca84bd399c0a63e2436b2959f15001cf3a0c3922a17d9516001957e18d836a5898dbe0a8821a2968a3623b986a554a3a652e8e665868dc64399b5a40d87ba3f78f525774e67001957e18d8923248a659371db5639995f630d8045001c00658a4dc3274a0f119dc6761b79f7a0294d4304b921934fca1a0bc496b55693f60d994c1253c64a18d948d242d20a483986a48448430c392051bbc30a4a945ff17485f2538409b26a8b2602643e361a95190dbc69253d436b17f8a3634f9c127dd40537f48919001cf3a0c3922a17da43a5458f2652e80525868fc200141e32daa491014c5f690e94ba55f862e54585f20948f26016890a1ad80061a69ec60bb8cfa04d816257d80521bb95de4d68fba404405355f8616856945d001d57e18b82a247491da17c821a28d955284e86ba16e894e3ea8fae3718dc23508f7a3e38f063da853a21085b20b185220db836a25a83e201481e20014f273c9830e48a4f273e88f263ce8d8e17d825a5c9805a1a68ffe6fe9ec678ca54633898ad3c9cf3a17da43a3c98a3655f955254596260a892e93e8c6b63b3890a35689221869ab63e6d51634f96253d6cc164104f537f59db65714f273c9952e18e94913d1cae21ea4f330588f3271e4f2718b862a5214ef71a78ea678c80a61974ea71a78fd20608e7326982ed384c44e8d24ddf38a8ecd34dcd8e1a687173a987163aa4d0f7298bf27314267099a2ad33ecca25b392d9093c0220939f4531dc69a43e4c6b54294fa8a59505319ca567c592852afca8e2af4c5f32380a67154bff28682e1253c4d66bf9ad63d98952253a6252e5e5fe5344b776188b0f71899d92b1c6b63f34abf2a68c99282cc1a75049f70589ee5276c162716480b05882ed1d9df4a05e8041090c24258246b31ef888e28f8c4629682a27ae8dbe1ac424b04e8899090d60e1bd876634d4213210853a16c8dc237182420929eb6084836e0f8a58d1d9c6f61d9880a52c85ca55282fe4de863a35e91ba46c957617486ba3ea8fae3ec8f7a3e38f063da904672b95be76c81fe210950d255c366757a571210c5d20a8863a1359b0672c8522)) (q (ReplayFast.packedGroup 6 0x25c07a025814d0a6c0a60588aba7b840970c3800635c825229a80960a6917245b947652392064e99e8e3ff94b243a88fa273a19e76f904616085664e889aa77384e2528429b253830e0a6800625385fe011cd721929dd235c9e8e86686ce55e8c3601195710a6c5fe0018302484409717f894e0c38e5a1ad86a62429e220a6809652094766cb948d025c5fe788829a02780966f5409f50894166cb9431025c5fe0018d7219282520bb81620298152788829a78c8ffe1ad8e5a02593ba36f9e8e4399cda16f83da027917a5448042301a43d027c2520bb8162029800635c986a4e9918a47240973b1861a6a7407b053807a025809e160a43a00186b60169d1a9268372090830e48291fa4898b4262343731a78252363a54630f80a63fe89ce44a409f027814d0c4de22099ca067c642133029cbd027cc3e029869e90e8252001830e4419212483920a0c48ee64888a4a2484097053807a47b91ea094830e767923101ec09e053871a21c84d201e8582104814e13480da094934a3ff85fa29a800631a969a65e8afa35e8d4267e86ba6778faa3eb8fb23a08f7a3e38f063da9b5a411a14e75683720909cae273a19e7878212294809666f84d646595660108152099437355e910a52d407b1c680da0e7887209484124d2830e17e80061ad8caa122861665e807a70b898a04b979101ecafa67e8d4235e825229a969a5c699de1ae8e863a08faa3ec99f23de904601e993a15280967ad89ce91f407b2e3807a2c0847a0dc8fa631444d305382521ad8ac66f5869a36391460bb8d1215d84d20904d4318a863a5234c6b1049bed2bed4820f795292b1c14e0c385fa1229bd5262d4a60f7956d21cc4123d492ea094934a1ad887216080064fd85fa10486b654786160cd8f7662e961641c834e2738fa121cc6a665f47fb867a5151c6c30e17e841209486b6481934a2629211122c58212246f30478d410c4d20a2b1920d027c14e02785820c444d31349e321ad85fe6ef86f289f81623414313027830e09486b60c4869a3638d120bb9e3215d85fe1349bbe122914689f824205886f2482448b1a69e320948d8e34485766ef8aa642ea54663aa3ae1ad8fc2338861a62b920691792110c4c09e0c3800651994c256192ea48c93f6174831258886ba2d0a5363ed908a5478d260948ffe47b91ea29a80066238d32585962e23e89ce8679dbe292856671c89aa08784e201095ce1d0903e57f431347a91ee0c392324c695fe56185d24fd92ea001848a585887228d95e60c49db6573448b54791ea47b931a57f82523ff93f629a88fa273a19e76f856626a872a13895ce2d286ba92a8fb234c848a292962d138ddb20879bc5122d0462738b4a36ba4ba2228d265799c720a2a4d1027c30e02791110c4c9b62d286e62228fd5078df5211a409f0948fca3ff8afa0019bd6036809e520917245b94763b9920252c409f3f282522be8ffe6f580da00185fe18b809e464918a53486ba3eb9b5a7569202552409f2be862e3f29bd6036800617f8d7a02781e254486ba3ea8fb275a904672b94fa7aa95060728136058935a54241e300185fe3b982420c48252273821203681e10c4c62e0c490fe0add4061ae421329a86da1b780a68b881622208e960bb41e378782528679f29027cafa3f29bd61228de203690aa3ab821245e94165428c0693481e254194fa28f87be222809e54386e6138897e7298c3631a9f0a0ada30640044e3543950a53e872e541888a1ef917645f800635e82a217f86b644b871a07f84e231a87fa406409f3ab972602742135c980061ad8ee608491621858b0e515421313580063b98eae42a8d7a03682a217f8c0693481e24fe95ee46e91b256f95d61c6897e7298c367c290024018f063da9cda4119c8e084471b4f080061ad912e29481fe1c6973669e9a861d687f679a8f0a0b154073ea8fae3ec8f7a3e38f063da904608453fb1358eae27393e729499d9122c62e00185fe12295565348a4274c9d09122c6b618685fe1228d2b3b399f9122c00635e80da0948ffe5c9848a45e951a34a950e480e19e7879f25122c6b618682523ff85fe29a80064a78ee613591e258488fa2739dbe8679e1e294804269981523a18e8202584893f2c5fe0c3920e482920648086ba3ea8fae3ec8f7a3e38f063da90463f24afb0c393ba48447fb2be87f94eec2523ff952a0018d7a538919646686b64e99576273a19e44b821e0a29f25444c0061ad955a561923244496163b9951d472ddbe55246f328d800626d86f1470dff28988b71027c2523ff9dbe867a5da787a4b277e80422678cf20549fea027510b47291c20849511440c36614e4fcb484910244282112b1d2124a7922d18dca42742414f1ad90fa49e93ba17e814e18d8302001461f498939a49e414f2b18fca8e993ba1878caa3f2814e1ad92b2498927a1a68d3618b83de852997d1bccd3a1bc461f05393ba17e8fca1ad92b24a9869a3f0a5c2187926291792794eedd36053c006053927a) (ReplayFast.packedGroup 6 0x45446ef290946658a923227186ee579871a57f95860a88dba18d9d1249c90c11c6df5e1ae46ef47b91ea9348c0a2349eae2b086bb7f29d1256146b735ca64d17fc9c674444b71ca872e276959111ec13617f41e7079a0b50cfc6623f44213030800656a94ee044d5ae7a895a5030c2121ae80c2044833d0adc2b64cd414f16192cd044c57e11e8016454809e18b9fca26d81121a19532817818212d890a16193a64eb950a1ad9511044c01626d93a651d94e24ae94d27db82a236f90e673685be0f68112544814e1bb4113184811111ec57e0948a4a7c689ce29a862a8f89152027847a16ec686270409f51994320a8809d11ec5ba11e9512547947653892ba5349eba43a904672389561bbc5864eb447b7f285ba18482522929f1a11e86ee1c68dbe61a954e54f94827ae9d3a19890e643a9cda4119b2616193be0d6a46e14298c91c6d48e54a957a19b9bb643a904672389568b346ef1bb986a55394828e29eb91bbd48e54a957a8e29bb516ec6120948a4a7c68eba301a08e3918dd2161a326893447b1849586530955a19484d611e817914ec53a161896905ecaf613b9a65030c6ba084800650f94ee4d895ae5698d721bb800653b95ae557986a54d91a246785f629289ce23e800656b955e61a953636f82a25698d720948a6a468919e52686627db90e643a9cda41185be0f685ba5688eca72b958a74ea4c27859dca030958e1ac95928c48d868ea8aae39087d2349803a91b82ae0aa93d2010817a0df40c374e9dca292a4c223e8c1a2828ed21be8d4a0878bf62ab80c296c88b232745bb29289ce23e8d720948a6a00191a24679f1a1c6958a74e9e1616e958e28f876e56486ce17aa4de485476f22f8c5a8c4471b35c9dce7a446ef4e995951b3cc4e224813a7d046bb084800649f92b2499924a4aa925e35c85f2001927e124867e09a927a184911e4498a4a1ae86ce1bb89ca270907a1b2a0de8f446ef4a992aa4a08b3e15e8b7a67a46cf1848eba67e46bb001927e19f92b2184926219899dd1adcb4256c45ff3139cc1084c006084943e122d46649794320a8857e027421312285fe084924a0cfd3164e2935261a833d084c63a15f8211192cdba3f1421318e92b249e92ae4aa857a49986364309c327a78c36433904634c8d7229082a236d92567779d8291b9dce2508b2e4a992826ce8212319929118ec46e1248b5e28182aa18aa506005862e025805301494e253495161969fe1014ca420868052554986a55f462f561951e5568ee658a462b465918a47a986a45e45ff001936249f800653b95ae557986a54d91a246795aa3b195a634ca49e17dc6920949c3e7c685f517eca426ff45f34e98015122c48a16b857e00195aa52694ee56b955e198830a56945af4ac927a4ab926649886620c292a9122c48a12484d216b9556534948254a86620c2955116bc4d20f8859e4c5951629094e235f94767db90e67089bfe4ae85ad174c07616194fa7c1870116be02227388fa29a9476161a3a22e598ee64e459f290986a523866e79190e67089bfe34c957d134d62e561951e55694c213586523d38d3258a44934ac926e4049279122c00656a949a53b953656b8a4219b9e464399c226ff8d32569447b1b099dd0c2cd322909ce9001c30a001437310d9a410c3cd4e94b42ff907950501eca6a1674047016a499001c2fe001804601e931617c86ee4d443034cd93160add86a4d4414f35c9f86733a57101ec2fe01e8046174935101ec2fe05382b601e830e01180064e291f6372830292685824df92ce2d083724de988e4c5437316092ce372a49a4dfa446323937630d914244e88fa2738a4a44a863e08782223e2828a0dc936e74ea4be35281ce1dc93950dcc89691590868b64303053858201192f64b380063638a6644e814e09693160c0937e2d0988e4de88fa2738a4a18f809a4d4862e94d86ba3498fb24e59c726ec828a0dc93724b9876d0dcc8fa2d083724db9c1e1dd87724dd888e5d24373228a4550c0c0063728046450913a05386b63ab8dc642a93522a1a4364de93760a8862e98b93724f08c3623b821a7568a561efa296405903a4db8f5e16b849275e42b70bf807a011938a0c391f60ad933605380064c59bd603693523b9937a27383024df8a5218a84d635e86b667686ba67099be3a18faa3ec8dde6748f7a41199ce32b9b062548da90c0ca4a4d49316372914244e86b68aa8eae94ea0fa2c38d8a36088467319df64ff86164db83f28168d2626f91be2cba55a7d381fe6b642b701193164cd92f618e913e44d82b64d4407b0c082fe001805a1ad8372746804601e93350dcc2fe01192f64e193164d4800618d862e74c4303011a22901ed3864d4929e4c5404701e814e01183020018d728e9869209480061ad830e341a28278c9c3e44391064e9816a7c692210c0c37205786b68ba8589025c3e25554047001807a02585fa11e894e0118302523404717e8046001447b21085fa0018d724e6830e48443730c38909))) (q (q (ReplayFast.packedGroup 6 0x46795a635c955e0a89b2e4e6953617d949912cccea10c43db1b197cd0ecc3b24ad8bd24a243b32f28bce4a343970a89b2d0bfc432806a5126e740ff1048615027c09e4ac951e00195ae58a80fe0059d5a6d690a674883b103fc05203f83960be923200195ae10489ce4c083da579812e0bf857e122e39263b42ff54797620cd82fd0f6c412273930247a951e4b985860f686c658a96225738b3e4fd8b7a51343db58a96225738b3e4fd8b7a0cd99010ecc57e556439700195ae00284b103fd62a547800656b829e014841258b8a4234c82fa48c80fe0058d5a08689b275695e640a9c163c590ce0b1a5a237b96222f084369339d8a63840ff547962a58b8d3200195ae01480fe588a4ee433904691b82ff16193f503fd51e58a962e34c805203f95e676da32a57390ce41182fd03fd51e58a962e47a80524b980fe57342ff26fa4ba77893f6160955903fc8d234ca4d293c80a24fd833692e8b4a42c8f3e0ec409f547800656b92b2027801615f862d027c0524ac800656b938a09491ee47a841215f809e2929f1a16e857e55695861358f52530865216c8f967238539027c00656b938a18e84d1014c09e0bd805101fc2fa12d40530e5848a0e5809e0f68016014807e15f92a901fe42a26d8a360869d5a34e82fa4059c3201f80fe35c9f768c0a05649e958201d800a5598b3e55e40ff15f92b101fd2128c09231014c3960f6801628d88ee027829e29784928e4862e454805235c89b64e994d2538951a0918dbe70290e643a90ee43c82fa736903640c908a3ca84b616f9d1601d800a01f883a53e951203f950a95582fd1adc2fa48a45d30be920d116d3a649943db0e5809e0f6857e161a392454845a18482fa12d80760028b7a1ada18a55e954e544986a17446b76a386c26ab45d3561955a4fd95ce132c4ca81044b72429231116d1528e482fa116951a54794d248294e279290e643a9cda41185d269c445b8e4845a561955a491962d116c30a02543db23e829e44992b2499911e4aa927a1248d7236f86668c0830a43990ea4ab9cda411861229285be0f6895e00292a672b9282272857a4958b4291ba3c2349a532252a0b64e592861df802e0049bb24a49eea116447364e847265e44b30be92310e5c006027838356982130b289f107bd29696940c32d29d81027c0c208481ee02793165479416184a26a09a867e54594e227199fa02bcd720b793ae3ae95120bb8b4236a94d6428947670c81820469509027c0c208481ee02792de18499fa0e586124e2820609d8eba4e0937e2718d7215e86c24b38b4236a90a270c830647d84b24d48dbe0468e5e4dd8c360599b72133936e2de838202b987a62f974112cd3824df92ce2d0938a4bd8c4667c8c9667a43970ad9389027c0c208481ee0e59466027867e12d84b26a791fe8e986ee50c44b3030821207b8396519809e12c84b750c84b6500a3a647f44b719898ed027c0c208481ee02783970e5867e18486ca12cc57a19f826a3ae82ee0c184b28e9818248c921248a922647e871a48744b319f84b27d78c9e12d86b652394ba52d93a252a871b2718d722d09ffe04646b71ad8c4667c46b755e95f21988c4e6a544b7327962253095fe31299f112cd232484922a48991fa481847b2718b42535439709d9a5a18499fa0e5862a18482763ae8fe616486c20c1890a0fa83ba0a683e23118f826a580ce8fe8c9d0faca4a81e89825b98f390e5c612081955a0e598862bd9aea69984d6561439747b91ea18482760c1923216486c23e08346033846a11592a207241ef00194ee001943e08480c24d895ae0e581ee56586b656941ef09d858e00195ae569859a07b958e55783ea5648d5623195a211e88c2562447b27180062cf94d68e994990facdbe0a88a3e35c80060da95a28e9949a19885ea0fa81367bc958907bc0065698a4a56b91a24678c1a9558b5a564958a5578d72271826a00184b607b87ba288836e52682e2198847907bcfde07b882a56888861b888fe2cfa4610e5c0c209d8fcd0dac88e0e5421303082120da951a4c5951e5058a4236d82de1db867e1f494e20a8a09e869a3a67d786ca04d94765428ebe19884b21c647d319f86c6538a09e8e994761989a0d1dbc2de4eb94d21db87d2538865a67747d3189915e7919fba419476f1b186be538865a683471b17a95051bbc66250043e3198866e54a43bb25b948d0dac0c2084836a4e1938a7a893810dac3060da946248b962658b86b600586ee3af961e56083e2555867e8e99f5e32794be0ee9ac51bbd1e247995820f88dbe555a3a67d783f652f95fa35b86625728fd246195e10dac3061bb8ebe0da9ea2586922a454957e19fa3a67d78c9e52e8c466b1436b1bb8a4247a91ee58a962248c89c634c871a57f95860a88dba18d9d1276090c22569fca2cf836a0fd9c4257392d657946ef1bb8db67a8945e47591de48a876e57787d2571915235b83f51f4d15255fa3a67d794ba0cf95f51dbd1de475a4d230288d27ab8ac2) (ReplayFast.packedGroup 6 0x239a31a23a408f02383a113dc4f66a9875e5ce44f71d487565d044d312989dd12dcbb26db8dfe10340f3007800e03c44b329aa379124de4e0bc448b01c8829110c6968d943f70f28b790faccd67bb43e3307a1523d143c354d949a0d993d10eed58e56586e656243972ed93410dad5b656e88a2574431b0c68c460da431b57f8c4a5304303561955a19494c10b1dcba55742b72e9a39e6f9840d08ec4f628a420b08295a9060c182587831a578420b665958d060c302149414f29f8a9a30840af6da89d501fca3673f902a7058f1643382c627ba42d014c05202799f9014c096027807e09d805206082b6547814e082841200194ee0e5a3b63898eba54495160ee823a02b89ca53ea4322cf94490eec4120e5a3b63868eba544951671b94fa2cf944a0b78b790e5ce1a3818e2610492e271c9d8a25da01a23e9d4d053c276053820b543822e0829851053c276292814e00194ee54589c63ae95120ee839654143bb292951635c95121048ed253e8b3e10c9d8a4b88d0a34983c2542439704b82ff2f397cd0adc182827807d060c2b6014807e027809609d8e8e104818208b8a4a053ce8e05341838ed89d6806414f104842610ca5f29674097025818201f814e027805254782765458d7239583ba1b24183025811300194ed025c11201f809e05381820bf83961b29ea219f80950e5d15219f86c9060c05201f809e0538206621841258a962e34c9ab68038aa1044c07e001811256a414f01f814e09d83963958052053951e5458d7200194ee10482de3bc81810eec00653b915e4e694e10e5c07e053a09d0c0cbca2f495d9053c14e3b1805201f809e09d8ebe0ad82fe0e5a5d60c09c42025962d0e5c05e01a84b2077430309da56a089803e29083f645489c67a886b90adc07e0278206614409f014841202782b60618615027c07e09d820602786c60c0822e618430302782b601486c60e5807e0818412292857a0bd83060c092ce0cd986295498e50c0c57a01484127108a268af98e60cd93ca4fd93ee47e8d728e983010e5c09e01f820609d839608b86c66184397014807e02782b609d906244586c609d84120c184b60fa83ba6519a0e0f8955a80f95850dacc4252a42ff27a82760bd923a7a893850adcafe014416b2718a4234c8bca368414f01f830626e9d867a89229027c0fe014407f134814e499857e01484d205382a653882a201f926602794d2249947654c931605a94d10a9c412061862105ac67267786c267e414f134814e15f82fe053807e134809e0148412454862a35c85864e9816a0058336273830a64386c20a998f68e482b50c2d0723e8834d0bfc4d2053857e0bf43034e693a10bfc4d201f814e027915218a8d721af93a600582a612282b50a9c9ce29a82528f89dbd05ad3ca0e593bd053c07e134809e01484924aa927a35c861e8e9867a4928666490811b1b199dd02bc4120bf407f046807e15f84d101fc07e04684d215f80ae027830201486f205384d2027816a06194d253882a2196892645797c105ac09e134915235c80521bc85f2134811a18a9152053809e0148412292812605a986a16182a502bc4d2046857e027890a0538a4e04684d202780520c29316061917a54594d209494e20a8865a249915e51d9e326a7a50698580ad0c2c052027811e0ad814e293811a134809e0148412454862a35c816a61a93a6005858604982a74f2833645a976105acd7254a82a24e6915e5209e3294182a6005414f04684d2027814e05a82fa48b416b0be922a482853a0c2414f04684d2027836a04684d215f809e36d805205386f204684d211084d2027805205a863a16794d1110d3164dc8bd280b90d23d585864b38336110459f35f8183538939a51d414f04684d2027818248a920a48b830a053853b19c857e483452b0cd8529053c11a1348182482814e48b418304684d202781820da445b0be93850dac57e025418304682fa134809e01481824c5951635c94e20a88f9251d857e18e4183134814f15f84d2027805205a938235c93a6053801505ac4d2027915218e830a16783e2520414f4e08d3277785fa26f90ce4db8f6e3b481fe14a833605341272739d8a98c8b4d046d1f20be811a4a1924a04992aa134809e35c816a0278d7228f926613480521048a4a124927a1879c420a8a282289818215e9292495836a0cd853a4a94127492811a4a191f2134809e01492ae36da02e4358ff60499292124867e09a899a16b411b47c82fa046924905ac45a005411b47c92aa05a92ae293809e35c926613480521048492187927a710a282289818215e9292495833614e92a60468c422278b42758453b3aea2be639416b0278d72014811e447926644984d2290830a34c862617e90d64099d5a0058a4678c853a49b826a187927a0bb816a743870e07f9d1226b893114ec52e12444d300184d24d8853a16cc2ce569453b3bb84d302784d214e44971258e6914ec00653b959680095a5134c00649f809e014800653b91a2)) (q (ReplayFast.packedGroup 6 0x4aa40d70358401099c30649e40d70a68b5e0e78592035958248b91e2479955654696263b980160be938609482665bd40d70169f8e1a2838e035a13a0be938278c84ea66f86c667640d70169f8e0e7859212185d28178c3e094a6020298d3218d9d824338b422d28f6e471954e5709fb229e81fe03545d3846853334c88de7834487465919a55e952a53895ea7f7956e00590420be8a7a4d4438f484920a4898e7a48a429b0a68b5e0e386c612b809d0e3cb5e15f839e1008682016a5ca6778d76848826a21d8cfa11c429b0a6839e0e3429b0a686c2100868e121948252e93124bd4487121836617444870e782b90a6c4860a644170e78366105830319b8301121e30e100441764f904a876968a65f9a0612198010a6c39e0a6838f1af86c617198ee027805a82ea1663a88e9e67699522698dea14c947a0be933633e99910a6d6da0a6839e3459f360e39bf210586c2676995268d8b0284e44170e7829a7cd9bf20e38d5a27388fa8f9a4021008a6618296f60948a060aa9f1a8c9841628c460b0e7866a18282fa4df8ac64cd429b0a68401116c3660aec2ba65444032d780510aed04a876968a6649a4a12198090a6c29a1a386c267e931e1168bb50a6c39e0a6840235d92da26c839e752a1228578bde0ae8b420d9a14264e9a6e3799949100c29a0e7805a8598b227888a060aa84ea1008b8e91fa13a52e9552656957d2e3da0a67d931e2be44032738b4e6ec84012c8c39e016a16619a860a0be8b212d7d31e4c34b234dc93164e192d24df460b484922e48291f6491920d0a6c39e0a68d761829c6e2de89b20e792da752a122855a15d182c60a0054afb56094be1949555182c39e4b68bde26c8d2e0aed94e8488366857429b299839e016a1660a680162c89e2278c825228684ea0bb8b5e0aea47e3e642bb0aea13a58995161829a610aec0162be82ba5534b5f29ba06d2c8c0160e7805a2e3a47e2c88b2e2d74b236238b2235e94d10a6c39e23e89ce2919c76087829a0a2828228c41e35fc82c2629406f01b81e12f9ceda5cc4bdf76192ad2f1c60a0254bb7482860a48b4b8f859866b4fb9382554866a52e4b730c191f92d7c5d20aeca3635e9fde74a95120ae8b4267a4b2326d8da64288f7a712931651d8f625344b032d08fb92becb4291f9a312bde1c24b34ac72d0a1424bd4ac34b3a15675f466b19a836664f4abb4cd8d7a4e1937e4dc860a3764aab4ea93b65488b465404a2f183a4c51a4cb4a4f146772328a461be869220744e376c821e03788d689b825286789ce3ff9dbe19d84e220f95621578a2d2a1c2522a180a60378ffe4804a9b1868d2920fc0426f1883d2a1c162995476776f8015099c26629e441729e82ee1d9841529ec6861974a6f2de89d28784a5f54c825278882ee4b68a0628881625c39bb2077923e23647b709487b5295ccae6884a335c39ff26bb8b7229ea24d28bca6a5a28bfe8e8429b8729bb201aa11d032c0ca54c829a0948a6a78882ee3e08a1a0588a962aa8d960e247b70b8a2c21ed43170e5a39e4d0803a80a42d71a39e324cc805a5c99f8e3ada0668daa0620c5a0721649a5a3608146834a0b67d5a2f22c882d523fca4e27689866ca41e36ea81e11dfc68681e88fe82046931b786911b9c6e66e3436b0da877d270c19e3f348771a689c1126c01621d408f126808d123c89212349f329e90751a4d04246d424f241824d02fc69202f40b30ea80b127bc5ee3d349eb5669b5d139caa613944ff1fd84fd270c26a34449bb3ab8dca1a88c3918ec63a48c46b71ad938126cdda24aa466719686664cd499b00191a1262c00654d45d3174933525de2de49e437363983725ec496f001936125ac006557495f6169a122439a3d256ce860ba48ff28189823ce444323f844202945cf0a88dba29085cd253df6a78a494b0849361249c16227689a20bb483b22387be28b47e731c868a1f98eb631c9f8e1a29f962778a0220e49230bd9381176dbfa163444332384410f7c3de176490b5ec9a421fd9a1523fc69627748ef2c193cd22fcd2e28c9f8a4319f9d190d346190488b3e281d521dc0064d7487326f9d250cfcdbe0cf41a7069947d150ca7a150464f5e581b65c74643190936a54e46431938641211ca5692b465f78c865d190c6424ca484335e9dfd070cbc6271a48506fc1c25c881be5bf41bb06e974d1c6ca3290b44f713d871920ec97e6a447d300193d11d4c90237587523a744d332380a60ca84d11dfd5c2576888a57c476f01881dd1d4ca663a485f907cc1f213a471b6aa973e1d69aa11c3ddca3489b091bcc3c607746bb1ae97911bbc00646746e71b686de21d46bb5ff81aa679467f112a1c519ed71a5e481ba6794663562888a564441b63d99a210697c118ec3064ac462f3048d0d18ac66256b461f2f78a6e2f941971be819517eca2a0438ca117dcdca59845f3018a32516fca06992434f3b5834e29e9fc116eca027b2451b146983116bc0064f5459f00195a114ec0065264527) (ReplayFast.packedGroup 6 0x93480c230280d623480760f483c634086c611a40c301d80c214481ee16182de0ae8e6d07bc0760358612306846a0d183c62f58a46966877e1848c1a118880e0728f820e586c259840c310480760e780d600085860b7857a7aa80c209184021a381ed091c0d601d857a0b785862f584120e780027aa80c20918b5e0818a46025805a3a78ea225f8d8a3608c361ba9f563d6a4ca0a680ca55595ca58785d657e429b84e8b75030d57e56082f67a89352561868e030424703580767aa84120e78bd600085860b7857a1b086c63af80c207b8926029811907be25e0329239046c80e83b877e0d180ce81b81c9032cd322539d82938954d030cb5e55f952a560957a5598e6e2718d322cf8d7a08fa50e290892676590a255c89e6732407704680c201d93ca4fd860a09d90e21164077046831604680d6030800a07b807603280521648416177a3a6544926611e9475032c0d6030811a07b8076002957a01485928e99f5e0c68c9e0af97a901dc00a15f80760148b7a03286c209185de5b79511091d6de55e41ef04681ee39b80521778e5507bc11a03580c2002857e01d805207b84161778dbe199951210f94f907bc11a15f9fca0358076030800a561952a55e935207b9566136824619c829e00589be8319cae29289ce27990a23c68f7a70c9cca0b4854a39a957204d836230da556133831e0eb86c22f9411b0309d0204680160a682b74f293be4eb8ee64fb429b04680160308eb28b99d029529332035800a1849dee0a680ea48e8b420ad82f62b093350add26e85092610a6c07607b829a545a13a177821a121429b5b795123b9954d07bd4e254a957e0e3a3c5046c0c23aca2e61448dca29980d618488fa292a38e0ad829a01d89ce0eb8455032c00a01d8b7a0328a5d030c40203580c24fc811a1a39e324f2805a0d2a1a67d7826a8e981ed0d2d3ae4fb914e45293be1648ee61d9411b37e857e2bd40c3035805a030811a15f86824ab82f60e49385046c0c22d780d6555834a4e1811a164434b560951a55582f64ab807658984ca57240c301680d6030857e16a86820d28393869a3a67d7826a78c81ed0d2ce6e395923a39e80e9030cb5e035834a1648076030811b035868e09482ee05880a690e811a0e4a60219484d652e916e98b87650e4c2520bb81620299196538957e76f9fde005434b0168b5e035834a7e3859201d8b7a0e4952a534853255443930169f8e1a285360e485d24e095c61958b4615145d30e485322d0931619585476a386c66b0453755994e24d4957e0e3957a26f9f060918d7a14d92d242889e655b9cca7e495710d2c0d6164834a01d80c354a94d2554953e34c80c10d2cb5e035859201d83490e4de0e544434b13682a236e834a545839252e434b17085922998d7a22f801623e89ce8e885460468eb60d245c31958f21151c5322de94762aaa141136d5664d4948e55f9c267c1411b0469a0d0d2c6be67e41ef16aa45a53140d703581ee0d284da151857a82645474f293be16a85d1136c34a07b80d613686121518bd60b78a4a9068052177a2dd151c0d62dc8349136c2762dc82de081a2de7e984d618e8b5e14b8eb60169f8e12186be3a78d6a0a8823e09d9d868488dba4cb44876999c62621434b035834a116c4da15e858649b434b07b80d614b845a1848eba3018e4615193ca4eb87023458349116c1ee035845a2f582de16192aa2d792ae49e8d3213591264ab809627b87e61949261116c52e4fc8df64f293ae1c093ee34c93f217b809627ba07619493a107bc5c20b781ee09d8486116a2dd182c59274093ca174c2ba4eb45c307b80d62dc41ef12181ee151c2de161927a116c5de116805107bc0d607b84db495857e4ef41ef03593ee14b848603585924f287024eba62e177801607b8051121c0d6104800209d8b7215e82de8579da22718d7a0c1922e48482672909d11000c002161857e12193ee4f293f24eb82664ef40032d7925644691224ab92664a9927a15e8a4236e82a24aa926e34c8d7a74284d65d69d8274490c21948b322ce894625489423de8f8e13685461708b9200044872d7858615f93ee4f28df64fc914a4fd93ae1c093be34c8dba0a882525bd8ee64bb8a0600586527c68ef64e8445b4cc8d750e3c39e1a440d70e380d60c5d57e54582bb1778051035c0d60e3805225d85de73e40d70e380d618482ba3ae8c064b08e4650a846211682520b89b4e0c5445b0e38485105c052177951d0aec57e0e7841612180521b2915e1a1845a1778b960ae445b0e7845a54a441715f839e1b0848629a825278880522818a1a10585de534951e544865a36f8b4243799fe26b91c298544177888a06094952a465919a5389fde0059f1a1978416523448783d84860be80521779315121c05217792090e3c0d63ac9332184838e67e85de85141ef372a2e6299861223e8a4a273a38e0ad81ed0e3d33283d429b12b8591099c65a72489527f340d70358b5e025857e16a8bde0e3826673e83067528e7a)))) (q (q (q (ReplayFast.packedGroup 6 0xd45e04a9462001943e14b81ce5058d324b7868e78c943218884ea2539e2a02590ce3ad9046000a46e51641cf5188bc6505412b001943e50592de4cc81173e7805103bc006005943d026c59e2f381f9024dd021bb9d0201b8a4a23e89ce18f8d8e09680928c4809a1a6811603b81ea24c858210540ef026869a7408eee23e89ce18f8092292812a01b843e045810e0268e8604080ee2d38772363825a8c4a27a073411710f809a3a18696363809274e89ce04a806e37283ae23e863e299803a8e781166f1810a1f680ee11e8aad07ec0065634117096821e15381f9026cdca9728d8e2998092096a312273812a01b83927408a4a23e863e026912a0c38ffa2d39c6e89e87720459e8a12141170eb8d8e29980929238dca04a806e0e4825a8c4809a0c388fa273863e2928b4e1dca27a44a8ffa740a1ae121409b372a5ca01b8a4a2998c9a27a8285024c43e273812a01b83923729d020eb8a4a23e863e299825a0248742093809a3a18c8e215886228a828604581f60d2411729988fa3728a4a28a821e07a810e6b99bc22d38a7e0459c690a1dd023638a6609689ce23e8569045ca4a209870a38a82860fe800650f811610686024e394dd045d55e8fd9361026c43e024825a04a88fa273863e0eb9d0201b83921d0824e1328dca2928a66026821e01084821f58a2a04380ee2d3a57e292812a01b843e024825a23e89ce18f83ae74083921d0824e132809a08780422998dca1f58a2a04380ee2d384820458a7e71a88ba3bb411774083ae23e89ce18f80921d0812a01b843e096839209384ca026821e0108a663728a4a1f58a2a04380ee394861627c8b4e2ab8af211740ef3538d4a38681162ab409b10f8092096812a23e89ce18f83ae740806e0e4874209384ca29289e22998936160a55a3888e1a0709eda22e80ee11a8099132c3ae23e89ce18f8742372806e292812a21b885a219a0ae86b8102911a5ea24d853e9568d4a386a5562ab83fe2ef424f34d869a2e8908d024c06e23e89ce18f825a1d28092213824d0d2dae624d424f23e89ce18f806e1d280923638a666bc801e093843e04a8a4a3729d020d2830e9118b4e0ac803a7e88812121c1ce3bb434b23e89ce18f806e1d2801e2998d8e093843e04a83923728a4a0ac803a8e78a720d287de47488fa273863e01b874a0078a663728d8e09382b204a83922928a723aa8d4a11ec54e348434b2998dca36389ce23e863e01b874a6bc825a29289e204a9d020eb8b9e27c8e22160a3260d2809910fcdca7409bfa0e0c96e0018381105e27a75d43933729d023f08eae92689ba2c38c563cd434b16083ae969431f53b85de55742872928e1a306871e2d3406f27388fa09691da3648a962a48a760eb8a4a01b857e16081c20a19e167fc8b2626a8b1a1d1831e24d8b4e087828a71a80425c387ce105834a07781ca20581060e4441729288fa3828e2a28a810e0e4c45e185434b96d88e616ba5f6692431f09688fa2738d920a189aa2c6806e3889ca6027428701b828638896b90a1ca4a16081c215f89360a28392030ca6a4fba1f608492c901bcd9209689ce23e857e160806e2c9838615792fe030406f160857e01b83fa2738a4a0a1834a0c78416525a2020a2879224c441701b83fa160a2160a1431f0fea2162929496880831e3008b790d2d67676b943d0a1c58215f806e0fe828610c9dd50a1c06e15f858223e89ce0969ff20a18e0e0fe8a4a23e9d4e8069dd50a1c3fa24d828a5c3939210c82860d28aa101bc06e11a8a4a10544231089a1a68a8cb268b44231088cba32d9a39108ca56687406f292806e105c582070406f30684561058c1a301807609689ce29288fa24d8b4e01b9e16283a1d639244170eb8a4a3868e0e5ae89ce23e825a4769ed63648a962a49e1626a8a2a95687460439d1d026ce1a38088fa3b2915a0c3809a1f043af292825a7c6439349496350e3c422610890e660434b29288fa3819646753431710e9a410c0dd8a93342d710a99910b4c57a4e4429f0598e650a6cd1672a84ed091ca4a90441ef0ae9511070c9ce6eca0de8c98b4d046c9c674f40d719b86cd031c0c68d340c35a996a2026409f171809d025c4d61789a6501dc0d601d8bd615e82de16180c20028b5e04682d6025411b2d7933a39b82a204689220bd93364e184d635e823e36e840273987e6170411b33392ad030c0d601d8bd616182de15e80c2184811a4cc805242b85de466957e54a927a561877e35e823e271948e0c09bb643a90467239cde741411b39b85de032c0523ac99f9030c07615e82de0358bd603084120e780024be8b5e07081ee014868e78c84ea09180ca47795521df811a52e86c6417424701d857a1a39e3213a80d62f582de47995561df811a1358afa1b19a75032c41201d839e0358bd600089c615e82de16180c207b8b5e014868e01692fa07080ca74489ca35a86ea3a786c604641c3560957a55f952a55b8d3207041ef4be892227182f62ae40c303580c2) (ReplayFast.packedGroup 6 0x15fc076000893a0dc41ef4df957a07b859e01d800255e85e600d922604796f61a38c7e0aa857e188954e54484ea13597b512bdec61a682528e99e320bb81622af9bbe16094c50e3c8921b389623a242df7a0804105ac5860b7857a12b841230c838e66f8332164a13a00a8eb605a926e555952a081863634ca32d05acd7a135927a560816a55e45930e38eb200a44af18082dd0e3c60267e40eb48e8b4203a437300583378ac895e10e92f10cbe0128ac838e4bc430f01da1060559ace05e415701d80020c384ae0558036164415712b85d201d80021b18efe055918e1e0415701d800206183361b196ba0dc832e3858e3638f89d6753800e79b815512bc6c612b809d174c07600085d20c3db96841a55241c9ace4b880160c3895d174c07600086c60d2837201d80ae1a18e110d3c34e00f40ef2ec8201006c01a03b42470068245170c01a4c145af006a0e916ac01a29e456b00687b5157c01a20f454b0068889151c01a1c344b300684b1124c01a124453f00687f909cc01a09c4537006915514cc01a23c452f006862d02fc01a02f451b00689dd144c01a76f44db006931902ec01a02e44cf0068b0d132c01a793448700692c5120c01a2d6447b006a2f9119c01a7904463006a3a9116c01a3e0443f006a0a910dc01a2d944330068c8110ac01a77243df0069cc50eac01a720439f006908d0c2c01a6c442b70069b09080c01a2ab40430068041073c60e014412f01d800200a950500dc58600d828608081ce09d8076000845a4fa93ae4fb93f22f2860635e8d32290933e28b8da200590d643389ae26f8ff641193da36780de4b98b2e4f79e1204b883a4f840370738076000803600a933201d80028b99d024b393ca4e893be0f793ed080c57e08081ce0ad8015080c01a01d89ce00281ce15f82860c2820276f8df5080c07600086c21af8aa1073c07600081ce10c81860cd820209e83aa2fb8e3e385839e84186c65a096861bf87810eac1ce1b180760008372080857e073807609e86c610a839e40892363b58a76948973265483aa68d44330a781cd10ac2860e783522de80de4b989926f68be5073c2020e7807610a8b7a03781ce9479bd1073c0760e7842a0d481cd10ac42a0e780766b3842a080839e01d800251284325c39eb207244330e780de0a28aaa0cd8602146442b0e78076000803e806420315f800a01d86220e780760809ace00f4203080842701d8aa200042030e780760008eb61b084263bc82023fba175080c07633a820242589d5109c07600084268d2a019109c076073441711a81cd082ceaa214a27d060c18201d800608243fb562959222595a10f6e5ba48543b309690f90ebca4682f893d08ed59a08e4393001958909ec3fa01d800209e83ae0e485860ec43af0f68076109924e3b7827a10583ae09d822e351842a14b86be1b183c678c8d76077843274ea5da236a3fa20d8fee06b443301d81820fe442b09e83fa01d800215e954e2f39541109c27a2f5841601d83da76292e2188427b01d83da95492361b1827a01d83da95484160fe9d8a0eb8002109801628e830d109d2e224e89ce0ec430f109998e0c3890e610442710a92f1106cc7e027441710583d909ed86209e9731105c07680391ad0fec3ae1b19a410f6c6c601d83ae0dc80010ebc07630a83934c8809d0d2c6c60cbc0761e080010c9c32657c832e22495d90cbd2260c9e2a20c9889e48643278a895d10c3e2ca5e0405f017a4150bfcc0600042870a186ed0b4cd8e0c9832e1a6826a15d41eb0ca832220381e90a1c2861b18076000832a0c887810a9c0760a980010a7c07618842870ca8322080c07607ae01a00040d735f80d5056ca7683540a7006832a7e0407f1d0815a8b0403f841817900dc00653b8076000803e01d80020618eb200d99f900fc05200dc5e6538402b1808051006c01a00a8a4a266820201d800246685e6014402b266802a01d80022a78a8230b91e646a860e2f4812e0f697ed00ac07600680a61b586de2a78a8229181e9006c99a01d800200a91e618391de2cd80162a98a82354801a00f8232460835e756821a705983a01f90ce10d8ded00ad1de001802a0a7995e00ac2d202986d61b78a922a0899a01d800200a809e443811e00d9b3603e919a22c85e685f8b6e5f2403701d80020478a9e2a091aa46685e65f48eba4738c260bf402b01d80a60068a9e00f86da00d8a8200a89da0028c2688b8285093c24e67e42d32669332657429f08491310a1c076000801a2a0835e107424f93a97b107ae59a20788b630841cf10c800105ec4261188001050d8c61e798e104ac4660508001045c7ca2e7881903bca6640740970a781c9000c00202582f6497800650f80ee15f942103bd46251794164919431025c00650f945e505809631f9d023ac862650894323e79fde13580ee63b8179025c1165054003001943e000809650894167408115025c1ce0009416518800650f942251785aa34c94325169e2a433904691b82d1)) (q (ReplayFast.packedGroup 6 0x181846215183860c9991e11380c21318b2a1cd81c5059c6421aa9aca645850a69d40c306884520c9802238d8e2a6478286062862e18183fa113807603082b61518fe236183be1aa84c1030c2862a38b1205984c61aa856207184361e687962f980c278596965a496fa59496820839639071e3d623a418b1818c5e14b41672c18b1213040230fe84520a18076566802213a84ee00b81f68d58d1e38f8e2a14486aa13240230fe832611384520a18076186860638a862e1108e3e385854e15484be13090fa154854e155959a160a16e0598c9243d802200b81f60629e8a03083a6071970d144ca6614b8c8e16444cb7188d16068a0ba1909aca645851e62641670598eed11fdabe644850a69a4473118860670a85450fec7fa181828638a8536027432700180760c9847211f84ae0fe83d912bd21622a82f90fec2fa563991a0fe447311c8006221807612ba33219844af0c9888601d84920be888e8cf9591124c07611fc2fe186447301d861a01d857a07e43270c9809d0f8c57a1fe432731c83e20c943fb564889e48543e301d8ddd0dac2fa07e888e0c2432731c8c8e2e6888601d83fa18283e20da8326037c0e203785990fecc72323828601d851a12e82fa221830a22781d60bc43ef00183f90f8c60a18183e20da430b00195910bcc00648542e700185b10a9c21e01041a30a9811103cc8ce03c41871b78829051cfc212b40bb60181a25e7401300480ba05182e60bc8ece06142f300a869e0578322293830a15e834605e83ee0bc84910c2c02a3728a4e321830a3948aee0d7848a18d81790c2c02a3728a4e1a7815e6c7832229a8ae60c285362408e1a71f84ea0e7c7468d742e700a80ba90e82e616542f3288802a1a7815e0c884710b9e3a602e414700a80ba32180fe00a869e0578322111845212f81460b98a06288848a20a84ca0e798566ec42e7057832229a93560b98492260898e26983463d240bb0bc861a11f80121bc8abe00a82f2016832229a85da0948ffe03f87b62018aee35780ba2e888fa27385123a589a9176c02a016847e17640bb0c8825e07280ba17c447f29382f200a8e8638a847e20a8a22416a24111fc02a3a1832201c845911cc48a10f42f300a80120c882f22af869217d8e8614e876e188847e19787020c28b1e11c99dd11fc6665ff99de11f99791dbc02a3728a4e0c8857a16787021db81460bb8aee0c88982132a0de357476f29a8ca28e7801e00382ae28a898e0e747035b3817917dc02a1a485f667e8623188a3b91a4c1860048ecd0bcc02a22e81621f189da80c89a21bc818639d8e860bc8a061a441870018116061955d1bcc7c622ea03200a8a4e37288fe1a4c2ae0d3418717b99f900ac02a0c0416b0f187cd00ac076100830e05a807600a81850c7c31e1a480120c38ebd1a4c31e0f3c6c60cec16a01d431f0048ec90c0c0060c78051051c2ae94a401323481d623486f200486162b988d21f381dd045c00656a40130c0801229187026e89eaa04540130ce8012045dbb21c040130ce814600483ce0aa8906058815e234832229a863a0d5811629d8ada33d8d021f984590f3cae60d58615051c8d20c88152051876e010433b1f6833a23483ca33d433b23487da05183220ce8a120c083460f38b562c68c622c584b21c080761f6833a2879eaa3b19ba2247809e39443cf1f688d20c0869234083ce934469323487de05781623298eae1a487fb01d86191f9ce86329433b234833a1b788191f7c1460548bae2ea834d1f6c61623484131db86890d3ca6a829832201080722074247104834d00fc41200f400309180010c0c4120c047d796b80010cec33a000407701d8001151c54600047cf10494ad17dc5f6000414f104814d049c41204943eb10483e902bc41202b452f14b80011f0c41270d47b728280011e7d662000479310492351dfc412496476710493491d2cee200047471049d4d1c7c412275470f84580011c2c412954435310483511c0c82200046ff10490711bac4126fa46df1049d891b6c41297746d71049ec11b3e3fe00046cb104a0091a5c41279d469394680011a3c41224b468b104a3451a0c4128ed4673104a349118c462000466b104a211199c412852465f1049fa9195c412841463f104a00d18ec4126e546371049b910adc2b6000462f2fc8001114c45200043470d180010d7c4120d7444f1138001112c44a000444711180010fcc3f200046231049b0d0fbc3ee000435710483550ffc4120ff46173028001184c41230a460f1048c2d102c4121024407104840511ac46a000445f1178001182cc1600046073048001115c45600045e31048c21167d0ca000457b306800114ac26a78542fb1678076032957a000961e18382fa4a985e25539512081961a18d8d324338f6e15e852a4fa45e3032961e0be92a655e961a2538d3254442fb16780360be81ed032c59e01d80025448602032859e1af859e01d8002544860231f8051174c69678b459328a8b9e1f742fb0be9225) (ReplayFast.packedGroup 6 0x6c81f605982b2160855601f8fce057827106cc6c63b2852a3778ece38b805a01780fe566a1d61109bae08983d22c18b6e7e8841e5b39efa1b18dde14a84420178b062db841e5b381967868eed065c58e71881f28a940ff1b180fd017c4421b1805e15d8eca0168ece38ba1d606c85620a382ca09481ee0b98006130921623e8b4e2739ff28f68786065871207e42e71609bae7b1428f1b1805e3bb41b3154805f15c86c615d8eca017859a16383be06c40c31a680c106ccc760e1405f1b185768758eca377852a110851e0a2828e0a0805e2db85428f68b0a23e926a10781ca12a840d017c4421b185763b2a1d63b3851e0b985820ef82820a3828a38b805a158852a0a181a22cb800615781b223e9f1a0878b4e71b805e1dd87860da8e8239f854a10b847d157c2861308ffe7c6821e15742e72cb9bae162809234d82e5147c6c615d8ece15889362cb851d15dc6c60278eae18642e700181b30b981b115cc56271f809d158c6c63888619089c502117407f29a8cee3b2915a23b9ec5017cdfe1cc88c20a1805e089807e01045531b18fcd151c8e699888e914dc57207c452f3aaa5ca988452b1b1861a1b183ca166858a096852a3ab809d14ac3ca2de80ea0f2a1d629b451700195a5110cb2e1b18516110438743e8386030c26a03044431b1852a2b58ad229f852e1668b620ef8eca3b38e2e14d9ba6172893e7199bc2110453734d90f914bc6c614a85c614b861a3ab805114bceca3b38092090452b2b58ad22cb86c6162858e2d88ece38b8b4e147c242145c1a2001988e569450f0029511013c04e654450b1348e99140c10e6e244ab12884aa1c5406f3538d4a01b820113fc1ca3bb44c3068800609095a67f7953512fc2866f1932510bc62697286310cac3220ca8129109c72a7ce43ab2bf87f90d3c0623ef42970eaa08a0f78e9909ed9e25c699ea013993908cd6425a6842e59c412f12f8bb22e6812903ac90623e827a03a80721b782327c08a1227e8022209878a26389720a580ea1b7812d09ec27a23e89027fb427b03a86de03a88fa7c08a1616782790a7c3c66ec427b03a88fa7c08a1227e87d603a80722bc834a3b396b504bc8fa04b9f01055cce686340eb09e83fa09e829e111969640b80ea1d381550a7c27a40b827a018829e0f18b810a7c0ea27e807628588fa394800616896665b4964d09ec27a01d80ea8b5897226187ae0f2859909ec97226187ae2b687a603a834d055c02201d81a224089061869bbe378815609e829e2e284fd0d3c35e78083510a7d63e593850e592427b59796ee14396c1055d6ea596850e5af412f01d8a1a2858a1226389fa3f390fa2338ffe0b881520d340eb01a9e6d022c07603a86120228ba61838ae62b881563ad8cea2b786c600c800a01d877e04b851614299bd04bd8c614098fe63e97621fb812d055c15603a829d055c08a2e9807603a860e2b98aa103ac08a055827a10980760228ba6055909e2b3a18e09e944a13080ea02bc0ae1a1867103ac0ea00d84e9130c0765918e063898bd623e8745109e18e10941570228ba613081560038bfa0d28eba10941574d3815616189962f5408b0228076147833a195451f02284550d2c35e01d408b14780760d2808a2fa8afd126d23a34ca1e9022c49a01d808a2b986561b78c0e183451f01d827a18484560938ae63898e1a0d7845601da0e201c806a0cb801502cc75e02c40eb03a8af510fde3216b843d146dfae24f44cb1b584ca06145130c3905513ac6b63bf8b420be43ff2b9806a0d541cf1b586da6f983fd002c1ce8468009132c7c2003a5bd0c5d9fa0c597b1073c11201d800a06781a20739b4e73e8252538876685385e665e41cf04480763ad8eba073400b044800a48241cf0739519002c00a10081a200d9dea39544c71be9c6e7769d3a35287ca08040cf0338459051cdca05144c3102807512fe19604a44bb2258d6503bc63601d40b70ca80ed01fc0b601f441f107845d126c6ea00844578068455124c4a617e44733608751114dff26f3431f0c786cd06cd366126988e4c240bb02e972206c9709113c34611a414391c858d02ec0ba050444b1c78449106c41a03f444325fa589106c6be1068afd03bcb0603b43fb0f187910f8cd6e11643b319781d50e9d9d232b99c90c9ca6a14a420f575922222495ed06eccd27b18ec506cc1aa5bf40bb06c80b9050c1ba60140231248021021c142021984e142985d021c5060214023083807637783260e18d1a34783a60e18902346802201d854e059861a07c86a60b88e3e15e8f850e9c5c63a780510e1e0366b7432701d8381083c45201d8dde06881c638d83e28db41c76399a4e14299d9062c076163416707d84e9008c3e21248021037c07643e40c33638575008c7fa00883fa0c984520a181a201d8e361818e2a062991e059846215180c232288da23881c603781c9071c07606884520fe8e3638a8286062816612e83b211c40c301d81a211483fa0088e3638a82860628166))) (q (q (ReplayFast.packedGroup 6 0x5e405f00899ed015d8d213e99c5014c0163b3402f105802300b841a01d805e06885c6001805263a95365699fde565802e01798ea1068076008858e27380924f9402f1068076001894a106800601d95a5008c086027859a01580ae017975602180226ec97de40b97f6243809e0a4893a06c402300b805e008409f00b805e02740af00b805e0a28086166809f01d83fa1e0408700b805e0f180231e08021015c05600b8086008c0221174087015802e0178781015c0620218076186809e017806202180220f1a3260d68ab20159a422e2807602d800603d8a761718de202b8be241a8f420f9846e88299523bb83c2416805102dc0060489215015c09e01883c60d68ab26ec8086008805e067890a03d80220179a426858b8a01581320ea8eea3788bd9027c02e0179991021c68a00b805e69082d65ec402f02780de04a802e09496ce0bb84a633e402f052802e29f80b610683aa04a8dca29980de111807601781a2071818a5c3858a0a28d8e1749d668e7a0360218e3a0498491071c14a02d841a037844601d81e9052c02e29d812a1278ca2007839a052a1dd00bc1c610683aa04a805e1348ca28e78dca299810e00e926a00b844606881f602141c710683aa04a805e1348ca23728a66111802238ea172089418b10680761f4414b16080dd02dc1c606283aa372841a008805e02d8e4227e812a2c180de29980761628d8e1748eee0828c6e337838a052420b2c184b62de41c7062841a04a96ce01d83d213f418b017841a0ea80b600880ae037812a5b394f102dc12a2ec83aa37282860178e3a2b483de02d412b01783aa372a4361068ea201d858a04a83d206284a292281ca0bc418b01783aa372a436037841a01d858a04a83d23a69f1210683aa01780763728ea21a8a39e90d80de162812a0ef83d23a68d8226789a629982860628a4a00e9f1a08782da15a418b10684ee111805e068926a103a02a07140df10680de017809e63a818904ac41a008805e33c812a0be40df10680dd04ac12a68d41f7017a2863c78e9d061c63606141eb3bb80da0f5412b6908cae692412701781a25b19682141966d03ec06a86e40f32b78ba617840ef001953656b865a25a40af281993100cc28a193401702b80320058076017879210540af00c805e00583c6105408b3528d4e080403301780161058032017833a1b0805e005807618e86fe1c2851a02240331b08032005807601783ce0c3863a1bf870a022857e24f897e2738d7628081ca1978eaa100408b0dc807500dc43a5bf4033017801604a80760ce803d005c07601780320058bd600d84562b9a3be18e86fe0cb403702280322f586c200d80f201d4033082803601d805e03b8ba603e81261a5803202b849a395412701d805e03e964602280ee29188fa381874503ec08a03b820a29188fa00d807603e905635d8e0629a874503bc20a022807601784562b9868a3cb8e1a8dc85e100dc20a03b89ce0228a46944805e01d81261158ba6591904223e803607a821a1788a260438e1a19c89361a385aa01f8256161a3da13a944903bc0ee3898d5a08880ee28181f503bc0760178222591823211580ee289874503bc08a017822211580ee01d964608c821a28a8eba33a9f2207d422301d8bd6195421b0178076115823259180ee28a805a3818ebd03ec08a03b821a415851238680fa205868230340fb02286de03e421b33a8411082ceba3ad840103cc71e0419b6a35d81d603c81c907dc07601780321b09e2200580361ad8d3a85141f30ec8cf503fc0621a240cb1038ca27ed40930b181a1017c3aa1b1838207c86c638285c6014805e3f3858e09a9ec68e98cf9017c5c60148eae00181f21b18e0a094805e130869a7b196ce0bb405f3ab80ca03f86c625a8a6a07c844638a8e0a38b8e220a1805e06888fa24d822202482267188ef654d8ca213583a667341f300181f638a80fe11783321b18e2e38881a217181f20278eae25a95a6032821a0248209086c2a20cc828606885c62629fde1358d7a56585222d38f663dc8f6a3de8f12429a04272b93625628a861be921607e8a3e991420b3dd824107cc6c625a81f638a80fe11783321b18e2e388828606885c6082809e5698f76565a0e207c855211681a217186261a6898a1358f7e7f9420b1b1927d07dc6c606881f6001820649f41f738881fe24d86c6068821a06c41f31b190f907bc0129728029076d2ea526862a55741b30019595065c8ca27284c61be8b5296a41672cf89be93940b7729850a02da39e11c407f08882a5017c57601786c61108eca016807e14b854e80d906214d9c622a3a2a62db407f01786c63b3959a38b8eca016a1d611082862c18e7e6eb9ba627a8b6e0f4820201f8c9a1cc816628a820a21a81da5668eca065882e3f341671108b062db805e1b1a1d63b38e2e03f89ea01f8c9a1cc852a3778eca016959a0898a2207d81660ac882e71e8fcd01fc52a1b18dde3b38e2e3b2805a01780fe566a1d61109bae0898286) (ReplayFast.packedGroup 6 0x2a82d20498b5e1a68b2e2d283e6016804663a9ec601281ba33880ce04b802207b9ba9049c01614540c331ba3ad02ac0aa01583d102acb5e015c01600195a6030953635e840e0e482fa929801600180560f7839204995a626f840e0be8b3e29980aa48583da137830a050814e8e781662818a1a0ab81ce32888828bb872a1d886e21d2416737282ea3a192be8bb414f0058142001840e0be80560f78126569839202a9216137830a0f680c22cf8dca299814e0598bc225692be23aa2ee21f89fe284897a26887421cf828e74b9b1666e997211d981d059c016001840e0be95a60e480aa0f680c254d8d7a26f8b3e669414f0058142001840e0be80560f795a60e480aa48584de0c283da030953635e89be2cf82aa0aba47a2888a060e489be2cf835a3498d9a42c908a3318c3621ea2ee149828602d848a01041430058dca10380060be95a60e48b3e01580c202080aa0f6814242c908a3318c363328bc2021934215096aa10881ae0b68545050c0160be81420e440ab005800601583de56980c254d8d7a0e489be10382fa2cf80aa053830a1cb87621b8816604d84ba8309005059c0160e482fa569953631285d649f872e2cf94f2281816642890b275a908a7c290be061416700583920be95a6050c64654d40ab005800656980c254d8d7a0e4840e0be9cae00580060fb8056030808256995364288f7a02a927e7f9811102ac01605880aa0e4812600195a626f840e0be8b3e09480da53c9f4a0bb8a223a1887a22089f6221872a75b87421d8828601f83b902ac01600180560f780c20fb808256995360e489be10382fa2cf83e676490a23de91021358111015c01600195a6030953635e839226f840e0be8b3e3a9830a1cb80560f99d9208a90b249f8b7e90e80aa485405700580063a9830a56980c254d8d7a10382fa0e48142485805630d9cae42c908a6b84057372869e3aa8d821038ea605088e6001814e03083ee78c801639c8176269953613c82860448532135833a07d8346015414300583920018ea60c2872e103814e1a795a6030953635e82fa372a43a057927e78c8f26914823e175816642c884630d86e22df85ca3aa91a621c8a4a25f89a6362837a0288932278853201a8141030c01600195a60e4840e0be8b3e3728a661a68d3630d829a3a9814e0c2872e0c593d20dd9e320db80c22818a1a6b9835a2f08cbe795907e1ef9d6a061884a0e181360e743170058ea60c2a3a6485a2da3f69d550a6c0161038d3600195a60e482fa2cf829a053830a1cb8c361a6826a0bb8136424429b00580060a6869a09a83ae20292150a6c01600183de1038d361a6826a0e495a60be8b3e05192160f684de0c285822de9a1a21782ed049c0161038dca0fb83926fe81262928412044829a001801654d82fa56984d62cf9a81049c0161458006005840e1048dca0e482fa2cf81260c5838a18885790c5c0160c583ba6b4441337282e6701440f005840e145434b0a18349103c0163f083ee1bb898a0d280065658ee653b430b0058309100c01649f43ef00589690e4c0160e4404b0059bfa7b18ece06e804902acb4622b80a90f9c0161f442cb1d682c90f7c01652643d30058a99045c01604541eb00581ea29aa3a20f081890ebc01627042130058fcd07ec01607e802e1f887f20eca06a01d418700581f9053c0160fb40f30058211013c0f201386fd03cc0b202d802e38680f1018c0163bb404f005863e1b786ca003814e0138a4601881863b3406311280ad013c63e1b7814e1b280621f88d5a29384ca11b83ae0f283b668597320139a350ebc63e1b7814e3568a4e061ce1a061414f0938086386814e0eb8d610f3c01618843bf00590f90ecc7f610e82a50eac63a1c286fe0cd402300884f50e9c022113432b008832904bc02204b423300882310e8c0228c5431f008831d0e6c0221e7438b008900d0cdc0220cd424700882450e1c022167438300886cd00fc02200f429b0088299000c022000437300884690dac02215b435b0089dc1093c022093434b00884cd0cec02280943330089c2d0cbc02211e431700893b10c3c02211942f300896450b9c0227df42d700897710b2c0225f242c70088e490acc0225f142a700899e10a4c0226a9428f0088e5109ec02239142730088e4d089c02267c42230089ab1086c022605420b008988107dc02269541eb0089699071c02266f41b30089aa9068c02267a418b008993905ec0225c0414b008979104cc0225c6412b0089979049c0226ab40f7008981900dc0365ca40df008805e2f3827901dda1e00899e610e979d005c01600880de0c58075037c0220058076037871e2a8800e2b98349037c022005824e01d40b7008845501bc06e16240b30088aa1023cdd64594083001953614e865225a404b32a8c7231b809e3ad8cda338808600899ea01286ba0bc404b008805e2ad9792679808e020993a5c6867a01280b102bc0220c5409f00899f9020c02202083a205e40930058ec1021c022)) (q (ReplayFast.packedGroup 6 0x49d819901dc9ca1ec807626a832e2358236069807e02192760fc9bc9025c26e025409b7c080326ea89ca03a83260ef402f7c080722bc971200c9baa27280ea0c8800e4268e8e2e1802e785842a13982b60a34097098807d020c0ba074823501bc31a0be4033019807203a9f026ea8af25c4803201ba28e787807f02180a6072406f9598d4a0708322003862e38382b610d873688ca28e7879f1207280420ed81027a28b2901aca6636289a900cdf0242680722bc97120709baa0c88066003806a03e83b600c828e0b1862e0bf8316923a17a099403308789ca007929a095812a160800e2898dca00c80860bf80ee01b8236238864e04785ae08a40330e5848612880963fb803208d406b7c080722bc97120709baa42680ea0c8806601f8282160821e272800e0728106040810a02182fe01a8a0e3728dce10a84521cda56e03ba58601b8236238864e05b817208a406f17080dd01ac2c60c58039019c06601a806e2bc9f026ea971203981c101bc06a019800e0268aea78e87260398286020862e01b409b01a808286d828a24d406b01a829e020c00e0dc4077156a44d01acaca1de806686d806a003862e0a1808a27288fa0a4805a038832635d406b0a189ca23e800e016846226584b20ef402f079a565003c00e04c83fa00b400f04c815601a8ba6102810e18d81320038e0603f823204f406b02d8ae605a8131013d4f210040472638d3d00dc00606a400f293804e020800e05289fe021888607c81d601182f9003c0822928a4e02c9f02013866a01a839200380761d5803501dd79a10e9a1101ac0b20528a4a2939f0201389fe01a9f3e0be812600f9c7a026406b02c866a0038ada0208a4a2939f02013835602b806a387833601d95d65e687ea5e9414b0208a4a29380b2013888608d814a19a81bd052c23605d83922219f0208489d21ea87a203987320ea820d020ca4a29380b201389fe3898e32052823605d839208d9f02221824e863808233fa4662da83fe650820d020c24e197808105dc8a6061414b02c8e26013814a0f1824e22181d20418449052c0b23898ae619f824d02cc02e38980b1011c03e1978046061404f013802e2928a4e052804e7c081760ec818505dc2be017407710e82c2616404f3898076013815703f80b101dce262928a4e7c080b1013ce2602c8e2601d8a4e685804e055824d013c14a3898076293824e5cc9a36863875a0e488d6013407701d8e26689414b05e8a4e292800600b9f025e6814a0be81760f3805d05dcbce044414b292814a05e80762358006293817505ec14a2928a4e38997e209380b20559f028638ae65f997de23583921d6816a5c1414b5ec8a4a2938e2600b80760849f0205288ea05e879227483527bd417b27480e60f29ef5052ccaa073814904cc3ce003412b1ce837e8b08059047c74205f40df049809b0b38165013c1b608d403f061888e0c2400f047803e017813204a800e0e482de02b804e93381fa33b82ca0ac404f00f812a01782fa2f2809a16e804e0458a4e0a3409b00f809a017400f04781de04788d60be811e23088d604a803e00b8086017800e091835211b82261e380dd003c11e23088d604a803e00b808601783ca0ed82260378bb211b8406056800e0d7412b06b803f05e80b60b7803e88e803e0e4818a068403f05e82de04780b62b988ce0fa874e062819e04c812a02d83b600f418b0b7817a02d811e33982f20628a8a0f28df10bcc2de339817a0fd80b50b7c1de047418b2b38ce6233909d05ec18a072411f08d811e0bc8235047c11e05e42a7372828d089c2de08941a304c82a606842f306d8149062c1061c7413f0bc8a2904ac1a2062812a089813e052434b10c8881072c1ca06982350a9c75a0a942df32b81a1097c25e0b74237001839d011c886228804506ac38604440cb00883ee0be80060e282860b6850e0498d7a3b986f6138834a832840204592fa17f40bf03c8125004cd8e1a6834602f801241682ae03280b5020d7b208d81aa6024017005808101bc01601b40ef00580ed076c016076439f00592150e2c01654d43030058301004c016004438700584ad026c016026437b00585390ddc016262436f00583c10d6c0161c543470058d350cec0166e9432f00591590c5c01687542cf00582cd0bac0168a942e70059b610b6c01616242d300593d10a6c016467429700595910a4c016166427300594ed099c0163b2422b00586ad080c0161a941f7005936107bd70e0f583e5073c60214341bb0058ec506cca6a0ef41af1b7802d03ac8fa03a9ba105dc0160ee4167005896d053c01656b41430059e3d044c01656340cf005a36102ac016044408f27f8a1e09c405b005858d015c0160bf8c729109ca676a832e816808e36289fe0b982020fc8295011df1e0e44023005802201583ee0e4811204989be001811654d8d7a0994023005802201580aa2d7869a016804663a9ec601281ba3388cda017812e06c81ee6ea82921fa8185008c0160e48056) (ReplayFast.packedGroup 6 0x20c846e0018016045800e0fb8012327814e09982221ac811215e8a4e0e6808e09e85ba65885b607840130fb80160458126001829a0028832000846e2998d8e372803209a8012008869a0518346100815a2af80aa08185de006824208b8d5e34e8209006c8fa292a39a6d989ca01e8b1a0ab82aa6dba16a010a0de10740170fb8de204980060a6800a0be8c4a20c800211b85ee1738016044801203c81f5004c01200840173278092088400b001800a03380060a680021a683e2008400b001800a044801a0058115002c006053800a0e4833e0fb400b000802e045812600280f2059826a00188d6006811228f800e0bf832a11b8d6e0fb81da0a88dbe17a81368ce825d006c00e00a8381002c00605340030b6800200680be0598252001829a0dd803611b801e08d80da0508ffe049815214f86f67f78009007c01e0dd8006000814e19b804e43b900a00d801a035824a061839223280e62da87aa1be807e1bd400300780be0598002032823604e801a00889d2094837600d805e0618a3e048803e0398b6a016803a0fb405b3c08f0e75a8ff2123403f02f816600080ca08d800600680360dd805e061812211b836e00f8eae952977500fc0be0598002032823611b80060db801a00d837601781860488022274812629a811601686f623ea3a200f405b35e8059017c0060a6812635e80220cc867604586f6016e0da0fb404f313a37500dc0020be401f00082fa00d8392013830a02f8376059801a37083e60d980060a1814e1368d7e19b8236007805a049401f646801e30d8495016c01a37083e600182861368236053836629889d211b8186048805a017a21e5db405f1c880667e6405b0f9866e0d9846e001811606e939e1bd88fa8e89951013c01a00d8392274800211b8a660c2876a0d08dc227f8a120f9a3a202f83760d98166032828606182360c3812200fcb5e0b5403700d874e00c8006008814d00dc0060e283ee61a80a9006c01a0ef8002001814e0328211006c3be000800629682fa006838a10082860c2823e35f866e0eb82360588036045800e0bf8126271803e43a8e6a3988c36279a1aa4148b2e109403f0008e5a0be800e0bf88c6058846e72390660f983a608086e5006c0061008376313800239682fa0ef8d7e19b8e6a43a90ee4119c8e40290660f98036045800e0bf81260c19afa23d884208d8d262cb836209e831e0619f0a0e49f3e038801a07b40370008e5a0be802f37880172f18009000c37632a800600c828604983020088002005802e00d92e601d402f0018d2600b9c6e1bd4037001840208f8126271802223382866be90a642d9b5a3bea0061bd89ca3b486fa71b81fe09f80a20fb9de62538482045401708483ee0dd80320c0802227480160398a5202a84d617781c5007c13604e9b3e0c2401700c800611b803e07a400300c830200881260dd846e0018186000907e42090863de8f06411803608d801e10082520fb801600e89560b4403b03989d200182a200e803f177827100ec12228f880100dc00241f8f7a00c830200881260dd846e001805a00e81627a185a6288862601383ee08f803500ecc3641f9d6a06181260c2803e726896641f8f7a0018039016c00241f9d6a3de800600c81860c08022049837611b90da0c2803e3129c9a259803b0fb801600ddb0209c400300c8302008803630d8c4a0c290da00c8036312830a0c0828600e82120088caa01c82528c488fa272873201a800e74e8a4a000a4c23a0843d00ec00604980760dd403700180320618a3e0c0802204982860dd8caa00d90a63fa805a08d81aa048a2da3318cc20f98b2e0608306100825227480e67bd86e21ffa2761ee830a01d87323728a6a00e9d3a8c487060aa8d8216b8349016c0364298f6a00c830200183760178d26020805a10040830089db202181fe02a9c1a0fb405f00d90a275a800600c81860c0802229a8caa017830a00fa0a272681361ca8082016840201382522748a1a26a82e60bb405b09d8059020c3ee17381160208279017c0220589e866dc85a60ce808900dc0320c080220dd812635e8caa017803600f81627a19b72288804e6be88f60468d262cb83e6038808a784833a79e408b0da80732d783d1013c006013405f0c08126001837601c808201783a2292807701d86f5017ccaa0608b5e017408702a85de0fb407301c80832f08cc101fc00604980777f7827101cc30232a81263318b420f98b2e00c83760148dca008812600180aa7f786f62728a4a0a38d266be840209480e693080727bd892a0ba40730949db23ff9e1e12f403302f816500bcd2634b81160038a4e15e82a5007c30608d401b00c81b200380320169f0201c8af25c49bb286e9baa2728322019802e9598d4a026800202282b6025807600780c68e6801a159832e02188d60fc8236076864d01dc0660c8807203a9f026ea8af25c4803286e800e016809a10a802e959808a35282b6025800201d87321dc808602085022ee83f2029823a))))) (q (q (ReplayFast.packedGroup 4 0x185839200a81162d7812608486761c686f500ac006293828e065812634986f626d9d05007c02e189801a005801232a800a08d813a00182860538c4e0fb8dbe8a7838e43990ea43b81867369b5a411900a65b889a185839200a801e08698222d785ee293828e065861e0498d261bd906e35c89b63668a366e6891a2448ab608586d100ac39a2d780f5007c012001801e00b8626005814e002823600083ee36f838e061813a313a29e43b900a226839223290e6736996e1859b5a09a846e336812e0d388ca18580060a182e20978a2200a402f002806200b996a000402f005800611b800a20c81920538c4e000826a004823604e94f642e8a220fb81da0638dbe8a7838e43990ee0619cda6d6900a65b889a1858392232802b1c3802a16f401b2898a1e36c8a020058012002823604e800600686260538c4e6d5838e0fb90e643b8186736900a65b889a1f5839100ac6f61b889162648401007c00a018401b002800253d8061005c00a01880120008fc20028b5e60b8049004c46e20c801201b8c9e0999a49004c2fa0008d8e002823620c846e04984de0e48012064826a1a6905a42e8a1a063904e27483ad004c00a08d80020eb8062096884d002c00a0be8c4a) (ReplayFast.packedGroup 3 0xbd8166002805206e8c72007400b0fb801200182f6059800209d83ae006a2820e2829a76a8ea60078ef604982fa0a58c36175800a072401f006801e1a79e65007c69e00682ed002c00a08d401b0578235003c00e01540030008379005c00e0bf400b0348391000c0be059800209a800a001830a0a183020308d8e008869a0bea3121cc8f320d681261bd8c7a02a9d5a34e9b5a429a46e0f9821220b89d20398902011843679840130ae80a9002c46e0018832002823604e8012005801a00b862600780260538c4e0fb8dbe8a7838e43990ea43b81867369c22411900a65b889a)) (q (ReplayFast.packedGroup 2 0x2a801a04989b6000811619283ed000c3ee0048126000800a0be80aa001801a7569fde34e9b5a0dd90a6160a46e0f9400b005832a00340070028006100401b002800610080061bd80060a6800204980f205982520fb80121a783123bd400f3ab800d002c00a2d783060278002) (ReplayFast.packedGroup 0 0x0))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z476:=zu 9 0 [13,1,25] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z622:=zu 12 0 [13,14,44] (by decide)
  have Z628:=zu 12 0 [13,28,44] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z762:=zu 14 1 [12,10,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z830:=m.sepC 16 (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z897:=zu 17 0 [19,25,1] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1372:=zu 26 0 [24,30,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2336:=zu 45 0 [44,41,13] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2339:=zu 45 0 [44,61,13] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  intro h14 h16 h24 h48 h64 h70 h78 h88 h90 h92 h93 h112 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31968 := ⟨⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 38 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z1090 u93 93),(R (R (zp true [21,22,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1966,(R (R (zp false [6,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z1966,Z1966⟩,(zu 53 1 [55,61,37] (by decide))⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [7,47] [16] 0 0 (by decide)) u48 48) u112 112),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1314,(R (R (zp true [25,35,59] [] 0 0 (by decide)) u90 90) u124 124),Z1314,Z1314⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [17,29,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R (zl 55 1 [53,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨(R u14 Z466 14),(R (zp true [7,22,28] [] 0 0 (by decide)) u93 93),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u14 Z1536 14),(R (zp true [38,59,61] [] 0 0 (by decide)) u124 124),(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨bk109.2.1.1.1.1,(R (R (zp false [23,30,53] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zu 61 1 [60,63,57] (by decide))⟩,⟨⟨(R u16 Z782 16),(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1771,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),Z1771,Z1771⟩,bk49.2.1.1.1.2.1,(zb 13 0 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 44 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1121 u24 24),(zp true [21,35,41] [] 0 0 (by decide)),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2018,(R (R (zp false [9,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z2018,Z2018⟩,(zu 54 0 [55,62,38] (by decide))⟩,⟨⟨Z323,(R (R (zp true [14,47] [32] 0 1 (by decide)) u48 48) u112 112),Z323,Z323⟩,⟨(R Z1383 u28 28),(R (R (zp true [26,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk43.1.2.2.2.2.1,(R (R (zp false [18,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(zu 57 0 [49,41,25] (by decide))⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [11,14,35] [] 0 0 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1579,(R (R (R (zp false [5,23] [40] 1 0 (by decide)) u24 24) u70 70) u88 88),Z1579,Z1579⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R (R (zp false [23,53,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨Z906,(zp true [14,26,61] [] 0 0 (by decide)),Z906,Z906⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,(zu 51 0 [55,59,19] (by decide)),(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 55 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1163,(R (R (zp true [22,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z1163,Z1163⟩,⟨Z2048,(zp false [9,29,57] [] 0 0 (by decide)),Z2048,Z2048⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨Z346,(R (R (R (zp true [25,47] [32] 0 1 (by decide)) u48 48) u90 90) u112 112),Z346,Z346⟩,⟨(R u92 Z1447 92),(R (R (R (zp true [28,47,61] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [20,23,33] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,bk107.2.2.2.1.1⟩,⟨⟨(R u92 Z594 92),(R (R (zp true [11,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1605,(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),Z1605,Z1605⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zu 62 1 [63,58,30] (by decide))⟩,⟨⟨Z979,(R (R (R (zp true [14,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z979,Z979⟩,⟨Z1870,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),Z1870,Z1870⟩,bk49.2.2.1.1.2.2,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 61 0 (by decide)),Z176,Z176⟩,⟨(R Z1196 u88 88),(R (R (zp true [22,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2082,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),Z2082,Z2082⟩,(R (R (zl 55 0 [54,53,63,39,23] (by decide)) u24 24) u64 64)⟩,⟨⟨(R u16 Z371 16),(R (R (zp true [47,55] [16] 0 0 (by decide)) u48 48) u112 112),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1491,(R (R (zp true [35,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1491,Z1491⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp false [23,24,30] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,bk45.2.2.1.2.2.2⟩,⟨⟨(R u14 Z688 14),(zp true [14,19,26] [] 0 0 (by decide)),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u92 Z1658 92),(zp false [24,53] [40] 1 0 (by decide)),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(R (zl 63 1 [62,61,59,55,31] (by decide)) u124 124)⟩,⟨⟨Z1025,(zp true [19,26,62] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨bk45.1.2.1.1.1,(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,(m.sepC 53 (by decide)),(zb 33 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 38 5 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1095,(R (zp true [21,25,41] [] 0 0 (by decide)) u90 90),Z1095,Z1095⟩,⟨Z1970,(zp false [6,24,54] [] 0 0 (by decide)),Z1970,Z1970⟩,(zu 53 1 [49,61,21] (by decide))⟩,⟨⟨bk65.2.2.1.1.1,(zp true [11,19] [16] 1 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1324,(R (R (R (zp true [25,47,55] [] 0 0 (by decide)) u48 48) u90 90) u112 112),Z1324,Z1324⟩,⟨Z2176,(zp false [17,30,39] [] 0 0 (by decide)),Z2176,Z2176⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R u14 Z476 14),(R (R (R (zp true [7,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1560,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1560,Z1560⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp false [23,33,53] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zu 61 1 [60,57,29] (by decide))⟩,⟨⟨Z830,(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),Z830,Z830⟩,⟨Z1777,(R (R (zp false [3,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z1777,Z1777⟩,bk113.2.1.2.1.1,(zb 13 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(m.conC 10 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1139,(R (R (zp true [21,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1139,Z1139⟩,⟨Z2025,(R (R (zp false [9,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z2025,Z2025⟩,(zl 54 0 [55,52,50,62,22] (by decide))⟩,⟨⟨Z331,(R (zp true [21,25] [16] 1 0 (by decide)) u90 90),Z331,Z331⟩,⟨(R u92 Z1388 92),(R (R (R (zp true [26,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk43.1.2.2.2.1.1,(R (R (R (zp false [18,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124)⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,19,41] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1583,(R (R (zp false [5,63] [40] 1 0 (by decide)) u64 64) u70 70),Z1583,Z1583⟩,⟨(R (R Z2381 u78 78) u112 112),(zp false [24,29,30] [] 0 0 (by decide)),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩,⟨⟨(R Z931 u90 90),(R (R (R (zp true [14,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1849,(R (R (R (zp false [5,9,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1849,Z1849⟩,(zu 51 1 [50,55,35] (by decide)),(zb 21 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 55 4 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z1172 u24 24),(R (R (zp true [22,28,59] [] 0 0 (by decide)) u93 93) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2053,(zp false [9,30,54] [] 0 0 (by decide)),Z2053,Z2053⟩,(zl 54 1 [55,52,50,62,38] (by decide))⟩,⟨⟨Z350,(R (R (zp true [26,47] [32] 0 1 (by decide)) u48 48) u112 112),Z350,Z350⟩,⟨(R (R u92 (R Z1463 u90 90) 92) u124 124),(R (R (zp true [31,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R u92 (R Z1463 u90 90) 92) u124 124),(R (R u92 (R Z1463 u90 90) 92) u124 124)⟩,⟨bk107.2.1.1.1.2.2,(R (R (R (zp false [20,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R u92 Z611 92),(R (R (zp true [11,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1615,(R (zp false [18,63] [40] 1 0 (by decide)) u64 64),Z1615,Z1615⟩,⟨bk113.1.1.2.1.2.1,(zp false [29,30,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨Z985,(R (R (zp true [19,21,47] [] 0 0 (by decide)) u48 48) u112 112),Z985,Z985⟩,⟨Z1879,(R (R (R (zp false [5,23,29] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1879,Z1879⟩,bk49.2.1.2.2.2.1,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨Z180,(zb 61 3 (by decide)),Z180,Z180⟩,⟨Z1254,(R (R (R (zp true [25,26,47] [] 0 0 (by decide)) u48 48) u90 90) u112 112),Z1254,Z1254⟩,⟨Z2091,(R (R (zp false [17,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z2091,Z2091⟩,(zu 55 1 [54,53,63] (by decide))⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R (R (zp true [47,59] [16] 0 0 (by decide)) u48 48) u112 112) u124 124),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u14 Z1522 14),(R (R (zp true [37,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [23,24,54] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,bk109.2.2.2.1.1⟩,⟨⟨Z750,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z750,Z750⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [29,57] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 0 4 (by decide))⟩,⟨⟨(R u92 Z1035 92),(R (R (zp true [19,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u70 70),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(zu 53 0 [61,37,21] (by decide)),(zb 35 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 41 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1103,(R (R (zp true [21,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z1103,Z1103⟩,⟨(R Z1992 u70 70),(zp false [6,53,54] [] 0 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,(zl 53 1 [52,55,49,61,21] (by decide))⟩,⟨⟨(R u14 Z262 14),(R (R (zp true [11,47] [32] 0 0 (by decide)) u48 48) u112 112),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1328 u28 28),(R (R (zp true [25,55,59] [] 0 0 (by decide)) u90 90) u124 124),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2196,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),Z2196,Z2196⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z500,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z500,Z500⟩,⟨(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R (zp true [47,55,62] [] 0 0 (by decide)) u48 48) u112 112),(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R (R Z1570 u78 78) u90 90) u93 93)⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [23,39,54] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zu 61 1 [63,57,29] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [14,25,62] [] 0 0 (by decide)) u90 90),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1781,(R (R (zp false [3,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z1781,Z1781⟩,bk113.2.1.1.2.2.2,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 51 4 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R (zp true [21,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2034,(R (R (R (zp false [9,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2034,Z2034⟩,(zu 54 1 [55,50,62] (by decide))⟩,⟨⟨Z335,(R (R (zp true [21,47] [16] 1 0 (by decide)) u48 48) u112 112),Z335,Z335⟩,⟨(R u92 Z1392 92),(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk43.1.2.1.2.2.2,(zp false [18,29,30] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R (zl 57 1 [56,61,49,41,25] (by decide)) u90 90)⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [11,22,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1587,(zp false [9,57] [40] 0 0 (by decide)),Z1587,Z1587⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [24,29,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩,⟨⟨Z936,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z936,Z936⟩,⟨Z1858,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),Z1858,Z1858⟩,(zu 51 1 [49,55,19] (by decide)),(zb 22 3 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 59 0 (by decide)),Z141,Z141⟩,⟨Z1188,(R (R (zp true [22,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1188,Z1188⟩,⟨Z2061,(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),Z2061,Z2061⟩,(zl 54 1 [55,50,62,38,22] (by decide))⟩,⟨⟨Z354,(R (R (zp true [31,47] [32] 0 1 (by decide)) u48 48) u112 112),Z354,Z354⟩,⟨Z1468,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1468,Z1468⟩,⟨bk107.1.2.1.2.2.1,(zp false [20,29,30] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R (R (zl 59 0 [58,57,63,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(zp true [11,41,62] [] 0 0 (by decide)),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R Z1619 u93 93),(R (R (zp false [23,30] [40] 1 0 (by decide)) u24 24) u88 88),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨bk113.1.1.2.2.2.1,(zp false [29,33,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨Z992,(R (R (zp true [19,22,47] [] 0 0 (by decide)) u48 48) u112 112),Z992,Z992⟩,⟨Z1884,(R (R (R (zp false [5,23,51] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1884,Z1884⟩,bk113.2.2.1.1.2.1,(zb 28 5 (by decide))⟩⟩,⟨⟨⟨Z186,(m.conC 6 (by decide)),Z186,Z186⟩,⟨Z1267,(R (R (R (R (zp true [25,28,47] [] 0 0 (by decide)) u48 48) u90 90) u93 93) u112 112),Z1267,Z1267⟩,⟨(R Z2099 u112 112),(R (R (zp false [17,23,57] [] 0 0 (by decide)) u24 24) u88 88),(R Z2099 u112 112),(R Z2099 u112 112)⟩,(zu 55 1 [54,63,39] (by decide))⟩,⟨⟨Z429,(R (R (zp true [47,61] [16] 1 0 (by decide)) u48 48) u112 112),Z429,Z429⟩,⟨Z1526,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1526,Z1526⟩,⟨bk45.1.2.2.1.1,(R (R (zp false [23,29,33] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(m.sepC 61 (by decide))⟩,⟨⟨(R Z772 u80 80),(zp true [14,21,62] [] 0 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1731,(zp false [30,57] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨bk113.1.2.2.2.1,(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 3 0 (by decide))⟩,⟨⟨Z1056,(R (R (zp true [19,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1056,Z1056⟩,⟨Z1943,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u70 70),Z1943,Z1943⟩,(zl 53 0 [52,49,61,37,21] (by decide)),(zb 35 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 42 2 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1113,(R (R (R (zp true [21,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1113,Z1113⟩,⟨Z1996,(zp false [9,17,29] [] 0 0 (by decide)),Z1996,Z1996⟩,(zl 53 1 [55,49,61,37,21] (by decide))⟩,⟨⟨Z270,(zp true [14,31] [32] 0 1 (by decide)),Z270,Z270⟩,⟨Z1371,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z1371,Z1371⟩,⟨Z2203,(zp false [18,20,30] [] 0 0 (by decide)),Z2203,Z2203⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R (zp true [7,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1575,(R (zp true [55,59,61] [] 0 0 (by decide)) u124 124),Z1575,Z1575⟩,⟨bk45.2.1.2.2.2.1,(R (R (zp false [23,51,57] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zu 61 1 [57,53,45] (by decide))⟩,⟨⟨Z883,(zp true [14,26,38] [] 0 0 (by decide)),Z883,Z883⟩,⟨bk107.1.1.2.1.2.2,(R (R (R (zp false [3,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,(zu 51 0 [50,55,59] (by decide)),(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 53 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1159,(R (R (zp true [22,25,28] [] 0 0 (by decide)) u90 90) u93 93),Z1159,Z1159⟩,⟨Z2043,(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),Z2043,Z2043⟩,(zu 54 1 [55,62,22] (by decide))⟩,⟨⟨Z342,(R (R (zp true [22,47] [32] 0 1 (by decide)) u48 48) u112 112),Z342,Z342⟩,⟨Z1398,(R (R (R (zp true [28,38,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1398,Z1398⟩,⟨bk107.1.2.2.2.2.1,(zp false [18,39,51] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk43.2.2.2.2.1.2⟩,⟨⟨Z559,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z559,Z559⟩,⟨Z1591,(R (R (zp false [17,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1591,Z1591⟩,⟨(R u49 Z2505 49),(zp false [24,30,54] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zu 62 1 [63,60,58] (by decide))⟩,⟨⟨Z959,(R (R (zp true [14,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z959,Z959⟩,⟨Z1864,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),Z1864,Z1864⟩,(R (zl 51 1 [50,49,55,59,19] (by decide)) u124 124),(zb 25 4 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 59 3 (by decide)),Z164,Z164⟩,⟨Z1192,(R (R (zp true [22,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1192,Z1192⟩,⟨Z2076,(R (R (zp false [17,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z2076,Z2076⟩,(zu 55 0 [54,53,39] (by decide))⟩,⟨⟨Z360,(R (R (zp true [41,47] [16] 0 0 (by decide)) u48 48) u112 112),Z360,Z360⟩,⟨Z1487,(R (zp true [31,59,61] [] 0 0 (by decide)) u124 124),Z1487,Z1487⟩,⟨bk43.2.1.2.1.2.1,(zp false [20,30,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (zp true [11,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1624 u93 93),(R (R (zp false [23,53] [46] 0 1 (by decide)) u24 24) u88 88),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨Z2522,(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),Z2522,Z2522⟩,(zu 63 1 [62,61,31] (by decide))⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R (zp true [19,25,55] [] 0 0 (by decide)) u90 90),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1888,(R (R (R (R (zp false [5,23,63] [] 0 0 (by decide)) u24 24) u64 64) u70 70) u88 88),Z1888,Z1888⟩,bk113.2.2.1.2.2.1,(zb 31 2 (by decide))⟩⟩,⟨⟨⟨Z191,(zb 62 4 (by decide)),Z191,Z191⟩,⟨(R Z1304 u90 90),(R (R (zp true [25,31,59] [] 0 0 (by decide)) u90 90) u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,(R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88)⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u48 48) u112 112),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u14 Z1531 14),(R (R (zp true [38,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u45 Z2312 45),(R (R (zp false [23,29,54] [] 0 0 (by decide)) u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64)⟩,⟨⟨Z776,(zp true [14,22,31] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1755,(R (zp false [53,63] [40] 0 0 (by decide)) u64 64),Z1755,Z1755⟩,bk113.1.2.1.2.1,(zb 8 1 (by decide))⟩,⟨⟨Z1072,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1072,Z1072⟩,⟨Z1959,(R (R (zp false [5,54,63] [] 0 0 (by decide)) u64 64) u70 70),Z1959,Z1959⟩,(zu 53 1 [52,61,21] (by decide)),(zb 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 38 2 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1091,(R (R (zp true [21,25,28] [] 0 0 (by decide)) u90 90) u93 93),Z1091,Z1091⟩,⟨Z1967,(R (R (zp false [6,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z1967,Z1967⟩,(zu 53 1 [55,61,21] (by decide))⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [7,47] [16] 1 0 (by decide)) u48 48) u112 112),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1315,(R (R (R (zp true [25,37,47] [] 0 0 (by decide)) u48 48) u90 90) u112 112),Z1315,Z1315⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [17,29,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk49.2.2.2.1.1⟩,⟨⟨(R u14 Z471 14),(R (R (zp true [7,22,47] [] 0 0 (by decide)) u48 48) u112 112),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1537,(zp true [38,61,62] [] 0 0 (by decide)),Z1537,Z1537⟩,⟨bk109.1.2.2.1.2,(R (R (zp false [23,30,54] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zu 61 1 [60,63,53] (by decide))⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R (R (zp true [14,25,28] [] 0 0 (by decide)) u90 90) u93 93),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1772,(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u70 70),Z1772,Z1772⟩,bk113.2.1.2.1.2.2,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 44 2 (by decide)),Z35,Z35⟩,⟨Z1126,(R (R (zp true [21,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1126,Z1126⟩,⟨Z2020,(zp false [9,20,24] [] 0 0 (by decide)),Z2020,Z2020⟩,(zu 54 0 [55,62,22] (by decide))⟩,⟨⟨Z328,(zp true [19,31] [16] 1 0 (by decide)),Z328,Z328⟩,⟨(R Z1384 u28 28),(R (R (zp true [26,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk43.1.2.2.2.2.2,(R (R (zp false [18,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [11,14,41] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1580,(R (R (R (zp false [5,23] [46] 0 1 (by decide)) u24 24) u70 70) u88 88),Z1580,Z1580⟩,⟨bk109.2.1.2.2.1,(R (R (zp false [23,54,57] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zl 61 1 [60,63,57,53,29] (by decide))⟩,⟨⟨Z921,(zp true [14,26,62] [] 0 0 (by decide)),Z921,Z921⟩,⟨bk107.1.2.1.1.1,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,(zu 51 0 [55,35,19] (by decide)),(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 55 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1164,(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),Z1164,Z1164⟩,⟨Z2049,(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),Z2049,Z2049⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨Z347,(R (R (zp true [26,47] [16] 0 0 (by decide)) u48 48) u112 112),Z347,Z347⟩,⟨(R u92 Z1456 92),(R (R (R (zp true [28,47,62] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [20,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R u92 Z599 92),(R (R (zp true [11,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1606,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),Z1606,Z1606⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [24,53,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨Z980,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z980,Z980⟩,⟨Z1875,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z1875,Z1875⟩,bk49.2.2.1.1.1,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨Z177,(zb 61 1 (by decide)),Z177,Z177⟩,⟨(R Z1197 u88 88),(R (zp true [22,59,61] [] 0 0 (by decide)) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2085,(R (R (zp false [17,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z2085,Z2085⟩,(R (R (zl 55 0 [54,51,63,39,23] (by decide)) u24 24) u64 64)⟩,⟨⟨Z386,(R (R (zp true [47,55] [16] 1 0 (by decide)) u48 48) u112 112),Z386,Z386⟩,⟨Z1519,(R (R (R (zp true [35,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1519,Z1519⟩,⟨bk43.2.2.1.1.1,(R (R (zp false [23,24,39] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,bk45.2.2.1.2.2.1⟩,⟨⟨(R u14 Z696 14),(R (zp true [14,19,28] [] 0 0 (by decide)) u93 93),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨(R u92 Z1664 92),(R (zp false [24,63] [40] 1 0 (by decide)) u64 64),(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(R (R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112) u124 124)⟩,⟨⟨(R u92 Z1029 92),(R (zp true [19,28,35] [] 0 0 (by decide)) u93 93),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨bk109.1.1.2.1.1,(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(zu 53 0 [55,61,37] (by decide)),(zb 33 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 41 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1100,(R (R (R (zp true [21,25,47] [] 0 0 (by decide)) u48 48) u90 90) u112 112),Z1100,Z1100⟩,⟨Z1981,(zp false [6,29,54] [] 0 0 (by decide)),Z1981,Z1981⟩,(zu 53 1 [49,37,21] (by decide))⟩,⟨⟨(R Z244 u70 70),(R (zp true [11,25] [16] 1 0 (by decide)) u90 90),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1325,(R (R (R (R (zp true [25,47,59] [] 0 0 (by decide)) u48 48) u90 90) u112 112) u124 124),Z1325,Z1325⟩,⟨Z2177,(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),Z2177,Z2177⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R u14 Z477 14),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (zp true [41,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93)⟩,⟨bk109.1.2.2.1.1,(R (R (R (zp false [23,33,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zu 61 1 [60,53,29] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (R (zp true [14,25,47] [] 0 0 (by decide)) u48 48) u90 90) u112 112),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1778,(R (R (zp false [3,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z1778,Z1778⟩,bk113.2.1.1.2.2.1,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 48 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R (zp true [21,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2028,(R (R (zp false [9,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z2028,Z2028⟩,(zu 54 1 [55,52,62] (by decide))⟩,⟨⟨Z332,(zp true [21,26] [16] 1 0 (by decide)),Z332,Z332⟩,⟨(R u92 Z1389 92),(R (R (zp true [26,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk43.1.2.2.1.2.1,(zp false [18,24,29] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R (R (zl 57 1 [56,59,61,49,25] (by decide)) u90 90) u124 124)⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1584,(zp false [9,17] [40] 1 0 (by decide)),Z1584,Z1584⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [24,29,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨⟨Z932,(R (R (zp true [14,28,59] [] 0 0 (by decide)) u93 93) u124 124),Z932,Z932⟩,⟨Z1850,(R (R (zp false [5,9,63] [] 0 0 (by decide)) u64 64) u70 70),Z1850,Z1850⟩,(zu 51 1 [50,55,19] (by decide)),(zb 21 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 56 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z1173 u24 24),(R (zp true [22,28,62] [] 0 0 (by decide)) u93 93),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2055,(zp false [9,30,57] [] 0 0 (by decide)),Z2055,Z2055⟩,(zl 54 1 [55,52,50,62,22] (by decide))⟩,⟨⟨Z351,(R (R (R (zp true [28,47] [16] 1 0 (by decide)) u48 48) u93 93) u112 112),Z351,Z351⟩,⟨(R (R u92 Z1464 92) u124 124),(R (R (zp true [31,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨bk107.2.1.1.2.1.1,(zp false [20,24,29] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [11,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1616,(R (R (zp false [20,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1616,Z1616⟩,⟨bk113.1.1.2.1.1,(zp false [29,30,54] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨Z986,(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),Z986,Z986⟩,⟨Z1880,(R (R (R (zp false [5,23,30] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1880,Z1880⟩,bk49.2.1.2.2.1,(zb 28 2 (by decide))⟩⟩,⟨⟨⟨Z182,(zb 61 4 (by decide)),Z182,Z182⟩,⟨Z1255,(R (zp true [25,26,55] [] 0 0 (by decide)) u90 90),Z1255,Z1255⟩,⟨Z2094,(R (R (zp false [17,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z2094,Z2094⟩,(zu 55 1 [54,53,39] (by decide))⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R (zp true [47,59] [16] 1 0 (by decide)) u48 48) u112 112) u124 124),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1523,(R (R (zp true [37,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1523,Z1523⟩,⟨bk45.1.2.2.2.1,(R (R (zp false [23,24,57] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨Z762,(zp true [14,19,62] [] 0 0 (by decide)),Z762,Z762⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(m.conC 5 (by decide))⟩,⟨⟨(R Z1038 u88 88),(zp true [19,31,55] [] 0 0 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [5,30,33] [] 0 0 (by decide)) u70 70),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(zl 53 0 [52,55,49,61,21] (by decide)),(zb 35 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 41 4 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1104,(zp true [21,26,62] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨(R Z1993 u70 70),(R (zp false [6,54,63] [] 0 0 (by decide)) u64 64),(R Z1993 u70 70),(R Z1993 u70 70)⟩,(zl 53 1 [52,55,49,37,21] (by decide))⟩,⟨⟨Z263,(R (R (zp true [11,47] [32] 0 1 (by decide)) u48 48) u112 112),Z263,Z263⟩,⟨(R Z1330 u28 28),(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2197,(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),Z2197,Z2197⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R (zp true [7,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1572,(R (R (R (zp true [47,59,61] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1572,Z1572⟩,⟨bk109.2.1.2.1.1,(R (R (R (zp false [23,39,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zu 61 1 [63,53,45] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1782,(R (R (zp false [3,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z1782,Z1782⟩,bk113.2.1.1.1.2.1,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 51 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R Z1146 u70 70),(R (R (zp true [21,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2035,(zp false [9,24,29] [] 0 0 (by decide)),Z2035,Z2035⟩,(zu 54 1 [55,50,38] (by decide))⟩,⟨⟨Z336,(R (R (zp true [21,47] [32] 0 1 (by decide)) u48 48) u112 112),Z336,Z336⟩,⟨(R u92 Z1393 92),(R (R (R (zp true [28,35,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk43.1.2.1.2.2.1,(zp false [18,29,51] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R (R (zl 57 1 [59,61,49,41,25] (by decide)) u90 90) u124 124)⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (R (zp true [11,25,47] [] 0 0 (by decide)) u48 48) u90 90) u112 112),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1588,(zp false [9,57] [40] 1 0 (by decide)),Z1588,Z1588⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩,⟨⟨Z941,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z941,Z941⟩,⟨Z1859,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),Z1859,Z1859⟩,(zu 51 1 [49,35,19] (by decide)),(zb 25 0 (by decide))⟩⟩,⟨⟨⟨Z151,(zb 59 1 (by decide)),Z151,Z151⟩,⟨Z1189,(R (R (zp true [22,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1189,Z1189⟩,⟨Z2062,(R (zp false [9,54,63] [] 0 0 (by decide)) u64 64),Z2062,Z2062⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨(R u16 Z355 16),(R (R (zp true [35,47] [32] 0 1 (by decide)) u48 48) u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1471,(R (R (R (zp true [31,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1471,Z1471⟩,⟨bk107.2.1.1.2.1.2,(zp false [20,29,53] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u48 48) u112 112),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1620 u93 93),(R (R (zp false [23,30] [46] 0 1 (by decide)) u24 24) u88 88),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨bk113.1.2.1.1.2.2,(zp false [29,33,51] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨Z993,(zp true [19,22,62] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1885,(R (R (R (zp false [5,23,53] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1885,Z1885⟩,bk113.2.2.1.1.1,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨Z187,(zb 62 1 (by decide)),Z187,Z187⟩,⟨Z1296,(R (R (R (zp true [25,28,59] [] 0 0 (by decide)) u90 90) u93 93) u124 124),Z1296,Z1296⟩,⟨(R Z2100 u112 112),(R (R (R (zp false [17,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),(R Z2100 u112 112),(R Z2100 u112 112)⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [47,61] [32] 0 1 (by decide)) u48 48) u112 112),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u14 Z1527 14),(R (R (zp true [37,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨bk45.1.2.2.1.2.1,(R (R (zp false [23,29,39] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨(R Z773 u80 80),(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1742,(R (zp false [30,63] [40] 1 0 (by decide)) u64 64),Z1742,Z1742⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [54,57,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 3 4 (by decide))⟩,⟨⟨Z1065,(R (R (zp true [19,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1065,Z1065⟩,⟨Z1953,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u70 70),Z1953,Z1953⟩,(zl 53 0 [55,49,61,37,21] (by decide)),(zb 37 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 42 3 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1114,(R (R (zp true [21,28,59] [] 0 0 (by decide)) u93 93) u124 124),Z1114,Z1114⟩,⟨Z1999,(zp false [9,17,51] [] 0 0 (by decide)),Z1999,Z1999⟩,(m.sepC 54 (by decide))⟩,⟨⟨Z300,(R (R (zp true [14,47] [16] 0 0 (by decide)) u48 48) u112 112),Z300,Z300⟩,⟨Z1372,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1372,Z1372⟩,⟨Z2204,(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),Z2204,Z2204⟩,(zu 57 0 [59,49,25] (by decide))⟩,⟨⟨(R (R Z511 u78 78) u90 90),(zp true [11,14,19] [] 0 0 (by decide)),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1576,(R (R (zp false [3,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1576,Z1576⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (R (zp false [23,51,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(zu 61 1 [57,53,29] (by decide))⟩,⟨⟨Z894,(R (R (zp true [14,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z894,Z894⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [3,24,63] [] 0 0 (by decide)) u64 64),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,(zu 51 0 [50,59,35] (by decide)),(zb 18 1 (by decide))⟩⟩,⟨⟨⟨(R Z87 u70 70),(m.conC 3 (by decide)),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1160,(R (R (R (zp true [22,25,47] [] 0 0 (by decide)) u48 48) u90 90) u112 112),Z1160,Z1160⟩,⟨Z2044,(zp false [9,29,30] [] 0 0 (by decide)),Z2044,Z2044⟩,(zu 54 1 [55,38,22] (by decide))⟩,⟨⟨Z343,(R (R (R (zp true [25,47] [16] 0 0 (by decide)) u48 48) u90 90) u112 112),Z343,Z343⟩,⟨Z1412,(R (R (R (zp true [28,41,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1412,Z1412⟩,⟨bk107.1.2.2.2.2.2,(R (R (zp false [20,23,24] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,bk43.2.2.2.1.2.2⟩,⟨⟨Z565,(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),Z565,Z565⟩,⟨Z1592,(R (R (zp false [17,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1592,Z1592⟩,⟨bk113.1.1.1.2.1,(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨Z967,(R (R (zp true [14,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z967,Z967⟩,⟨Z1866,(R (R (zp false [5,18,63] [] 0 0 (by decide)) u64 64) u70 70),Z1866,Z1866⟩,(R (zl 51 1 [50,49,59,35,19] (by decide)) u124 124),(zb 25 5 (by decide))⟩⟩,⟨⟨⟨Z172,(zb 59 4 (by decide)),Z172,Z172⟩,⟨Z1193,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1193,Z1193⟩,⟨Z2078,(zp false [17,20,24] [] 0 0 (by decide)),Z2078,Z2078⟩,(zu 55 0 [54,51,39] (by decide))⟩,⟨⟨(R u16 Z364 16),(R (R (zp true [41,47] [16] 1 0 (by decide)) u48 48) u112 112),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1488,(R (R (zp true [35,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1488,Z1488⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,bk45.2.2.2.2.1.1⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(zp true [11,55,61] [] 0 0 (by decide)),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1625,(R (R (R (zp false [23,63] [40] 1 0 (by decide)) u24 24) u64 64) u88 88),Z1625,Z1625⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [29,57,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zu 63 1 [62,55,31] (by decide))⟩,⟨⟨(R u92 Z1017 92),(R (R (zp true [19,25,59] [] 0 0 (by decide)) u90 90) u124 124),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1889,(R (zp false [5,24,29] [] 0 0 (by decide)) u70 70),Z1889,Z1889⟩,bk113.2.1.2.2.2.2,(zb 31 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.1.2.2,(zb 62 5 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R (R Z1305 u90 90) u93 93),(R (zp true [25,31,61] [] 0 0 (by decide)) u90 90),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [17,29,30] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,(R (zl 55 1 [54,53,51,39,23] (by decide)) u88 88)⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [7,14,47] [] 0 0 (by decide)) u48 48) u112 112),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1532,(R (R (R (zp true [38,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1532,Z1532⟩,⟨bk109.1.2.2.2.2.2,(R (R (zp false [23,29,57] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64)⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R (R (zp true [14,22,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1756,(R (zp false [54,63] [40] 0 0 (by decide)) u64 64),Z1756,Z1756⟩,(zl 49 1 [51,53,57,33,17] (by decide)),(zb 11 2 (by decide))⟩,⟨⟨Z1078,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1078,Z1078⟩,⟨Z1962,(R (R (zp false [5,57,63] [] 0 0 (by decide)) u64 64) u70 70),Z1962,Z1962⟩,(zu 53 1 [52,37,21] (by decide)),(zb 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 38 3 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z1093 u93 93),(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1968,(R (R (R (zp false [6,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z1968,Z1968⟩,(zu 53 1 [55,37,21] (by decide))⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [7,47] [32] 0 0 (by decide)) u48 48) u112 112),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1316,(R (R (R (zp true [25,38,47] [] 0 0 (by decide)) u48 48) u90 90) u112 112),Z1316,Z1316⟩,⟨Z2155,(zp false [17,29,57] [] 0 0 (by decide)),Z2155,Z2155⟩,(zl 56 0 [57,58,60,40,24] (by decide))⟩,⟨⟨(R u14 Z472 14),(R (R (R (zp true [7,25,47] [] 0 0 (by decide)) u48 48) u90 90) u112 112),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u14 Z1538 14),(R (R (zp true [41,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨bk109.2.1.1.2.1,(R (R (zp false [23,30,57] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zu 61 1 [60,63,29] (by decide))⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1774,(R (R (zp false [3,6,23] [] 0 0 (by decide)) u24 24) u88 88),Z1774,Z1774⟩,bk113.2.1.2.2.1,(zb 13 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 44 4 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1128,(zp true [21,35,55] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z2021,(zp false [9,20,57] [] 0 0 (by decide)),Z2021,Z2021⟩,(zu 54 0 [55,38,22] (by decide))⟩,⟨⟨Z329,(R (R (zp true [19,47] [16] 1 0 (by decide)) u48 48) u112 112),Z329,Z329⟩,⟨(R Z1385 u28 28),(R (R (zp true [26,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp false [18,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.2,(R (R (zp true [11,14,47] [] 0 0 (by decide)) u48 48) u112 112),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1581,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),Z1581,Z1581⟩,⟨bk109.2.1.2.2.2.1,(R (R (R (zp false [23,54,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨⟨Z928,(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),Z928,Z928⟩,⟨Z1833,(zp false [3,39,51] [] 0 0 (by decide)),Z1833,Z1833⟩,(zu 51 0 [59,35,19] (by decide)),(zb 20 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 55 3 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1167,(R (zp true [22,28,31] [] 0 0 (by decide)) u93 93),Z1167,Z1167⟩,⟨Z2050,(zp false [9,30,39] [] 0 0 (by decide)),Z2050,Z2050⟩,(zu 54 1 [50,38,22] (by decide))⟩,⟨⟨Z348,(R (R (zp true [26,47] [16] 1 0 (by decide)) u48 48) u112 112),Z348,Z348⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u124 124),(R (R (zp true [31,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R u92 (R Z1461 u90 90) 92) u124 124),(R (R u92 (R Z1461 u90 90) 92) u124 124)⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [20,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R u92 Z605 92),(zp true [11,37,55] [] 0 0 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1607,(R (R (zp false [18,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1607,Z1607⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zu 62 1 [60,58,54] (by decide))⟩,⟨⟨Z983,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z983,Z983⟩,⟨Z1876,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),Z1876,Z1876⟩,bk49.2.1.2.2.2.2,(zb 26 5 (by decide))⟩⟩,⟨⟨⟨Z178,(m.conC 7 (by decide)),Z178,Z178⟩,⟨(R Z1198 u88 88),(zp true [22,61,62] [] 0 0 (by decide)),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2087,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z2087,Z2087⟩,(R (R (zl 55 0 [53,51,63,39,23] (by decide)) u24 24) u64 64)⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (zp true [47,55] [32] 0 0 (by decide)) u48 48) u112 112),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1520,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1520,Z1520⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [23,24,51] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,bk109.2.2.2.1.2.2⟩,⟨⟨Z724,(zp true [14,19,31] [] 0 0 (by decide)),Z724,Z724⟩,⟨(R (R Z1675 u80 80) u88 88),(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [30,57,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(R (R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112) u124 124)⟩,⟨⟨(R u92 Z1030 92),(R (R (R (zp true [19,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨bk109.1.1.2.2.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(zu 53 0 [55,61,21] (by decide)),(zb 33 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 41 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1101,(R (R (zp true [21,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1101,Z1101⟩,⟨Z1990,(R (zp false [6,29,63] [] 0 0 (by decide)) u64 64),Z1990,Z1990⟩,(zu 53 1 [61,37,21] (by decide))⟩,⟨⟨(R u14 Z256 14),(R (R (zp true [11,47] [16] 0 0 (by decide)) u48 48) u112 112),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1326,(R (R (R (zp true [25,47,61] [] 0 0 (by decide)) u48 48) u90 90) u112 112),Z1326,Z1326⟩,⟨Z2178,(zp false [17,39,51] [] 0 0 (by decide)),Z2178,Z2178⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R u14 Z478 14),(R (R (zp true [7,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R (R Z1568 u78 78) u90 90) u93 93),(R (R (R (zp true [47,55,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),(R (R (R Z1568 u78 78) u90 90) u93 93),(R (R (R Z1568 u78 78) u90 90) u93 93)⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [23,39,51] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [14,25,55] [] 0 0 (by decide)) u90 90),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1779,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z1779,Z1779⟩,bk113.2.1.1.2.1,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 48 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z1143 u88 88),(R (R (zp true [21,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2029,(R (R (zp false [9,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z2029,Z2029⟩,(zu 54 1 [55,52,38] (by decide))⟩,⟨⟨Z333,(R (zp true [21,28] [16] 1 0 (by decide)) u93 93),Z333,Z333⟩,⟨(R u92 Z1390 92),(R (R (zp true [26,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk43.1.2.2.1.2.2,(zp false [18,24,30] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,(R (R (zl 57 1 [56,59,61,41,25] (by decide)) u90 90) u124 124)⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [11,21,37] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1585,(zp false [9,33] [40] 1 0 (by decide)),Z1585,Z1585⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [24,29,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R Z933 u90 90),(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1853,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),Z1853,Z1853⟩,(zu 51 1 [50,35,19] (by decide)),(zb 21 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 57 3 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1186,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1186,Z1186⟩,⟨Z2056,(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),Z2056,Z2056⟩,(zl 54 1 [55,52,50,38,22] (by decide))⟩,⟨⟨Z352,(R (R (R (zp true [28,47] [32] 0 1 (by decide)) u48 48) u93 93) u112 112),Z352,Z352⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (R u92 (R Z1465 u90 90) 92) u124 124)⟩,⟨bk107.2.1.1.1.2.1,(zp false [20,24,53] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩,⟨⟨Z618,(zp true [11,41,55] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1617,(R (R (zp false [23,29] [40] 1 0 (by decide)) u24 24) u88 88),Z1617,Z1617⟩,⟨bk113.1.2.1.1.1,(zp false [29,30,57] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨Z988,(zp true [19,22,26] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1882,(R (R (R (zp false [5,23,33] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1882,Z1882⟩,bk113.2.2.1.2.1,(zb 28 3 (by decide))⟩⟩,⟨⟨⟨Z184,(zb 61 5 (by decide)),Z184,Z184⟩,⟨Z1258,(R (zp true [25,26,62] [] 0 0 (by decide)) u90 90),Z1258,Z1258⟩,⟨(R Z2096 u112 112),(R (R (zp false [17,23,53] [] 0 0 (by decide)) u24 24) u88 88),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(zu 55 1 [54,51,63] (by decide))⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (R (zp true [47,59] [32] 0 0 (by decide)) u48 48) u112 112) u124 124),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1524,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1524,Z1524⟩,⟨bk45.2.1.1.1.1,(R (R (R (zp false [23,24,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,bk109.2.2.2.2.2.1⟩,⟨⟨Z764,(R (zp true [14,21,28] [] 0 0 (by decide)) u93 93),Z764,Z764⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [30,53] [40] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(m.conC 10 (by decide))⟩,⟨⟨Z1042,(R (R (zp true [19,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1042,Z1042⟩,⟨bk109.1.2.1.1.1,(R (zp false [5,30,57] [] 0 0 (by decide)) u70 70),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,(zl 53 0 [52,55,49,37,21] (by decide)),(zb 35 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 41 5 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1105,(R (zp true [21,28,35] [] 0 0 (by decide)) u93 93),Z1105,Z1105⟩,⟨(R Z1994 u70 70),(R (R (zp false [9,17,23] [] 0 0 (by decide)) u24 24) u88 88),(R Z1994 u70 70),(R Z1994 u70 70)⟩,(zl 53 1 [52,55,61,37,21] (by decide))⟩,⟨⟨(R u14 Z265 14),(zp true [14,19] [16] 1 0 (by decide)),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R Z1333 u28 28),(R (R (R (zp true [26,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2201,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),Z2201,Z2201⟩,(zu 57 0 [56,59,25] (by decide))⟩,⟨⟨(R Z507 u78 78),(R (R (R (zp true [7,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1573,(R (R (R (zp true [47,59,62] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1573,Z1573⟩,⟨(R u109 Z2328 109),(R (R (zp false [23,51,53] [] 0 0 (by decide)) u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zu 61 1 [63,53,29] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [14,26,31] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1784,(R (R (zp false [3,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z1784,Z1784⟩,(zl 50 1 [51,54,58,34,18] (by decide)),(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 53 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R (R Z1147 u70 70) u88 88),(R (zp true [21,55,59] [] 0 0 (by decide)) u124 124),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2038,(zp false [9,24,30] [] 0 0 (by decide)),Z2038,Z2038⟩,(zu 54 1 [55,50,22] (by decide))⟩,⟨⟨Z340,(zp true [21,61] [32] 0 1 (by decide)),Z340,Z340⟩,⟨(R u92 Z1394 92),(R (zp true [28,35,55] [] 0 0 (by decide)) u93 93),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(m.sepC 58 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,26,41] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1589,(zp false [9,57] [46] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [24,30,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩,⟨⟨Z953,(zp true [14,31,62] [] 0 0 (by decide)),Z953,Z953⟩,⟨Z1861,(R (R (zp false [5,17,63] [] 0 0 (by decide)) u64 64) u70 70),Z1861,Z1861⟩,(zu 51 1 [55,35,19] (by decide)),(zb 25 1 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 59 2 (by decide)),Z160,Z160⟩,⟨Z1190,(R (R (zp true [22,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1190,Z1190⟩,⟨Z2065,(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),Z2065,Z2065⟩,(m.sepC 55 (by decide))⟩,⟨⟨Z357,(R (R (zp true [37,47] [32] 0 1 (by decide)) u48 48) u112 112),Z357,Z357⟩,⟨Z1477,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1477,Z1477⟩,⟨(R u107 Z2241 107),(zp false [20,29,57] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R (zl 59 0 [58,63,51,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨bk109.1.1.1.2.1,(R (R (R (zp true [11,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1621 u93 93),(R (R (zp false [23,51] [40] 1 0 (by decide)) u24 24) u88 88),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨bk113.1.2.1.1.2.1,(zp false [29,39,51] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨Z999,(R (zp true [19,25,35] [] 0 0 (by decide)) u90 90),Z999,Z999⟩,⟨Z1886,(R (R (R (zp false [5,23,54] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1886,Z1886⟩,bk113.2.2.2.1.1,(zb 31 0 (by decide))⟩⟩,⟨⟨⟨Z188,(zb 62 2 (by decide)),Z188,Z188⟩,⟨(R (R Z1301 u90 90) u93 93),(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R Z2101 u112 112),(zp false [17,24,29] [] 0 0 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,(zu 55 1 [53,63,39] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [47,62] [16] 1 0 (by decide)) u48 48) u112 112),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1528,(R (zp true [37,59,61] [] 0 0 (by decide)) u124 124),Z1528,Z1528⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64)⟩,⟨⟨(R Z774 u80 80),(zp true [14,22,26] [] 0 0 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1745,(zp false [33,57] [40] 1 0 (by decide)),Z1745,Z1745⟩,bk113.2.1.1.1.1,(zb 5 5 (by decide))⟩,⟨⟨Z1067,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1067,Z1067⟩,⟨Z1955,(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),Z1955,Z1955⟩,(zu 53 1 [52,55,61] (by decide)),(zb 37 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 42 4 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1115,(R (zp true [21,28,62] [] 0 0 (by decide)) u93 93),Z1115,Z1115⟩,⟨Z2009,(zp false [9,17,57] [] 0 0 (by decide)),Z2009,Z2009⟩,(zu 54 0 [55,52,38] (by decide))⟩,⟨⟨Z310,(R (R (zp true [14,47] [16] 1 0 (by decide)) u48 48) u112 112),Z310,Z310⟩,⟨(R Z1381 u28 28),(zp true [26,31,62] [] 0 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2205,(R (R (zp false [18,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z2205,Z2205⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨Z512,(zp true [11,14,26] [] 0 0 (by decide)),Z512,Z512⟩,⟨Z1577,(R (zp false [3,63] [40] 1 0 (by decide)) u64 64),Z1577,Z1577⟩,⟨bk45.2.1.2.1.2.1,(R (R (zp false [23,53,54] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zu 61 1 [57,45,29] (by decide))⟩,⟨⟨Z897,(zp true [14,26,55] [] 0 0 (by decide)),Z897,Z897⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,29,33] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,(zu 51 0 [49,55,59] (by decide)),(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 54 5 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1161,(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),Z1161,Z1161⟩,⟨Z2046,(zp false [9,29,51] [] 0 0 (by decide)),Z2046,Z2046⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨Z344,(R (R (R (zp true [25,47] [16] 1 0 (by decide)) u48 48) u90 90) u112 112),Z344,Z344⟩,⟨(R u92 Z1444 92),(R (R (R (zp true [28,47,55] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨bk107.1.2.2.2.1.2,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R u16 Z576 16),(R (R (R (zp true [11,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1603,(zp false [17,24] [40] 1 0 (by decide)),Z1603,Z1603⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [24,33,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨Z968,(R (R (zp true [14,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z968,Z968⟩,⟨Z1867,(R (R (R (zp false [5,20,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1867,Z1867⟩,(R (zl 51 1 [50,55,59,35,19] (by decide)) u124 124),(zb 26 0 (by decide))⟩⟩,⟨⟨⟨Z173,(m.conC 0 (by decide)),Z173,Z173⟩,⟨Z1194,(R (R (R (zp true [22,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1194,Z1194⟩,⟨Z2079,(zp false [17,20,29] [] 0 0 (by decide)),Z2079,Z2079⟩,(zu 55 0 [53,51,39] (by decide))⟩,⟨⟨Z366,(R (R (zp true [41,47] [32] 0 0 (by decide)) u48 48) u112 112),Z366,Z366⟩,⟨Z1489,(R (R (zp true [35,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1489,Z1489⟩,⟨bk43.2.1.2.1.1,(zp false [20,39,51] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,bk45.2.2.2.1.1⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(zp true [14,19,22] [] 0 0 (by decide)),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (R (zp false [23,63] [46] 0 1 (by decide)) u24 24) u64 64) u88 88),(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64)⟩,⟨bk49.1.2.1.2.2.1,(zp false [30,33,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zu 63 1 [61,55,31] (by decide))⟩,⟨⟨Z1018,(R (zp true [19,26,28] [] 0 0 (by decide)) u93 93),Z1018,Z1018⟩,⟨Z1890,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),Z1890,Z1890⟩,bk113.2.1.2.2.2.1,(zb 31 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.1.1,(R (R (zp true [47] [16,32] 0 1 (by decide)) u48 48) u112 112),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1312,(R (R (R (zp true [25,35,47] [] 0 0 (by decide)) u48 48) u90 90) u112 112),Z1312,Z1312⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [17,29,33] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88)⟩,⟨⟨Z455,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u48 48) u112 112),Z455,Z455⟩,⟨(R u14 Z1533 14),(R (R (zp true [38,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨bk109.1.2.2.2.2.1,(R (R (R (zp false [23,29,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zl 61 0 [60,57,53,45,29] (by decide))⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1768,(R (zp false [54,63] [40] 1 0 (by decide)) u64 64),Z1768,Z1768⟩,bk49.2.1.2.1.2.1,(zb 11 4 (by decide))⟩,⟨⟨Z1084,(zp true [21,22,26] [] 0 0 (by decide)),Z1084,Z1084⟩,⟨Z1964,(R (R (zp false [6,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z1964,Z1964⟩,(zu 53 1 [55,49,61] (by decide)),(zb 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 38 4 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z1094 u93 93),(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1969,(zp false [6,24,29] [] 0 0 (by decide)),Z1969,Z1969⟩,(zu 53 1 [49,61,37] (by decide))⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [7,47] [32] 0 1 (by decide)) u48 48) u112 112),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1317,(R (R (R (zp true [25,41,47] [] 0 0 (by decide)) u48 48) u90 90) u112 112),Z1317,Z1317⟩,⟨Z2175,(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),Z2175,Z2175⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Z475,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z475,Z475⟩,⟨(R u14 Z1539 14),(R (R (R (zp true [41,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨bk109.2.1.1.2.2.2,(R (R (R (zp false [23,30,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zu 61 1 [60,57,53] (by decide))⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1775,(R (R (zp false [3,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z1775,Z1775⟩,bk113.2.1.2.1.2.1,(zb 13 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1130,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z1130,Z1130⟩,⟨Z2022,(R (R (zp false [9,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z2022,Z2022⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨Z330,(R (R (zp true [19,47] [32] 0 1 (by decide)) u48 48) u112 112),Z330,Z330⟩,⟨(R u92 Z1387 92),(R (R (zp true [26,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk43.2.1.1.1.1,(R (R (zp false [18,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1582,(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),Z1582,Z1582⟩,⟨bk109.2.1.2.1.2,(R (R (R (zp false [23,57,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zl 61 1 [60,63,53,45,29] (by decide))⟩,⟨⟨(R Z930 u90 90),(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1837,(R (R (R (zp false [5,6,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1837,Z1837⟩,(zl 51 0 [50,49,55,35,19] (by decide)),(zb 20 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(m.conC 9 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1168,(R (R (R (zp true [22,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1168,Z1168⟩,⟨Z2052,(zp false [9,30,51] [] 0 0 (by decide)),Z2052,Z2052⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z349,(R (R (zp true [26,47] [32] 0 0 (by decide)) u48 48) u112 112),Z349,Z349⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u124 124),(R (R (zp true [31,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R u92 (R Z1462 u90 90) 92) u124 124),(R (R u92 (R Z1462 u90 90) 92) u124 124)⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [20,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R u92 Z607 92),(zp true [11,37,61] [] 0 0 (by decide)),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1608,(R (zp false [18,63] [40] 0 0 (by decide)) u64 64),Z1608,Z1608⟩,⟨bk113.1.1.2.2.1,(zp false [29,30,51] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zu 62 1 [60,58,30] (by decide))⟩,⟨⟨Z984,(zp true [14,55,61] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1877,(R (R (R (zp false [5,23,24] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1877,Z1877⟩,bk49.2.2.1.2.1,(zb 28 0 (by decide))⟩⟩,⟨⟨⟨Z179,(zb 61 2 (by decide)),Z179,Z179⟩,⟨(R Z1199 u88 88),(R (R (zp true [25,26,28] [] 0 0 (by decide)) u90 90) u93 93),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2088,(R (R (zp false [17,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z2088,Z2088⟩,(zu 55 1 [54,53,51] (by decide))⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R (zp true [47,55] [32] 0 1 (by decide)) u48 48) u112 112),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1521,(R (R (zp true [35,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1521,Z1521⟩,⟨bk107.2.1.2.1.1,(R (R (zp false [23,24,53] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,bk109.2.2.2.1.2.1⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [14,19,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1678,(zp false [29,53] [40] 0 0 (by decide)),Z1678,Z1678⟩,⟨bk113.1.2.2.1.1,(zp false [33,39,51] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(R (R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112) u124 124)⟩,⟨⟨Z1031,(R (zp true [19,28,62] [] 0 0 (by decide)) u93 93),Z1031,Z1031⟩,⟨bk109.1.1.2.1.2,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(zu 53 0 [55,37,21] (by decide)),(zb 33 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 41 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1102,(R (zp true [21,25,62] [] 0 0 (by decide)) u90 90),Z1102,Z1102⟩,⟨(R Z1991 u70 70),(zp false [6,39,51] [] 0 0 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,(zl 53 1 [52,55,49,61,37] (by decide))⟩,⟨⟨(R u14 Z261 14),(R (R (zp true [11,47] [16] 1 0 (by decide)) u48 48) u112 112),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1327,(R (R (R (zp true [25,47,62] [] 0 0 (by decide)) u48 48) u90 90) u112 112),Z1327,Z1327⟩,⟨Z2195,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),Z2195,Z2195⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Z489,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z489,Z489⟩,⟨(R (R Z1569 u78 78) u93 93),(R (R (zp true [47,55,61] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨bk109.1.2.1.2.1,(R (R (zp false [23,39,53] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zu 61 1 [63,57,45] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [14,25,59] [] 0 0 (by decide)) u90 90) u124 124),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1780,(R (R (zp false [3,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z1780,Z1780⟩,bk113.2.1.1.1.2.2,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 48 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R (R Z1144 u70 70) u88 88),(R (R (R (zp true [21,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2032,(R (R (zp false [9,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z2032,Z2032⟩,(zu 54 1 [55,52,22] (by decide))⟩,⟨⟨Z334,(R (zp true [21,28] [32] 0 1 (by decide)) u93 93),Z334,Z334⟩,⟨(R u92 Z1391 92),(R (R (R (zp true [28,31,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk43.1.2.2.1.1,(R (zp false [18,24,63] [] 0 0 (by decide)) u64 64),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(R (R (zl 57 1 [56,59,49,41,25] (by decide)) u90 90) u124 124)⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [11,21,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1586,(zp false [9,53] [40] 1 0 (by decide)),Z1586,Z1586⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [24,29,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩,⟨⟨(R Z934 u90 90),(zp true [14,31,41] [] 0 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1856,(R (R (R (zp false [5,17,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1856,Z1856⟩,(zu 51 1 [49,55,35] (by decide)),(zb 22 0 (by decide))⟩⟩,⟨⟨⟨Z139,(m.conC 2 (by decide)),Z139,Z139⟩,⟨Z1187,(zp true [22,31,62] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z2059,(zp false [9,51,54] [] 0 0 (by decide)),Z2059,Z2059⟩,(zl 54 1 [55,52,62,38,22] (by decide))⟩,⟨⟨Z353,(R (R (zp true [31,47] [16] 1 0 (by decide)) u48 48) u112 112),Z353,Z353⟩,⟨Z1467,(zp true [31,41,61] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk107.1.2.1.2.2.2,(zp false [20,24,57] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R (R (zl 59 0 [58,57,63,51,27] (by decide)) u28 28) u64 64)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1618,(R (R (zp false [23,29] [46] 0 1 (by decide)) u24 24) u88 88),Z1618,Z1618⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [29,30,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨Z989,(R (zp true [19,22,28] [] 0 0 (by decide)) u93 93),Z989,Z989⟩,⟨Z1883,(R (R (R (zp false [5,23,39] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1883,Z1883⟩,bk113.2.2.1.1.2.2,(zb 28 4 (by decide))⟩⟩,⟨⟨⟨Z185,(zb 62 0 (by decide)),Z185,Z185⟩,⟨Z1261,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u90 90) u93 93),Z1261,Z1261⟩,⟨(R Z2097 u112 112),(R (R (zp false [17,23,54] [] 0 0 (by decide)) u24 24) u88 88),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R (zp true [47,59] [32] 0 1 (by decide)) u48 48) u112 112) u124 124),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u14 Z1525 14),(R (R (R (zp true [37,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u93 93)⟩,⟨⟨Z767,(R (R (zp true [14,21,47] [] 0 0 (by decide)) u48 48) u112 112),Z767,Z767⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [30,57] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨Z1044,(R (R (zp true [19,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1044,Z1044⟩,⟨Z1939,(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u70 70),Z1939,Z1939⟩,(zl 53 0 [52,55,61,37,21] (by decide)),(zb 35 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 42 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1112,(R (zp true [21,28,38] [] 0 0 (by decide)) u93 93),Z1112,Z1112⟩,⟨(R Z1995 u70 70),(zp false [9,17,24] [] 0 0 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,(zl 53 1 [52,49,61,37,21] (by decide))⟩,⟨⟨(R u14 Z267 14),(R (zp true [14,25] [16] 1 0 (by decide)) u90 90),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1360,(R (R (zp true [26,28,59] [] 0 0 (by decide)) u93 93) u124 124),Z1360,Z1360⟩,⟨Z2202,(R (R (zp false [18,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z2202,Z2202⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R (zp true [7,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1574,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u48 48) u112 112),Z1574,Z1574⟩,⟨bk45.2.1.2.2.1,(R (R (zp false [23,51,54] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zu 61 1 [63,45,29] (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [14,26,37] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp false [3,23,54] [] 0 0 (by decide)) u24 24) u88 88),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,(m.sepC 51 (by decide)),(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 53 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1148,(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),Z1148,Z1148⟩,⟨Z2041,(zp false [9,24,57] [] 0 0 (by decide)),Z2041,Z2041⟩,(zu 54 1 [55,62,38] (by decide))⟩,⟨⟨Z341,(R (R (zp true [22,47] [16] 1 0 (by decide)) u48 48) u112 112),Z341,Z341⟩,⟨(R u92 Z1395 92),(R (R (R (zp true [28,37,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2225 43),(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,bk43.2.2.2.2.1.1⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [11,26,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1590,(R (zp false [9,63] [40] 1 0 (by decide)) u64 64),Z1590,Z1590⟩,⟨bk49.1.1.1.2.1,(zp false [24,30,53] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z954,(R (R (zp true [14,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z954,Z954⟩,⟨Z1862,(R (R (R (zp false [5,18,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1862,Z1862⟩,(R (zl 51 1 [50,49,55,59,35] (by decide)) u124 124),(zb 25 2 (by decide))⟩⟩,⟨⟨⟨Z161,(m.conC 8 (by decide)),Z161,Z161⟩,⟨Z1191,(zp true [22,38,61] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z2068,(R (R (zp false [17,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z2068,Z2068⟩,(zu 55 0 [54,53,51] (by decide))⟩,⟨⟨(R u16 Z358 16),(R (R (zp true [38,47] [32] 0 1 (by decide)) u48 48) u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1484,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1484,Z1484⟩,⟨Z2242,(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),Z2242,Z2242⟩,(R (R (zl 59 0 [57,63,51,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u48 48) u112 112),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R Z1622 u93 93),(R (R (zp false [23,51] [46] 0 1 (by decide)) u24 24) u88 88),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u113 Z2521 113),(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zu 63 1 [62,61,55] (by decide))⟩,⟨⟨Z1005,(R (R (R (zp true [19,25,47] [] 0 0 (by decide)) u48 48) u90 90) u112 112),Z1005,Z1005⟩,⟨Z1887,(R (R (R (zp false [5,23,57] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1887,Z1887⟩,bk113.2.2.1.2.2.2,(zb 31 1 (by decide))⟩⟩,⟨⟨⟨Z190,(zb 62 3 (by decide)),Z190,Z190⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R (R (zp true [25,31,47] [] 0 0 (by decide)) u48 48) u90 90) u112 112),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [17,24,57] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 55 1 [51,63,39] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [47,62] [32] 0 1 (by decide)) u48 48) u112 112),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u14 Z1529 14),(R (R (zp true [38,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp false [23,29,53] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(R (zl 61 0 [60,63,57,53,29] (by decide)) u64 64)⟩,⟨⟨(R Z775 u80 80),(R (zp true [14,22,28] [] 0 0 (by decide)) u93 93),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1754,(zp false [53,57] [40] 1 0 (by decide)),Z1754,Z1754⟩,bk113.1.2.2.2.2.2,(zb 6 4 (by decide))⟩,⟨⟨Z1071,(R (R (R (zp true [19,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1071,Z1071⟩,⟨Z1956,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u70 70),Z1956,Z1956⟩,(zu 53 1 [52,61,37] (by decide)),(zb 37 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 44 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z1119 u24 24),(R (R (zp true [21,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2017,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),Z2017,Z2017⟩,(zu 54 0 [55,50,38] (by decide))⟩,⟨⟨Z320,(R (R (zp true [14,47] [32] 0 0 (by decide)) u48 48) u112 112),Z320,Z320⟩,⟨(R Z1382 u28 28),(R (R (zp true [26,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2206,(R (R (zp false [18,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z2206,Z2206⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [11,14,28] [] 0 0 (by decide)) u93 93),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1578,(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),Z1578,Z1578⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R (zp false [23,53,57] [] 0 0 (by decide)) u24 24) u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(zu 61 1 [53,45,29] (by decide))⟩,⟨⟨Z898,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z898,Z898⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,29,39] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,(zu 51 0 [55,59,35] (by decide)),(zb 19 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 55 0 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z1162,(zp true [22,26,31] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z2047,(zp false [9,29,54] [] 0 0 (by decide)),Z2047,Z2047⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨Z345,(R (R (R (zp true [25,47] [32] 0 0 (by decide)) u48 48) u90 90) u112 112),Z345,Z345⟩,⟨(R u92 Z1445 92),(R (R (R (R (zp true [28,47,59] [] 0 0 (by decide)) u48 48) u93 93) u112 112) u124 124),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [20,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R Z589 u28 28),(R (R (zp true [11,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1604,(zp false [17,57] [40] 1 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [24,39,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zu 62 1 [63,58,54] (by decide))⟩,⟨⟨Z970,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z970,Z970⟩,⟨Z1869,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),Z1869,Z1869⟩,(R (zl 51 1 [49,55,59,35,19] (by decide)) u124 124),(zb 26 1 (by decide))⟩⟩,⟨⟨⟨Z174,(m.conC 1 (by decide)),Z174,Z174⟩,⟨(R Z1195 u88 88),(R (R (zp true [22,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2081,(zp false [17,20,53] [] 0 0 (by decide)),Z2081,Z2081⟩,(R (zl 55 0 [54,53,51,63,39] (by decide)) u64 64)⟩,⟨⟨(R u16 Z368 16),(R (R (zp true [41,47] [32] 0 1 (by decide)) u48 48) u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1490,(R (R (zp true [35,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1490,Z1490⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp false [23,24,29] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R (zp true [14,19,25] [] 0 0 (by decide)) u90 90),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u92 Z1652 92),(zp false [24,33] [40] 1 0 (by decide)),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨bk49.1.2.2.1.2.2,(zp false [30,39,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112) u124 124)⟩,⟨⟨(R u92 Z1024 92),(R (R (zp true [19,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨bk45.1.1.2.2.1,(R (zp false [5,24,57] [] 0 0 (by decide)) u70 70),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(zl 52 1 [53,54,60,36,20] (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [47] [16,32] 1 0 (by decide)) u48 48) u112 112),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1313,(R (zp true [25,35,55] [] 0 0 (by decide)) u90 90),Z1313,Z1313⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [17,29,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨Z459,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u48 48) u112 112),Z459,Z459⟩,⟨(R u14 Z1535 14),(R (R (zp true [38,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨bk109.1.2.2.2.1,(R (R (zp false [23,30,51] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R (zl 61 0 [63,57,53,45,29] (by decide)) u64 64)⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(zp true [14,22,62] [] 0 0 (by decide)),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1770,(R (R (R (zp false [3,5,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1770,Z1770⟩,bk49.2.1.1.2.2.2,(zb 11 5 (by decide))⟩,⟨⟨(R Z1089 u93 93),(R (zp true [21,22,28] [] 0 0 (by decide)) u93 93),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1965,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z1965,Z1965⟩,(zu 53 1 [55,49,21] (by decide)),(zb 38 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
