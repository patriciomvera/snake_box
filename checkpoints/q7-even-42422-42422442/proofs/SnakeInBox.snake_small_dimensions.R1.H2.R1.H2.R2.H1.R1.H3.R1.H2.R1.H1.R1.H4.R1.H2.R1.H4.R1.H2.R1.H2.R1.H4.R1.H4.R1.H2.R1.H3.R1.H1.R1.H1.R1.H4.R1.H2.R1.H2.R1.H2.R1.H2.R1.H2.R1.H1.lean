import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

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
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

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
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s17988 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 7822320299542938452008) (lf 1106053) (lf 1106053)) (lf 26941055131685) (lf 1108004269683425430) (lf 878288798956634136)) (node (node (lf 7453250302387237781643) (lf 104462731952136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1482805) (lf 6778560549) (lf 7379382255796850196496)) (node (node (lf 46732801187861) (lf 96768163708966) (lf 46732801187861) (lf 46732801187861)) (lf 8523341855) (lf 1657384043480219696) (lf 6198817661073102192664)) (node (node (lf 1400995) (lf 9002947953457562779696) (lf 1400995) (lf 1400995)) (lf 8707854109071898132620) (lf 3391803) (lf 900818886352863260))) (node (node (node (lf 4630618117) (lf 7527172396562072010796) (lf 4630618117) (lf 4630618117)) (lf 130303739125925) (lf 680011) (lf 107214866432028)) (node (node (lf 918828891648401546) (lf 93467883945996) (lf 918828891648401546) (lf 918828891648401546)) (lf 134702859460757) (lf 16040911015) (lf 6346391609265000529936)) (node (node (lf 10671562903) (lf 12752224318) (lf 10671562903) (lf 10671562903)) (lf 117111747322053) (lf 1103514964915290292) (lf 6862963498122637312024)) (node (node (lf 11342766215) (lf 8781713156148537688168) (lf 11342766215) (lf 11342766215)) (lf 5436465229) (lf 3539279) (lf 954876376337989660))) (node (node (node (lf 11208351879) (lf 7822338320538517733428) (lf 11208351879) (lf 11208351879)) (lf 7449485355) (lf 6241820749) (lf 878304193461829676)) (node (node (lf 7600770206283894702214) (lf 1044938477039058956) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 135251876954262) (lf 16846250155) (lf 6862963493724590800912)) (node (node (lf 118757524684936) (lf 129757942218856) (lf 118757524684936) (lf 118757524684936)) (lf 99135754527527676485861384) (lf 1711434936395595868) (lf 7600959361861928157208)) (node (lf 26940786647049) (lf 941365585509941392) (lf 3457393) (lf 6862999530218191224862))) (node (node (node (lf 110511187435657) (lf 7822347338732888768584) (lf 110511187435657) (lf 110511187435657)) (lf 401449) (lf 1925349) (lf 954873085252239432)) (node (node (lf 114910844559503) (lf 8781713106670514438158) (lf 114910844559503) (lf 114910844559503)) (lf 102816351084699) (lf 909391) (lf 7600977371862391160848)) (node (node (lf 10478164980977407000588) (lf 1062952877159186468) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1679437) (lf 3391773) (lf 86869874556956)) (node (lf 128104984289417) (lf 9003002017000365523092) (lf 3441023) (lf 6641602578033813061672)))) (node (node (node (node (lf 1597573) (lf 918826691416653864) (lf 1597573) (lf 1597573)) (lf 59926403964965) (lf 5973385241) (lf 900809545872900120)) (node (node (lf 42334217707533) (lf 130851011411976) (lf 42334217707533) (lf 42334217707533)) (lf 29140480991253) (lf 15638241445) (lf 684626316653428752)) (node (node (lf 99516071190661) (lf 96768432144426) (lf 99516071190661) (lf 99516071190661)) (lf 1564861) (lf 16846315699) (lf 7379409281792660979736)) (node (node (lf 95119098552453) (lf 1044939579771912254) (lf 95119098552453) (lf 95119098552453)) (lf 100949364644900102929465414) (lf 3342661) (lf 98964502642716))) (node (node (node (lf 11074084997) (lf 7600977387255553949740) (lf 11074084997) (lf 11074084997)) (lf 130304007577765) (lf 1007643) (lf 116559171977244)) (node (node (lf 2080514063) (lf 129751768203276) (lf 2080514063) (lf 2080514063)) (lf 1098981675319574676) (lf 860233) (lf 7526983229984559317008)) (node (node (lf 1237139) (lf 15839232108) (lf 1237139) (lf 1237139)) (lf 8412634141899923931268) (lf 2023667) (lf 7822194189957278826520)) (node (lf 1384489) (lf 5436448841) (lf 3473749) (lf 6641584558137745408030))) (node (node (node (lf 1122313) (lf 954862085505450036) (lf 1122313) (lf 1122313)) (lf 4228210727) (lf 6241755165) (lf 94568939765804)) (node (node (lf 927828394254614662) (lf 9003074034455920082956) (lf 927828394254614662) (lf 927828394254614662)) (lf 434201) (lf 892973) (lf 7822194185559232315408)) (node (node (lf 3959660571) (lf 134156257230956) (lf 3959660571) (lf 3959660571)) (lf 128106595131529) (lf 208914994790492) (lf 7822338305145354944536)) (node (lf 57727112224777) (lf 1990867) (lf 3424633) (lf 7822230222052832739358))) (node (node (node (lf 7379454313395251101828) (lf 954876379156611150) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879686313) (lf 1925351) (lf 112163273293900)) (node (node (lf 792713258540826760) (lf 134150351650836) (lf 792713258540826760) (lf 792713258540826760)) (lf 9224227824150620029082) (lf 16040902862) (lf 927820696531877904)) (node (node (lf 10551960982613777399830) (lf 1044938478783889446) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 100344827939109294114947140) (lf 3522845) (lf 900812289282998300)) (node (lf 1044931881915941000) (lf 581655) (lf 878285499884830736) (lf 7600833269868454576168)))) (node (node (node (node (lf 1597575) (lf 7527082324569524437036) (lf 1597575) (lf 1597575)) (lf 59926672416781) (lf 1777877) (lf 954870333587488792)) (node (node (lf 112711552835723) (lf 8560027915313891016712) (lf 112711552835723) (lf 112711552835723)) (lf 7852171285) (lf 16443547845) (lf 810727101253779472)) (node (node (lf 810731505810817156) (lf 12617908272) (lf 810731505810817156) (lf 810731505810817156)) (lf 565315) (lf 958517) (lf 711652312464211992)) (node (node (lf 99517413499013) (lf 1071971073140834384) (lf 99517413499013) (lf 99517413499013)) (lf 131405666967695) (lf 3375437) (lf 954865381221548060))) (node (node (node (lf 13221601413) (lf 927836089694666796) (lf 13221601413) (lf 13221601413)) (lf 130304812884109) (lf 2056413) (lf 900827138461597726)) (node (node (lf 87420906365067) (lf 846766899294666764) (lf 87420906365067) (lf 87420906365067)) (lf 12819259543) (lf 128108541542568) (lf 6346436645261274316816)) (node (node (lf 1253401) (lf 129755123646526) (lf 1253401) (lf 1253401)) (lf 13893181639) (lf 1693418338862825560) (lf 7527082313574408159256)) (node (lf 57727112241189) (lf 14027448525) (lf 3424599) (lf 756691607272882206))) (node (node (node (lf 40134926082057) (lf 7822338323837052616762) (lf 40134926082057) (lf 40134926082057)) (lf 7449600039) (lf 14832804045) (lf 954862087988478004)) (node (node (lf 26939175854089) (lf 12617629710) (lf 26939175854089) (lf 26939175854089)) (lf 11585104751532957909018) (lf 130307833233580) (lf 810727106220032016)) (node (node (lf 12550660251) (lf 6494019616045590200356) (lf 12550660251) (lf 12550660251)) (lf 8560262138234951729288) (lf 14093884494345342271550) (lf 756691601501437980)) (node (lf 7046766601) (lf 102762974726248130400632900) (lf 3416479) (lf 7600959365160463040542))) (node (node (node (lf 9597722763) (lf 1062977069569114216) (lf 9597722763) (lf 9597722763)) (lf 97318323159184) (lf 1990891) (lf 116559172321364)) (node (node (lf 10403094675) (lf 9003074038853966594068) (lf 10403094675) (lf 10403094675)) (lf 12685107373) (lf 7449944145) (lf 774702701744455704)) (node (node (lf 87421510402190) (lf 1062952877561839658) (lf 87421510402190) (lf 87421510402190)) (lf 130306155323589) (lf 3473695) (lf 810742494416699420)) (node (lf 129205167038635) (lf 1777863) (lf 878296495001272336) (lf 7527082322370501181480)))) (node (node (node (node (lf 1335443) (lf 7379535393577343860780) (lf 1335443) (lf 1335443)) (lf 97318390292645) (lf 1777817) (lf 94568939094044)) (node (node (lf 112711552835717) (lf 1071960074534895624) (lf 112711552835717) (lf 112711552835717)) (lf 134702322573477) (lf 16040927463) (lf 927820693310242832)) (node (node (lf 954862087250813060) (lf 129754184122416) (lf 954862087250813060) (lf 954862087250813060)) (lf 1613893) (lf 134705544077493) (lf 7379454317788934766616)) (node (node (lf 8412490009117514285188) (lf 1071986466303623276) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1071971074416623758) (lf 3359055) (lf 954873077803057180))) (node (node (node (lf 9597689991) (lf 7527172400960118521908) (lf 9597689991) (lf 9597689991)) (lf 8707709976289488486540) (lf 1663131) (lf 107212987940894)) (node (node (lf 113810124972175) (lf 8707628891700623392780) (lf 113810124972175) (lf 113810124972175)) (lf 16577454247) (lf 16846266603) (lf 7527028265980833103888)) (node (node (lf 84122774184073) (lf 127557308317776) (lf 84122774184073) (lf 84122774184073)) (lf 1646665) (lf 8523833403) (lf 7379535382582227583000)) (node (lf 2751782921) (lf 14027432137) (lf 3318163) (lf 7527046288075924013086))) (node (node (node (lf 110512261111943) (lf 954865384040333370) (lf 110512261111943) (lf 110512261111943)) (lf 1450033) (lf 1810641) (lf 927848738104918074)) (node (node (lf 10035389090457605734408) (lf 846773496498749454) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 103916399583387) (lf 130307430383788) (lf 7527172381168909221904)) (node (node (lf 1279038238836817932) (lf 8560081973902582349860) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 13893214411) (lf 3457297) (lf 900806791724777500)) (node (lf 97318121824393) (lf 9003002018649834406084) (lf 3539325) (lf 918821193858514974))) (node (node (node (lf 10403045515) (lf 78074452492296) (lf 10403045515) (lf 10403045515)) (lf 16308936883) (lf 1990819) (lf 6198790635077291409424)) (node (node (lf 1220629) (lf 12617809956) (lf 1220629) (lf 1220629)) (lf 1564735) (lf 7047094321) (lf 918817891967795224)) (node (node (lf 855771350710796430) (lf 1098981674983522352) (lf 855771350710796430) (lf 855771350710796430)) (lf 130306960629901) (lf 3326245) (lf 927836086473162780)) (node (lf 1053936882281627786) (lf 1728663) (lf 954852740864573456) (lf 7527109343968265453608))))) (node (node (node (node (node (lf 1138821) (lf 900812292907139112) (lf 1138821) (lf 1138821)) (lf 26941055131661) (lf 1777753) (lf 810737553325326360)) (node (node (lf 1155085) (lf 114358336749576) (lf 1155085) (lf 1155085)) (lf 3557187621) (lf 15906709733) (lf 7526956208386795044880)) (node (node (lf 99516071190675) (lf 12617826342) (lf 99516071190675) (lf 99516071190675)) (lf 1564859) (lf 16577896691) (lf 6346391613663047041048)) (node (node (lf 1466531) (lf 8707908134668730171440) (lf 1466531) (lf 1466531)) (lf 8707854107422429315212) (lf 3350935) (lf 918833285130780700))) (node (node (node (lf 4630814725) (lf 7600959372857044434988) (lf 4630814725) (lf 4630814725)) (lf 103915460059277) (lf 1007699) (lf 109964249595932)) (node (node (lf 918828891447050372) (lf 96766418878476) (lf 918828891447050372) (lf 918828891447050372)) (lf 134702322458773) (lf 16577781927) (lf 6641539514444890226704)) (node (node (lf 10268893319) (lf 13154877508) (lf 10268893319) (lf 10268893319)) (lf 125908377247941) (lf 134705476960436) (lf 7379472332187444281368)) (node (node (lf 15503532199) (lf 9003074085033454960744) (lf 15503532199) (lf 15503532199)) (lf 5436465225) (lf 3375445) (lf 113258154016796))) (node (node (node (lf 11208417415) (lf 918833288486420532) (lf 11208417415) (lf 11208417415)) (lf 3288653839) (lf 761941) (lf 900814494413422636)) (node (node (lf 927820697673220230) (lf 1062952875548573708) (lf 927820697673220230) (lf 927820697673220230)) (lf 135252682260630) (lf 15772246187) (lf 7379472327789397770256)) (node (node (lf 118757524668552) (lf 130857453863016) (lf 118757524668552) (lf 118757524668552)) (lf 110514274869385) (lf 208915397509228) (lf 7822320290746845429784)) (node (lf 57727649128485) (lf 696403) (lf 3482023) (lf 7379508364282998194206))) (node (node (node (lf 110512261177481) (lf 954873080621727816) (lf 110512261177481) (lf 110512261177481)) (lf 401425) (lf 1990885) (lf 109964250038344)) (node (node (lf 114908697043081) (lf 96766955749396) (lf 114908697043081) (lf 114908697043081)) (lf 138001260109995) (lf 131407344877774) (lf 7822338300747308433424)) (node (node (lf 1279072873654419468) (lf 1098981674178215972) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 59928551710789) (lf 3440925) (lf 774711497837576220)) (node (lf 792726454291169416) (lf 680007) (lf 3473791) (lf 6862963506918730334248)))) (node (node (node (node (lf 1138823) (lf 927833890671411240) (lf 1138823) (lf 1138823)) (lf 59926403964941) (lf 729161) (lf 900827138058944536)) (node (node (lf 42334217805837) (lf 134149546344456) (lf 42334217805837) (lf 42334217805837)) (lf 64324987412517) (lf 16443613413) (lf 711647907975233552)) (node (node (lf 117108257235077) (lf 12617859114) (lf 117108257235077) (lf 117108257235077)) (lf 1564849) (lf 9224480056519836713138) (lf 7526983234382605828120)) (node (node (lf 125905692598437) (lf 1071961177536184382) (lf 125905692598437) (lf 125905692598437)) (lf 100948774286038799349235726) (lf 3424585) (lf 900822184887795740))) (node (node (node (lf 13221568645) (lf 7822338316140471222316) (lf 13221568645) (lf 13221568645)) (lf 130304007577741) (lf 104576584825608356753915930) (lf 116561319460892)) (node (node (lf 43432789811215) (lf 130851279847436) (lf 43432789811215) (lf 43432789811215)) (lf 1098977826827436180) (lf 860201) (lf 7600770206279531741200)) (node (node (lf 10671546503) (lf 15973449838) (lf 10671546503) (lf 10671546503)) (lf 8412670170696942895236) (lf 2023655) (lf 774702707247513624)) (node (lf 26940786663461) (lf 5436448785) (lf 3490133) (lf 6862945487022662680606))) (node (node (node (lf 22541666230281) (lf 7600959380553625829434) (lf 22541666230281) (lf 22541666230281)) (lf 4228210703) (lf 761885) (lf 107213927465004)) (node (node (lf 1187857) (lf 90169483231246) (lf 1187857) (lf 1187857)) (lf 335897) (lf 7315497005) (lf 774698309201002512)) (node (node (lf 3959676955) (lf 134156391448686) (lf 3959676955) (lf 3959676955)) (lf 128107132035209) (lf 14093884496544902529118) (lf 918817895323631640)) (node (lf 3288670217) (lf 1728659) (lf 3449251) (lf 810734802801426462))) (node (node (node (lf 7379454317793297612932) (lf 639585919447449608) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 97318390276241) (lf 1990887) (lf 954876381639639118)) (node (node (lf 936845489248256140) (lf 846766899831537684) (lf 936845489248256140) (lf 936845489248256140)) (lf 9224227824150619963546) (lf 7449976937) (lf 954842294296150032)) (node (node (lf 10551960982613777399822) (lf 1071960076548161574) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 100344827939109294114947084) (lf 3359007) (lf 918826688060915740)) (node (lf 1400875) (lf 974871) (lf 107212047613968) (lf 7822194198753371848744)))) (node (node (node (node (lf 1204363) (lf 7600869300864496861228) (lf 1204363) (lf 1204363)) (lf 59926403915789) (lf 14564368585) (lf 89620399243288)) (node (node (lf 95117487743109) (lf 6494001586253917896712) (lf 95117487743109) (lf 95117487743109)) (lf 103915996995733) (lf 16443547813) (lf 837748699420655632)) (node (node (lf 954846693886673028) (lf 104465416306736) (lf 954846693886673028) (lf 954846693886673028)) (lf 1614019) (lf 7852433461) (lf 6346436649659320827928)) (node (node (lf 125906229502117) (lf 1062977068025610344) (lf 125906229502117) (lf 125906229502117)) (lf 131405532717199) (lf 3391821) (lf 102263037575196))) (node (node (node (lf 11074183301) (lf 954857687458938924) (lf 11074183301) (lf 11074183301)) (lf 6936768500368374268044) (lf 1810587) (lf 918841536971112478)) (node (node (lf 113809185431691) (lf 8707601870102859120652) (lf 113809185431691) (lf 113809185431691)) (lf 16577454259) (lf 128108541313192) (lf 6641584550441164013584)) (node (node (lf 1677910025) (lf 130854635290686) (lf 1677910025) (lf 1677910025)) (lf 13490512007) (lf 2056315) (lf 7600869289869380583448)) (node (lf 3288670247) (lf 14027448521) (lf 3359067) (lf 6641602572536254922782))) (node (node (node (lf 84122371432583) (lf 918836587021303866) (lf 84122371432583) (lf 84122371432583)) (lf 7449403407) (lf 778319) (lf 107214464335924)) (node (node (lf 26939175837705) (lf 104463134605326) (lf 26939175837705) (lf 26939175837705)) (lf 11585104751532957843482) (lf 1067481769849749676) (lf 7527109330774125920272)) (node (node (lf 12550627475) (lf 846770199440212004) (lf 12550627475) (lf 12550627475)) (lf 8560262142083443769480) (lf 3514795) (lf 774706000279355420)) (node (lf 97318121824421) (lf 102762974726248130400632852) (lf 3441021) (lf 7822320294045380313118))) (node (node (node (lf 10403029131) (lf 1071984262045827155) (lf 10403029131) (lf 10403029131)) (lf 1466419) (lf 1925315) (lf 116561319805012)) (node (node (lf 12013707411) (lf 91270471270436) (lf 12013707411) (lf 12013707411)) (lf 103916399665325) (lf 7449944113) (lf 810731499300290584)) (node (node (lf 104464276209814) (lf 8707664940288851722288) (lf 104464276209814) (lf 104464276209814)) (lf 114912724033677) (lf 3490079) (lf 837764092583575580)) (node (lf 129205167022219) (lf 2023641) (lf 878304191582781456) (lf 7600869298665473605672)))) (node (node (node (node (lf 1597587) (lf 7527109346167288709164) (lf 1597587) (lf 1597587)) (lf 97318390292621) (lf 14564270233) (lf 107213926793244)) (node (node (lf 774698310208405636) (lf 8707908112678497615880) (lf 774698310208405636) (lf 774698310208405636)) (lf 134702322573461) (lf 16577798375) (lf 954842291477118992)) (node (node (lf 1237015) (lf 130853695766576) (lf 1237015) (lf 1237015)) (lf 46734412161093) (lf 134706416615636) (lf 7822176175558769311768)) (node (node (lf 8412526037914533249156) (lf 1099008064067895404) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1071970524325265550) (lf 3440975) (lf 109959619084316))) (node (node (node (lf 10134560903) (lf 7822320306140008218676) (lf 10134560903) (lf 10134560903)) (lf 8707709974640019669132) (lf 2056347) (lf 774711505823563816)) (node (node (lf 113810124955787) (lf 846773496364531724) (lf 113810124955787) (lf 113810124955787)) (lf 104465551376534) (lf 15906726091) (lf 7822176171160722800656)) (node (node (lf 119307280490633) (lf 129756331606096) (lf 119307280490633) (lf 119307280490633)) (lf 57729259986953) (lf 16846315707) (lf 7822257240352062128152)) (node (lf 7046766631) (lf 114912724066449) (lf 3514795) (lf 7600833264370896437278))) (node (node (node (lf 84122371432581) (lf 7600977402648716738632) (lf 84122371432581) (lf 84122371432581)) (lf 3288702993) (lf 1777873) (lf 954865386523361338)) (node (node (lf 79724190736521) (lf 8560081961807954444302) (lf 79724190736521) (lf 79724190736521)) (lf 138001394393259) (lf 1957999) (lf 7600959357463881646096)) (node (node (lf 10478164980977407000588) (lf 8707655926492527198244) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 15772262603) (lf 3408153) (lf 918821190502694940)) (node (lf 128104447402121) (lf 8117540287063797563540) (lf 3359103) (lf 7822347315643144585246))) (node (node (node (lf 11476787339) (lf 90169080578056) (lf 11476787339) (lf 11476787339)) (lf 12550824083) (lf 8929278100447367282850) (lf 6346364587667236257808)) (node (node (lf 29139004497941) (lf 127554355527716) (lf 29139004497941) (lf 29139004497941)) (lf 4228341791) (lf 1657385143260479568) (lf 927825091356753944)) (node (node (lf 303139) (lf 8707718983484380266544) (lf 303139) (lf 303139)) (lf 8707854109071898132676) (lf 3457325) (lf 954857684640038940)) (node (lf 8633913990596238000266) (lf 2023623) (lf 954870333050617872) (lf 837761898123837480))))) (node (node (node (node (node (lf 1204357) (lf 7600977385056530694184) (lf 1204357) (lf 1204357)) (lf 59926672416811) (lf 5973385289) (lf 878300893584719896)) (node (node (lf 24740957921293) (lf 127552476479496) (lf 24740957921293) (lf 24740957921293)) (lf 3557187605) (lf 16443580645) (lf 7600743184681767469072)) (node (node (lf 117108257235091) (lf 127554489745446) (lf 117108257235091) (lf 117108257235091)) (lf 1564831) (lf 16846332147) (lf 6641539518842936737816)) (node (node (lf 88255274378863047984037892) (lf 9003074054247129382960) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8707854109071898083468) (lf 3547567) (lf 927840484519739420))) (node (node (node (lf 9463472261) (lf 7822320301741961707564) (lf 9463472261) (lf 9463472261)) (lf 130303739125901) (lf 1007691) (lf 112163272884252)) (node (node (lf 918828891648401540) (lf 12617613324) (lf 918828891648401540) (lf 918828891648401540)) (lf 846776247694688404) (lf 15503777959) (lf 6862900443329807499280)) (node (node (lf 1253527) (lf 13960183888) (lf 1253527) (lf 1253527)) (lf 117111747289221) (lf 2023543) (lf 7527046284777389129752)) (node (lf 15503515783) (lf 44535523123217) (lf 3391829) (lf 116556688949276))) (node (node (node (lf 13356032135) (lf 7822347327737772490804) (lf 13356032135) (lf 13356032135)) (lf 7449485351) (lf 6241820701) (lf 900827139401121836)) (node (node (lf 927828394321764490) (lf 8707800028486463782924) (lf 927828394321764490) (lf 927828394321764490)) (lf 1107989973884518550) (lf 1941613) (lf 7527046280379342618640)) (node (node (lf 1269787) (lf 134155988795496) (lf 1269787) (lf 1269787)) (lf 128107132035269) (lf 208915397509212) (lf 900803496814116888)) (node (lf 2751766537) (lf 1745107) (lf 3506545) (lf 7527082316872943042590))) (node (node (node (lf 110512261243017) (lf 7822347340931912024140) (lf 110512261243017) (lf 110512261243017)) (lf 3288702993) (lf 1876163) (lf 954875282128011340)) (node (node (lf 114910844559501) (lf 12617678868) (lf 114910844559501) (lf 114910844559501)) (lf 7010609527555859234970) (lf 16040935654) (lf 918813497277120528)) (node (node (lf 1302559) (lf 8707908128071660404772) (lf 1302559) (lf 1302559)) (lf 44535388872717) (lf 3473693) (lf 810740295393411100)) (node (lf 1044931881915957412) (lf 679959) (lf 3506559) (lf 7379472340983537303592)))) (node (node (node (node (lf 1204359) (lf 954855488435683368) (lf 1204359) (lf 1204359)) (lf 26941055082509) (lf 5973286937) (lf 918841536568459288)) (node (node (lf 95117487743115) (lf 6125057697579801018376) (lf 95117487743115) (lf 95117487743115)) (lf 3557072917) (lf 15906676933) (lf 756683904920027152)) (node (node (lf 117110136316053) (lf 104465013653546) (lf 117110136316053) (lf 117110136316053)) (lf 1548465) (lf 2007157) (lf 7600770210677578252312)) (node (node (lf 99517145063557) (lf 1044949475376562256) (lf 99517145063557) (lf 99517145063557)) (lf 100949364644900102929465358) (lf 3457353) (lf 918836583665713180))) (node (node (node (lf 10000375941) (lf 918828890439909420) (lf 10000375941) (lf 10000375941)) (lf 103915460010125) (lf 1810643) (lf 10939777052)) (node (node (lf 5301739535) (lf 6272631652368769122316) (lf 5301739535) (lf 5301739535)) (lf 1098981675319459988) (lf 7047028777) (lf 7822131135164449013776)) (node (node (lf 1302679) (lf 16376103028) (lf 1302679) (lf 1302679)) (lf 8412670172895966150788) (lf 974953) (lf 6862999526919656341528)) (node (lf 2751782949) (lf 5436416017) (lf 3539285) (lf 7379454321087469649950))) (node (node (node (lf 40133852274697) (lf 7822320309438543102010) (lf 40133852274697) (lf 40133852274697)) (lf 7449600043) (lf 1810645) (lf 878304193998700596)) (node (node (lf 9346855575561) (lf 91268994875406) (lf 9346855575561) (lf 9346855575561)) (lf 1531963) (lf 7315497005) (lf 6862999522521609830416)) (node (node (lf 10671579283) (lf 6494001601647080685604) (lf 10671579283) (lf 10671579283)) (lf 8560262142083443769540) (lf 14093884496544902398014) (lf 927825094578389016)) (node (lf 7046832169) (lf 1744981) (lf 3375485) (lf 7822257243650597011486))) (node (node (node (lf 7379454317793767399558) (lf 14161313828) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 11879686289) (lf 1892547) (lf 954876383787122766)) (node (node (lf 936845489248256136) (lf 9002803822876323872788) (lf 936845489248256136) (lf 936845489248256136)) (lf 9224227823600260169882) (lf 7449976913) (lf 711652306021744664)) (node (node (lf 10551960982613777367054) (lf 846773498377797674) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 114912724082885) (lf 3408159) (lf 927833887449874460)) (node (lf 3959791659) (lf 103367511432038938879508502) (lf 878288798419763216) (lf 774711503340535848)))) (node (node (node (node (lf 1335435) (lf 7822230229749414133804) (lf 1335435) (lf 1335435)) (lf 11068532859376786292748) (lf 14564368537) (lf 107212585287704)) (node (node (lf 112709673787525) (lf 8560036922513145774088) (lf 112709673787525) (lf 112709673787525)) (lf 134702859460787) (lf 15369543845) (lf 900799095143366672)) (node (node (lf 954862087250813074) (lf 114361021104176) (lf 954862087250813074) (lf 954862087250813074)) (lf 1630403) (lf 7852433461) (lf 6641584554839210524696)) (node (node (lf 6641602578041397330052) (lf 1071984267280367720) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1071971074416656582) (lf 3457357) (lf 918844280247222300))) (node (node (node (lf 13221666949) (lf 7822257255745224917044) (lf 13221666949) (lf 13221666949)) (lf 8707709976289488486564) (lf 1728667) (lf 927848736225869854)) (node (node (lf 87420906365063) (lf 6494019602851450667020) (lf 87420906365063) (lf 87420906365063)) (lf 12013854871) (lf 128108407095464) (lf 6862945479326081286160)) (node (node (lf 1677893641) (lf 134153170223166) (lf 1677893641) (lf 1677893641)) (lf 15503843527) (lf 1040507) (lf 7822230218754297856024)) (node (lf 26940786663433) (lf 114912858284177) (lf 3391835) (lf 6862963501421172195358))) (node (node (node (lf 92919001325703) (lf 7822347331036307374138) (lf 92919001325703) (lf 92919001325703)) (lf 11142328850567661961230) (lf 1040479) (lf 900827140340645946)) (node (node (lf 10035389090457605750796) (lf 129751902421006) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 11585104749883086422042) (lf 130307833036972) (lf 7822257235954015617040)) (node (node (lf 12550627467) (lf 8707628904894762926116) (lf 12550627467) (lf 12550627467)) (lf 1663051) (lf 3375377) (lf 810734797835190300)) (node (lf 92919941079177) (lf 134705007206549) (lf 3473789) (lf 900806795349000222))) (node (node (node (lf 11476770955) (lf 1071986467847127148) (lf 11476770955) (lf 11476770955)) (lf 12550840499) (lf 1925283) (lf 684626310076760080)) (node (node (lf 12013756563) (lf 93469494558756) (lf 12013756563) (lf 12013756563)) (lf 12685058221) (lf 7315726417) (lf 837753097467166744)) (node (node (lf 104464276209806) (lf 1044938479454978096) (lf 104464276209806) (lf 104464276209806)) (lf 130306155323533) (lf 3522847) (lf 900814488306286620)) (node (lf 837764100167843978) (lf 1777815) (lf 900827137522073616) (lf 810740300359565352)))) (node (node (node (node (lf 7158066364012550996100) (lf 7822257251347178405932) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 130304007577771) (lf 1007709) (lf 98966985670684)) (node (node (lf 918813498284261508) (lf 6493920523659648335884) (lf 918813498284261508) (lf 918813498284261508)) (lf 103915996881045) (lf 15638257863) (lf 79173293146128)) (node (node (lf 2080579607) (lf 134152230699056) (lf 2080579607) (lf 2080579607)) (lf 97926681079912863791333380) (lf 134706416615604) (lf 756688308737998872)) (node (node (lf 8412526040113556504708) (lf 8707908142365311565886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1712209) (lf 3457359) (lf 954875276826345500))) (node (node (node (lf 11208302727) (lf 900818889976905780) (lf 11208302727) (lf 11208302727)) (lf 8707709976289488437388) (lf 1126020867216195738) (lf 878296496611885096)) (node (node (lf 113810124955783) (lf 8707655913298387664908) (lf 113810124955783) (lf 113810124955783)) (lf 135252682358950) (lf 15906726059) (lf 756683910691487760)) (node (node (lf 84122707067016) (lf 130855843250256) (lf 84122707067016) (lf 84122707067016)) (lf 99135754527527676485877828) (lf 16846250171) (lf 837753102030815256)) (node (lf 57727112241161) (lf 14027432081) (lf 3375473) (lf 7822194193255813709854))) (node (node (node (lf 92919001325701) (lf 7822338331533634011208) (lf 92919001325701) (lf 92919001325701)) (lf 401453) (lf 14765719760) (lf 954870335869190202)) (node (node (lf 114908697059469) (lf 936852086116188174) (lf 114908697059469) (lf 114908697059469)) (lf 105015911211163) (lf 8523735119) (lf 7822320286348798918672)) (node (node (lf 1279072873654468628) (lf 8707664933691781955620) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 13893197963) (lf 3424537) (lf 927828389891653660)) (node (lf 97318121808009) (lf 9003002018649834406036) (lf 3383707) (lf 927828393113272350))) (node (node (node (lf 11476885643) (lf 96766150443016) (lf 11476885643) (lf 11476885643)) (lf 16308986035) (lf 7315693637) (lf 6641512492847125954576)) (node (node (lf 46731190542357) (lf 129753378816036) (lf 46731190542357) (lf 46731190542357)) (lf 8523341883) (lf 1657385143260282928) (lf 954846689523630104)) (node (node (lf 1351843) (lf 8781505959779352690736) (lf 1351843) (lf 1351843)) (lf 8117504253868195217548) (lf 3457327) (lf 94566456066076)) (node (lf 1053944578863022218) (lf 1630359) (lf 107212048416784) (lf 7527172394363048755240))))) (node (node (node (node (node (lf 1335429) (lf 7822338313941447966760) (lf 1335429) (lf 1335429)) (lf 24741897609229) (lf 729173) (lf 878304192119652376)) (node (node (lf 42333143965709) (lf 129751499767816) (lf 42333143965709) (lf 42333143965709)) (lf 7852171315) (lf 15638241477) (lf 7822104113566684741648)) (node (node (lf 117110136283283) (lf 130853024677926) (lf 117110136283283) (lf 117110136283283)) (lf 12819325087) (lf 16443662515) (lf 6862900447727854010392)) (node (node (lf 99517413531813) (lf 1062952878098710578) (lf 99517413531813) (lf 99517413531813)) (lf 1695823) (lf 3293509) (lf 954862082686615580))) (node (node (node (lf 10000343173) (lf 900814491930394668) (lf 10000343173) (lf 10000343173)) (lf 97318390243469) (lf 614427) (lf 113262784528412)) (node (node (lf 1171471) (lf 104463000387596) (lf 1171471) (lf 1171471)) (lf 1098981675319574692) (lf 1908841) (lf 7379409277394614468624)) (node (node (lf 10671546515) (lf 15570796648) (lf 10671546515) (lf 10671546515)) (lf 7822338331541218279556) (lf 1040503) (lf 7600833261072361553944)) (node (lf 1035920284480454790) (lf 5436465169) (lf 3424597) (lf 6346436652957855711262))) (node (node (node (lf 7305658333200028598407) (lf 927840487741177908) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449485327) (lf 761933) (lf 918841537910636588)) (node (node (lf 927828394321764486) (lf 8781587004781436207116) (lf 927828394321764486) (lf 927828394321764486)) (lf 434217) (lf 893005) (lf 7600833256674315042832)) (node (node (lf 2080612379) (lf 130857722298476) (lf 2080612379) (lf 2080612379)) (lf 114912455598217) (lf 208915397443676) (lf 7600977376260437671960)) (node (lf 7046766629) (lf 1728707) (lf 3408249) (lf 7600869293167915466782))) (node (node (node (lf 7379382255801213173892) (lf 954875279644983372) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288670225) (lf 1876131) (lf 954875284275494988)) (node (node (lf 114910844559497) (lf 129752305074196) (lf 114910844559497) (lf 114910844559497)) (lf 9224227824150620029098) (lf 16040935630) (lf 7822347307946563190800)) (node (node (lf 10551960965571011592206) (lf 8560081975002093977638) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 59928551661581) (lf 3490077) (lf 837761893560287260)) (node (lf 1044931881915957384) (lf 974919) (lf 3539327) (lf 7527046293573482151976)))) (node (node (node (node (lf 1335431) (lf 7379508371979579588652) (lf 1335431) (lf 1335431)) (lf 59926672416805) (lf 729113) (lf 927848735823216664)) (node (node (lf 112709673787531) (lf 6493992579054663139336) (lf 112709673787531) (lf 112709673787531)) (lf 7852171301) (lf 15906676901) (lf 774698303697944592)) (node (node (lf 117110136283269) (lf 129753781469226) (lf 117110136283269) (lf 117110136283269)) (lf 12752224432) (lf 958549) (lf 7822131139562495524888)) (node (node (lf 125906229469349) (lf 1062963873886077008) (lf 125906229469349) (lf 125906229469349)) (lf 100949364644900102929432590) (lf 3490121) (lf 927843783054671900))) (node (node (node (lf 11074117765) (lf 7822347323339725979692) (lf 11074117765) (lf 11074117765)) (lf 130303739076749) (lf 1810635) (lf 13087260700)) (node (node (lf 5301854223) (lf 6493992581253686394892) (lf 5301854223) (lf 5301854223)) (lf 12819259559) (lf 128108541542600) (lf 711647914417700880)) (node (node (lf 1237127) (lf 127556100358206) (lf 1237127) (lf 1237127)) (lf 5302198343) (lf 958569) (lf 7379508360984463310872)) (node (lf 22542605918217) (lf 114912858317001) (lf 3359063) (lf 7527028273677414498334))) (node (node (node (lf 40134926016521) (lf 900822188511789114) (lf 40134926016521) (lf 40134926016521)) (lf 4228177935) (lf 1810637) (lf 927848737702264884)) (node (node (lf 26939175854093) (lf 96766553096206) (lf 26939175854093) (lf 26939175854093)) (lf 34638576115755) (lf 130307833233612) (lf 7822230214356251344912)) (node (node (lf 10671579275) (lf 8560036937906308562980) (lf 10671579275) (lf 10671579275)) (lf 7969930299079227113608) (lf 14093884496544365527102) (lf 954846692342661144)) (node (lf 57727649128457) (lf 64327135043605) (lf 3391869) (lf 837756400565698590))) (node (node (node (lf 7379454317793767399556) (lf 1062965522348212272) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 11879653521) (lf 1892515) (lf 113262784921678)) (node (node (lf 936845489248239752) (lf 1098981673104474132) (lf 936845489248239752) (lf 936845489248239752)) (lf 12685107381) (lf 7449976881) (lf 756688302966538264)) (node (node (lf 86441664369572064459407374) (lf 8707655929791062081578) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 130305886871693) (lf 3440927) (lf 92367432777756)) (node (lf 102815948431499) (lf 1777875) (lf 774708755769425936) (lf 7379508369780556333096)))) (node (node (node (node (lf 1597579) (lf 810742499382820908) (lf 1597579) (lf 1597579)) (lf 11068532859376786243596) (lf 1777865) (lf 107212987154460)) (node (node (lf 112711552868493) (lf 8560081958509419560968) (lf 112711552868493) (lf 112711552868493)) (lf 99517816152213) (lf 9003074085041038983332) (lf 918813493921284112)) (node (node (lf 954862087049461892) (lf 127555160834096) (lf 954862087049461892) (lf 954862087049461892)) (lf 1663171) (lf 134706483601589) (lf 6862945483724127797272)) (node (node (lf 8412526040113757855906) (lf 1099005865044639848) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 936862535504150670) (lf 3490125) (lf 927851479636181020))) (node (node (node (lf 13221798021) (lf 837768495193604148) (lf 13221798021) (lf 13221798021)) (lf 8707655931444491223180) (lf 2056395) (lf 954870333990141982)) (node (node (lf 113809185431687) (lf 846770197829599244) (lf 113809185431687) (lf 113809185431687)) (lf 12819161239) (lf 16040960235) (lf 7379454313390888255504)) (node (node (lf 10330573011789929414664) (lf 129755526299716) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 8486430125394151096454) (lf 1007675) (lf 810731504266543128)) (node (lf 57727649128487) (lf 14027448465) (lf 3490139) (lf 7379472335485979164702))) (node (node (node (lf 110511187370119) (lf 927843786276061242) (lf 110511187370119) (lf 110511187370119)) (lf 11142328850567259275278) (lf 778271) (lf 918841538850160698)) (node (node (lf 10035389090457605750792) (lf 130851414065166) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 103916399648939) (lf 1067481769849749676) (lf 837748703984304144)) (node (node (lf 837756402512576650) (lf 846773497975144484) (lf 837756402512576650) (lf 837756402512576650)) (lf 5302231115) (lf 3408145) (lf 837756396002066460)) (node (lf 128104447402149) (lf 134704470204565) (lf 3506557) (lf 7822338308443889827870))) (node (node (node (lf 13624254603) (lf 1099009165123027054) (lf 13624254603) (lf 13624254603)) (lf 12148170899) (lf 1990851) (lf 5829855753602429288464)) (node (node (lf 7748434236364146507923) (lf 96768029491236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103916332548268) (lf 7315726385) (lf 900803493189877784)) (node (node (lf 104464276177038) (lf 1062952877964492848) (lf 104464276177038) (lf 104464276177038)) (lf 130305886822541) (lf 3309861) (lf 918828887084204060)) (node (lf 1053944578930204834) (lf 2023635) (lf 918841536031588368) (lf 7379535391378320605224)))) (node (node (node (node (lf 2483134469) (lf 837764097147093036) (lf 2483134469) (lf 2483134469)) (lf 95119232770189) (lf 761883) (lf 107214463729692)) (node (node (lf 7527046280383705464964) (lf 90169349013516) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 134702859460773) (lf 15638257831) (lf 6198817656675055681552)) (node (node (lf 10268893331) (lf 12617924658) (lf 10268893331) (lf 10268893331)) (lf 97926681115943859833552900) (lf 134706416484532) (lf 6641602569237720039448)) (node (node (lf 1368103) (lf 8707908152260916215888) (lf 1368103) (lf 1368103)) (lf 44535523156041) (lf 3490127) (lf 112158642372636))) (node (node (node (lf 13355786375) (lf 7600977391653600460852) (lf 13355786375) (lf 13355786375)) (lf 3288686631) (lf 1810525) (lf 878304193193394216)) (node (node (lf 711647915559436422) (lf 9002803818478277361676) (lf 711647915559436422) (lf 711647915559436422)) (lf 135252682358934) (lf 16040943787) (lf 6641602564839673528336)) (node (node (lf 118757524684948) (lf 134154378182736) (lf 118757524684948) (lf 118757524684948)) (lf 99135754527527676485877768) (lf 138004951548090) (lf 7527172385566955733016)) (node (lf 3288670245) (lf 14027399313) (lf 3441009) (lf 774706005782396958))) (node (node (node (lf 92919001391241) (lf 918844283602698312) (lf 92919001391241) (lf 92919001391241)) (lf 3288670225) (lf 1892581) (lf 107214866989114)) (node (node (lf 114908697059465) (lf 8781587005880947834894) (lf 114908697059465) (lf 114908697059465)) (lf 138001528610987) (lf 1040495) (lf 900799098767605776)) (node (node (lf 1279072873654468620) (lf 1044938478649671716) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 8634004080183119200394) (lf 3375389) (lf 954849988058529820)) (node (lf 128104984289445) (lf 9002984002601856041108) (lf 3408255) (lf 954849990877544478))) (node (node (node (lf 13624500363) (lf 12617580552) (lf 13624500363) (lf 13624500363)) (lf 8929061900174174208146) (lf 7315693605) (lf 6862873421732043227152)) (node (node (lf 46732801155093) (lf 130852890460196) (lf 46732801155093) (lf 46732801155093)) (lf 69823216705567) (lf 1657385142991847472) (lf 83571339657240)) (node (node (lf 1368227) (lf 8707800048277673082928) (lf 1368227) (lf 1368227)) (lf 8707800064226900869260) (lf 3359035) (lf 837768490630152220)) (node (lf 1417261) (lf 2023575) (lf 107212584484888) (lf 7600959370658021179432))))))
set_option maxRecDepth 524288 in
private def p17988 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4743b1463d860218f2539c5c70a6129c60868a6494df115c08e81688b0b172c2c545698b0a15a22edc5dd0bb629b629c8a6c941311142028a0894db0bf4511c4551445169629c84550b4929ae04a801c94bb021c0af4a53865e0cfa526c2c7057928661ce84d882b711240ad49fd8b9616fa4e9c3b3096527260c089c88aaf15842ab45ab8b7616aa2ccc5dd0b3126ce012809a8fd7115429387ea8fdb06044e947eb89be13fc2a887e5945216f23f1c429083a05723f0c3c3080e0404289844507a50f661e283d8894b0f1425245c18b8617023d3c5e30afb170c2be47638a6e149c3584713878a2932358c2ff0c7b11544d9463b878603f452e45cf821e041c00e4179825a05440bc45a585fa15322b9c4a9067d15ae1fe83fb057d056e043815a87bb110c2d242bd8c7618f43b182bd0fc605243f0857305ee112c29b8a1913fa1c4c3f387eb09b211341ce87e50d620c343f6852707ba1e9c17f856b136a244c2ee80cf0abe057a1eec3c5025a05dc05385cf0a1a0f7408782931486010415d45cf8a4e1154207844b0a8a173c2eb85d10b76171c2ab85df0ace14c42a5815d09e604d406b49fd8ec60af43f181490fc22864225863b0c7a0494529813f0f4e03e44fe87ec9433104420c87eb0fce1c4a3f4c101088a144c50447e18ec60af43f185730fda0bf44904573857a1f8c0a482f9060a1fb43d384550a4e14e42b589b50a9a177405480af0bca157c35887e90b760edc2b984d902d21fac08d811d088a1c4c20c8a61027d0af651287a7028e112c15e82ef0fc214443f685350a8a175c2dd856702ba291c07c81010e2629943f542bd860628643f584d9089a1f94138830e85770aec1ff82bc943328943d38a190e26112c22b80fd0b4a1fb250cc44b144a1e9c0a38457024a106409f80f90fda14d42d287eb021a1f842888a1894d3159c2dd85d68b4b14d429383c3080e143c2d24a678a6e14442a24a49949214c24d9c9b302d129960928415027d15ae29c856a94c710c421982e894c303e40ae4a5f8786297628783d28fcf112c207850f14611f964e283bd0fca12cc3f384d514b712a4263894094b3049452bc419027d282e2198a0a8b4b0f4c2d285ab0ba216ec2e385df0bae14c42a584eb0a8129562cf85c680a7016c029801c94a704b44d68419028204fc17b8109148928462938a108b0317442c045af8bba16bc1f64a518bc616762e1859c949f021c4544a4d821a0f72525c4550602288a2b5c2ff029615aa524c3e7067d291e07d815c93fb051c29a82ff02ba27f42b54a45860a290c01c817694870c1451589fb029a0072520c4df09fd27be1e289ee8aeb16142ba4a3f925a0a3c47c4a3d889e0ef422e49ad860e26b22aec5cb0ab928ee2e885cf0a8d28e600980a2946f0f1422883dc946b0f141ee43d986420f62519c3c507b127fe0a4815c80df051c08e89ff02d101b6036800100dd28c607e8a0987862822517c27505c928b629b85448ad711542b54a2b860a282e09681728ad715ac2ed8a0a941b28342d24a298bba176a49bc9b7126d289e13a82be944b0c1c09689ac9433057450c85669447137c2a74a2186620d4a50fc5d10b9d28762e985a707a5286e2d58a198b76175c2a24a1789aa28560438a13898e22a22d3c5cb0b4d284622a853514021534507c5cf141b17442ef455b8b4a17442ad4a0b82d20fac2a64a0987a6169c2e5856302b9281e092813e940b14342a24a038b7615ca2b0c5d10ac1280629a854493ff05742b589fd8bba157a4fdc14f02e506160118184894b114419083da89471294251840093f312fc27249f787fa0d3a111c18100ea088c0fd436f86de08ca052c07d087902860508003014927d625e81f693e3060c4f849f38922147225bc4b7047527c6079829b139927be22683dc8b7301ec0fc458786220d9c18f43798b72161a1b7c36f06f210f24f6c46b08c612c24f5c03507ae045a4dbc035136d27a625b84d093cf05540a9801c93cb03cc08849e3891e13424f0c4c108790cb6189832c93bf011420049dd8082069a4edc17d006e12540cd49d9893212c225dc4cf097312e425d843c93af12dc27241a588f600740d2847b003a14ac09782c2939f141c28e41d383a605f44ea819908be11844e749d58002000c0d3846903f1274e25e81f893a30c4c01b84950651273e0d3800b03f10e161fa82c286ff0e14217837e939b141c13f49cb898601fc0fd49c9897e07e226cc44d08221172118c23109ab135423084d8938f155442dc5dd0ad51b8624384ae818f10e41be40c5818a002c06346d98dc20eb41d486d88dc31b8436c83a10db51b861d583a710b51b6637083a30db112260f381e3091212ba3d6c4a909561eb22c6c5c30b19271620b83bf08b9270e2548708896b12a43e144b3896a117c25949c1878a104420041ab836e06ac44849bf87620d641cb49bd898207e24ddc53d0a7611ea4dcc14f003926de18983d709220cb2386c0a9015a1c3220dc41b0281167e2e885a48aa7056c2d385cb0ac513a62a9859e87330ecc198839889cf13a423484e6936b115c0a5853902d626ce2a689b18ae616ec2f2443b82920b420a1c4c3087904f60a183f502790b9e16c807d03f50b96173843b05c926be24284ae935b05440b949ab89e213b44c949a980e601dc21e49a782f606124d2c02d0139) (ReplayFast.packedGroup 6 0x442218c43108660baa252c4130949090e121890696d711a425749b9805a00c41ed40b1824e02c4095c12702ee05d409589b896d301c40614b6784ca24625b2c91f11ca0a2447c4127829a049c0b945798af20c421c6c35707190356054826301a92d8e203840b0e852d86270886896bf115422986e896bb12a441e4b5b828e29ba5acc4c70a8d2d5e26385370a8d2d561af843c958302bc560816e885710ac2eb449d865e127250dca1b07a52d4e06483b7017d2d46266854696972d2c5a98b5112d92d4e100820d116d2d4610388ba9697255c5a58952969f08041078970969b08244bb4b4b840622c256bc033033b124c0ce449d809a2b5a24dc49d09361002145c28b12592d2650e8a00968f0ba44de82e4968b000c0fc428b923e0a2c47c4225844a1fb25a1c26904792d060a4844b02bd2cfe032812508352cbe597834c967b14d417f8a8d141e153208cc30305de09d453141158232001408a4b3b823a2ce60a3863c8b5f149c18085ae966f000c0334b35805e026a599c4a71483098c520405980b200720a8c30505de0542598c5350169278e25e89e295832b041c74b2f80560cb2596c31708792cae249851a96530f4418c837c964f0474592c5350a4e2ac2591c2630152035a590c4c300fe07e2513c3f507e60c0c5134ae981562ba41c64a458a6a291258fc0ab02cd2c760a582fb14dd160e26387768af3160c2bc40bb829e02ec0b84b1b898e2c6626a892887cb102c1978453028e02ac1c7859b0b422bf42ba83e502cd2b9e2c785d68a9f137429a8a2915ce153c05382f902ed2c5e4fa813c962b051c0b44b13866e1002588c5cd0a8117462e8836a8b2f165c2f24a5594aa14c2587c5370b112bf62c283ed067e046c57e4b0d824204fa585c515020223ba576caed02cd2c2624289af160f11ac28e4b058a0a1472581c12300d12c06038809a95ff049457ec04902812bee198839495f304940a047e38ac2287c3f14a3788a228dc1ed850d06320cf257bc42506d52bd62d9858506790ffe1ff813e816f02dc00e4af380be0502578c38f01a213fa285c27d0a152a7e2c285b3153d2bbe090814095db0fa41c54aeb89ba0e3c1c683e915d3109c0b34ae794521664572c53509ba152c1f3838e95c700f40f24ae1863214345194adf89ce22aa50bc0a1142d2b7650e854095b70e24528854a95b327d40f44ad7823a02ac09b855d0b952b5620b845c95a70cbc0558ad30b95156e2ad83d295a7161419f4ad1881a14341f083190a5e0d02567c43707052b36041838295970dac2ca8564959300e40334ac78a6a2af62938abc958b019c561c00d02212b062ce8570957f14d42a54abd89ba152a55dc37b00620caa55cc02d013514f629482790a1505e62ef8a1f151905460a8827502f20ba4172853d0b712ade2ce838c956b14d4559c5270a952ac6054830102da26c42a64aaf804e019a556c01302212aae012837c955312144d78aa788d6146a2e5c56f0b36172a552c53914452a8e197838a954300ac1934a9f8a1e2a762548a489537098c06b4a99891613423b1c071014504be09787628aa7112c07e85530c752a5e08e814702cd17161c484fb09d313a42e24573865e15ca54ac5270aa11f8e3f185449527131c27e4a918ba61512547c4910651148e1ac83948a3f148c231851e8b5f29bc50185e50aa3137c2a8433b867616ba546c44b1459156e2ad8136951701d4051433d867a14c2544c56102b918f629385350c79125601b849503390cf61f3833c950f0d5c1c44a85852e075c1604a7f84ea0aea523c0350651291626f854a870313141c04a438a6a292a518c331069927d6013802b07b52756097803f080126d6263893a8ec704a400e45dd86d20e242e8c5990b21172e2298a7e8b9304b452145c3825a2912037c45700dd16ee2228a308b6f052c3b145b58896291a2c3c2ff13690616240818488fb06044fa41b588fa161a0d5c1b503550c760c089d482d7115c0b5431186220c7218fc311063d0e2e229838a87a70f0c1e943d187860f422a6c4550a9905be22b816e82cf115c0b3416d88ae05b22a7c4550a9d152e22a854a871f114c1c7438988a60e221c6c453071910ae2dd842a8acf16ec2b3458f8b76163a2cac5c30b2915ee2e1857a8ab3170c2ac43ed8b960fb22d9c5cb0b9116c62e885b08b2717442c945898bba16ca2bfc5dd0afd160e2c18588885716dc21545b38b6610aa2d8c5b508550fb62d883ec8d6314e40a586b09507121428e416988ae05a21ecc41308a20f62540c12102e5154622a85508b7306042dc49dd82fe27724e6c183139926f60c089bc833b05f40ce419b82fa066a195c3130655142e1e4850a85cf060417340f7879603da0cbc17d032d06660be8198832b05f40ca41f5830207d20d3c17f034d0f861e283e087b70f141ed43df878a0f7a1afc31706bd0c9e189832694eb01cc4d2432986260ca219bc315066d07f60c081fc83ef06040fb41fb830207ea0fcc18103f109fe0c1827e860f105c53a4179860e05e24e5c1811395074e10c81d294ff059c213838a94fb0d641c04a7b890a146c23584b094f30cc420040b58a2a02d24fec44b13fd162e4fe858a94ef175c2cbc5bb0b2d02d61e1844b016928762d585d6816b15140808a1c816302c405a801c8c77103c225863a94eb113c1dc845c8ec7)) (q (ReplayFast.packedGroup 6 0x131c22580870756057c1a9c5650ad216542ec8352927f24ec5d9893e965312ac38b4a5f8886297a1aac5ab06aa2ca2607c4ab09521ff2606c09701dd2eae22783b11756148a605c3b108b930261df84d886470c8c5d144e989fe13a41c74c078952249a4f9c3db13e628d2602c5c10ba90cf61d4833c928b12a44a24acb810e2b2c52e4871881612a416841c38952070a2d4c31b0b510cf6220831b09520cf22d4c40708820f4204fc21f013d1636054830110e10cf6205833c85a3149c0a582ff0a72288c2ef85e10b0216cc298828705a10cf61e885a90b3e16342e3833c86bf130c1af4c0389522502600c50f17512ffe1f5816693df10444f74bfd882e0cc41d9834e97db287c2a14b2f8a222fb22aac55501ad16c61d98331082e2cbc20e43e387c616c25fdc3190a1a2e8a57bc44715ed2fe6287854497ef07ac119458986ae16642c483e3150d2fd623384790a392fce0fe8236960f117c5834bf188ca11b4257449b893612ba5f7c46d034d2fb62878848835f11b418a8473062e06ba237c46708de05fc0be84af03c92fae01c80be97d30b0c15d852904fd1c6e17f8738809f1c6c027868697cf00cc0cd434b869612ca5f2c0f304fd2f8e2548bdc97c327445d14ab1823a2ac2547c41113de2a3c56b4043834e010c15f4329868e27d41944bdf84ca022445e49cb80fe07f24d7c9cb0879127e0f481e3093e26ba5eec2630fd52f6e3f2850097b3061c5a141b7895606da5ebc80d04ce1baa52fc40714bd2f5625e84ce97a7121458384b08907120c2578469099d2f4625e81fc979f0fcc1fa82be979b141429f4bcb88c211c428e4bc997762dc25e3c5050a7e11845824ba98a6a2ea25e2c4c712912f0e23084710a352f064738135110d2efe0df898297672eec5d94b11823a2c7a587c537161e2c425d4cba915292ef611584d49777118c23884ce961f115c58740b7809203b204fc075013d02ce05980b69773131411c4bb78926066a5dac3630bbd2ece245851a96a3143413982a895c72b8c0f44af78a6e2d421c2c3f307092b8e571806694430bfc552435d86620d721b1ca1f0b3e111c203850f07a20d8c5d948bf892614721b1c3630a8122760f682d28d63047435846b7895212ac35b438d875613841c684e915250e36270838c883b105c1d98a2086a7151c20e8af680b3105c1d98331069a0d4c015805890eb1444263854290e3216c514816b0852288a437c7bf106202ac36543cf90de21c4279887481270234049801c823f22fc1e7889c81ef047c07b43ff87e60ffa196c353069e121c1964bb3878611042d846298c5218ac00e41bd895206f2587c14b161d2bce0928af2912b101c44a4bb18a4e14e426e8ada8b8b131c25483a906ae0cbc2e24baf882e0ecc22e4bad82ee05d41fa843308b92eae1f8845c97370edc22e83f107ea0e5c21c8170971712ac254871896c705fc5c54b57888e2d5a52ec44914b9258e1488962969b08045a643d789220f5a051c075014506d62078b62830b01ec0fa417b82f60612010c02103690f7622a83dc935b04844d64ad788222e6a4f3c2a315ad1fa620380b4831f09d40c7818d13cd0d0e01f8343066d17761ab85dc816b1fa421480b49537013454d4a1b8a2a286a323c4c70992191a5d4c5df174f287c2a045978742165a5d2c5df143e28025d1c411089a28ca0d8c31708e60c5423683b703612e861898317089e0ef41bd4b9f86260c542368465082e0efc1a6834f00c612c25cec31308ee119420a83db1466043428e4add943a150a44ac50f15b9153609c8400836313941ca41af89ca0e6a0d5c1b1035e06ac4a781c1112905a617f854d07d605a216ec2dd0879223e4478234835f06c444b8959035e259a4f3c2bb0342068c4f389bb05d1162e1d18a530b1614021aec0b306ba0e5a56ec44315ba0f4a549c3ab15252e6e22683da9733021404387b887af0f5c19545bb881216ea2a4c2651731150e2a1841d0a912e6626484fc972f0ab424582a50a0e146a5cac2fb0f7d06660fa81f700060662112c07504492df60178b7c833311840cc4b9380ea07d2537c14b14dd2e462c28a52971f009c0344b8d807a069a5c5c1a7002211ea5c4c4a113b9258e1468962970f0bf418087b4970b01140208396970712f410e85b8934f007c4d34b7b883228f24aec28d050a25721a4c349090e00ac195407981e201e400e4af5825a0c140bb4977881612a457a48939176255c1098976911f07dc0fe807504792236015848706920ca2269c4bd091e088426944f7928e246c27b89428147087c01780a2839f12a431141c983fa08ca0e1c4ab100106f62558768836f12a43f741b18362070c0db81cf111906c60de81c90362224a0dec1bd111d25c625582bc916f25c45bd88b7041222c25bdc20b16f525c64618961040e25c25c0c0030026044a5bfc001001a044a5bec48f03311b4e04580850da52dee1098952837b06f44a64b798026045a5bbc9a91372026a20fca33022d058e20387e882b3056420f816296eb01d404e4037806600dc1ed4b7388ce001c23c81110a3a28d2570c4c9098e20422c9c4470b250e2621283888b2714d42638411089a13641ce8357158e177c2c98a1f06d22b842a0459786ae13741b585970a952dc6245851c96df104422689079466241c51a4b6d946a28cc0798907806a) (ReplayFast.packedGroup 6 0x14bc4a048f58a221a42450c8f51142080444f48f5841a080c47a4a918406242a543c1ff09a929de0ff80a0949729a44fe49b18aea179c2b8859d01562b920b5c16b1362292a537c91314370c344904a0f865e0e941c749cf94ee151a209c445082526ae2d38429152104ce56880f9026e14bc09949a794d205820b5c0a902d5227617e85df0b0222721c0c15f0702151a4c8cc3f0abd0e461c884e6931b263417d82fd0f6126363d583010ff5124e24982e50532273a4b6c121083525862498aec92af060c0bf82ba92a71d9c3b78301144a1d424a8c301149626c458a490984ea0c0c53f82e5054e24060e9830e91af01cc04e4015801e005406146eb81f2286a09fc1250586050409f803d171d13a605684e88dbb1b7447b420b84162542373c45f185d1b76484820711451b565e18a988d9f143c28887c884630dd411846c988322bca27ac4f513562634275898e89eb26444ca84f513311aee35d8b4f169a25b235dc95712c208144a946ad8a1e2a3450e8a5e8d37149c6168a208d0f11fc10989a68a5b102c1d285850a5a294a2fdc4dd17362b1a2fcc4dd074e14d454985bd0afb16645148a8707ce152a195c44f1815063e2258c528213063c367832b031e1b3c34d8511021226b4356844b0dd62e94521418f82120c0c1778a2704ea29fc0c7812507330afc0cfc52b03b1063e08482ef060609d42fd8687033e0a9c0c785f8833f067c12bc45f154d067e343850d0212067c51286ac833f103c084830314fe067c177827505ca1bac29381eb13f20c0452184df0bc2178c2d9857d0a62095c25480a7015e1b741cc86e686ff009c08b41098d360dfc35d86d50dd61b2417e810905961a1a467ca6d141e2d5a1bfc69b06fe1b2417a86eb0daa14e4134830f060a1ab452585df0b02158417c818702922d04169808317ed23361978ac08dc70bec2258537029229bc2b685610b02287c5a082d30416151a364c6c90daa14dc375869b0292112c46684cd0dc5233629386d50a6e31542e68a290a962b1c26d8bab0dcd17e616586ba8aff15fc46642458932091427244b18a0e010a1bfc37f0d5a1b5436786eb0a22149c59e869a86ff17ec2fc812d060a106c367832b85921a1a084c6d50292112c46785370dd62a542ef85e30ac2160450f85c108760b4c5338a8d0a8e09cc0f586cf0a1a131415482a701f204240c3819302c21aec04184b104b2137c2558b5709fe1b8c1ce837f060e0caa467c6d505ea1a6c367844b0a6e299c2e68a2914461baa44ec1491139233629b889c887714dc21d44b184720a7411b441b8832106c62d4045808a069a20dc07902e5015e091805708350ed622689f5151d0a4604880990039094e47282911259013e02783b500a2012c36e404f809e1d0a122c4610961090e122891b0486235a122c245048e094c4804245919e09144664c5781f22962626c03916d130fe2cc885b028e313205cc3b701712c0e09f8b03027903c6078815697cf2d5c1ab83c30855281650289ee80f3050409f8039004e01e21e5c3cb078a045a1ffc477001209fc08b83ff057d2e6e528838e962702540774aed85462f9a449c07b03f920064498800826710341f48133067d1c4e20a87128b9f2acc26385178bc6170462b41f386062bb413a82e505760a9415381a30342173c28c851703e611ea576c303031d22ee2af85cd13fa2a3407c8c3e912722ec449820d118522ee109820f117520064b08801112528c62518b1287fb166442d8aec875f0ebc518439781e2044205cc0b9173610bc219839707fa05c262dc12102ed2cae59582a883b30504187803d03b2069a62ccadb16ef108457e4b738142293a021c2bb08d614a4021406f81fa01ba4e5c59910b62ba207bc15301ed142e294850a8987130c4e543e5874a0f9257ec40b15f928de2058a3695e30e9c578418f82fa063a596c3c516ed2a7e00c8b729163101454f455b8812156a0b4c14b1452216c29c81689003084445843b58d760134400435d8a6a151a04fc3b506b900be017809e878f0f1c5964b2b96560a9262bc4a909f503de13d80f698ab14dc629c4c90a8d0c9619283da98a302ac575425584c602a418084df04a92ba60558ae8953b013454e4ae995d20fa41c7438181060e0254dc0a91535140626482650a01236e13384ab11b5313e2878530989b0d5c576c0ab15d9312e62585de94ab29541e947eb84c21faa196c3fd065a00d41a74c0d8a620a440ae441381fa0f4a135c06304d630321f0ca3507c2104c4e84c4b8b020b4a624c2091215311e024833e87af00d41eb4c4584262462542c1e7150a078a621c0f907fd31060c1817f058930fe28689ee987b060c0c082e4981b0eec606416b860205aa61dc41900c22be25f6c53117da171a61cc08302c11236246848b146530de1d1832f015e13a261ac02d022530ce2648928899b112c2668c1f186329a42a34c2f88d21342616c5e1185716cc2984a0d952a283452f4c2993b60e0a29ec5170a790cce137830e81930ccc0644c2784da0c3a19ec50f0679309625486f698470174084813c98430ef426c4c1f8892022c0af40b7814e02da58bc419089a043458b8a8e983b043426c844d08322b5c51a8491065204f260dc9bf0e9913a627084e8983302140af4c178992150a60ac041017d304e4dc809c86d30da45fd85409823))) (q (q (ReplayFast.packedGroup 6 0x208e26489189043188404386568c8b111c32244ad895a294a407c313062e0ef4227837c8c5309a418743638c1e002400d8017002220844138823081e0d8c31483131746143422684110c5e149c56385e10b6611742c985310c4a0ee40e74333860a04b40bb833301850d8e30788210a6e0524189880f0896114c3398ac707c6177c333844f06c5209e229866d0c560524225867309ba2b1c1f185e10bc6199c2c2859d0b822dec1838109087e1982411c3130c22203c2ff48218c1e208429b850f104617fc54685cd14522af430a4823879a11dc232851b0a1e183c239846d0eea208a410c3cd08ee119428d88210a1e183c239846d1047138c31784dd1295208662b86ac9037025c268436388960c4c18b8561143e057c1b185469033143c327480f95ae2e8c3dcc0f90a1a1ede5258a8c885714dc229835708551dd607e86ac8dd714e455e466f95ae279c5d1464f8a8a287c539463589c2237a21fc3a7081612a4197843e8c4f18945bd85ea82af11340ab460f8c4e1bac307864f144a18d459d866e8dd7193c23b84650cda146c372c0090036296440a81168cdb11345ce465985ea2f62196c4150659193e375864f0cb21b9452c862714e203e4356866c8dcb183c32c86270eea19b437286ac8eeb189c32c831317461434546866f0bb61732375c47708ca0a04375866d0a3a0c4c5d146eb880e196422185370dd60b2452c860e8e472b4447c46e5862603e407e8ad70cd91b1616382c90e391b0e08e8b4c8c870bc426a455581160214372454f880a12a4627443f95e2294a0bcca950a1e05e2216ca2505fa1dca1efc4dd0af90e2619783a309ba0e245594399881615ca1c3c4a912850d8e2628acc865b04341ef40ff84ea0e6453f40cf81fe0d8c1838c3b09aa0cb43bb868f098e0eac49d8459019e1df2196c3071876028426a832d0d960d9650a882c865b0c1c61d845506ca1b14224832d135a1a840a383e30d8e29641d980f909b20f740844365860e30ec050842d121204844d6843f06ca206c1d3854f0abe27f407c8a5686cb0e1c0438364887f0c1c48489ad09aa2854183882910360ecc26c8642885b0c1c20c8147024a2cfc52c8141057a03e402485550d860ecc5d7842d085e10fc29a8a7915f6149426d854b1512177a2aac0ab09ba099c1d385548d87135450988288d83106457c46458742131c29a835d09ba15f42e643e38a6a149c1d08357158e13741f18ada82df02ac17f814b136217ec1f4816e8c870c1c26a841907662ebc21686430f7220ac09086ad188629e2321c0870756131c462432d98761b0434783070292190c1d98baf09b210bc1968afb0d8a1b2c08484db08aa14e45da8ab48c870c1c3218c090d8a1b2c2c986c68c870524183832d0d8a1b2c3638b5f0212112429c8be6885710ac5ab432d860e10641df806102820cb409e459f81f21ab220dcbb107c70f8c2ef436381fe1dd4321864506c61edc09089ad104e20642cf85cd14522a5417c841a8b3f112c5468a6716ae1434287880f10422094227871286c7209c07f84190b3e208c1b1839d0742117422788208b3f1dd407f859f0d86296407c83dd104a13641d88a171041167e07f853516f60edc41084d9098e209462b889486c714d43ba814708ae03fc56384dd0bbe178c2f2859d14062ba43618b7b10420d8c2c988248aa700b451c811281ff03fc391436589ba2b7a07fc5530b3e112418384d501fe131c1b2872b0a6a149c47380a10cf6021c1d58597118a0ecc39348e7898e0efc05c8727074224ea1b2c30709aa239c1b289c491cf131c18380a1149e1b2c5508109089a164c5d786c68b3f154c07f83070e4a0c1c416859f0bf3137c55a459f860e177c514859f0c7620ac45d8a251035154e183877701fe1df40678365886628aa067c527098e14d42238417175e11744e28779073a1a3c563835709ba165c2fc85e3019e2ada07fc3650ea60c1c3bb86f1088e154c34789c518121dec3be850f07ba131c5d480ff05fe04643b94553860e13543be83ab098e24ec1d9877901562b1c4d885e30b3a2baa1b2c30706ca1c943818553142e19ea2a9c9c518121ca439583dd0a1e149c0808b3d0e3e04643904365958a1efc1838147164a135441684c70d960efc604893b106603f42a9850f11ce0d9449b8948964b0c1c26a8a1310592b165628b3b0d42302455087bc958b0c1c5938908942f1354509c4c71589242606580a117321ee426a8a12902b0bbc48447238e4620543618a170f6e04745928826942f1dd44138a17104a2a8607e83dc942f209c3ba88150d8613645508ac710460ec450b882095431dd451488bb144a206240ac775102a1edc05c882710462b1c2ef859f0c7620942c98c21104120564138b3b0ee903fe40a80fe9323051c0adc99102b50c9e1938aa102792b4e1d28ad2833b00dc0ce4b4d881a2d060268ad2946312a43db49df93be28c2562c0cb16e5272e00d800902222a3a0a1c14305d9241648281c711e509fe235852b04fe0afa466c02715890f1e1d188cc864f00d419340ff81fe1dc20abc0170036055c1e3481581f620522aac9cb0aa901be222806e902b03f440a40ff81fe03ec3bd4b1586e60282576c117022210545194ae580ce002c04d4ad1989224a2560c90b040e23e2044cac10112022c33a4ac18d06021437c4aa79292) (ReplayFast.packedGroup 6 0x20c2eb856702b10ba6186823b96e208ea14cc625061a09a453182e5043a086410d8b6505160a64021835105d210dc1c1849107ae0c8429043518872054c4f5838285330c34312826904da0b9410c81ef05320ba421c828b16ca26dc10d8043057615ac60a84b70736147c583851d082213645c683c1090a0d4225bc4a1096d0a66186828b16ca26dc15d856b182a10dc582851f160e121405f841109b22e341cd83510781066e0cd8253139a001414c419b80662f94231819a8c4b09a450d898d04ff049c096817702e209fc4ee438d900601341c64623847a08cc2458bd4839707140e589588c2f0bf44c54611898e111c5d4460f8756131c1b5460d957e1f9427d42078406256c4b782071179127608a849d054d05560fc8b2103ee055421e42e785ce26ba305c44b0fc5109e5d18a4713dd0a6614c8bb686d7109c21489cf06d5091e0a48c108483244c4998241048e243444988d28c0f10444834601960200045b445ff80022b0a2fbc4b3062d15fe62a857f0b9917d60d182c28be7000c55645ed917e2f82162c12513be0b122f5c4a3058917a61638766890f121c2428a32815b02b413188d88bcf10444f945cb882a27ca2dcc44b0292269c54645a993b628ca2d0c3b106b22aec53e4595905e13744194589970e2e5440f43f987ee0fe415f43c987920f1428d457983ca06cc15e457583aa2e3211bc0e701c608da2a5cb7f034d08161f7843c84070814106821104062552102c2051166080445c4205840a083c456452d93a22584519450b828e13de29a816a817f117c23084e4802f004400b80be851f258c475828f11dd0fee1fd82c0896f13944fc84b685bb0b7c16e449d81e6044a240c8a10db911de28785a8871b12a4442432d84c60e32011c02306590ed620883b4863f120418f42218442278a209c40908250d7e2818a82835f06bc05741b1836202ba117c22f16f901fe03f835e88d3277423485b887db102c54e41a592ae06921f4c3a718a10f6e2038a54874b114c2c4438d815a0e3218fc023063d0e3e2a58a51141d0e2e224838b084e10946188a5c87171124043836b1596165421485d50a8d0e1e04384470ac2287c52e8159085203e45024363828e3062199c53b0a150cb6240857902f50c961078211113d07362288324836707340d681b3037625620e6c1cd037e071c4b341cd929a07344a74175830a05d20c6c18d05550c5e27b8313862613bc279894086272464275891682eb05d40a781f482e304b45f4415b877a2eb20abc2ef0bd902be307847308ee11b423281570a3602bc604831717e2138c270846508e6133c4a384f704da191a057c47708ca055c189851b15ae03e4336850d02e202bc0b2860f08e6005c23680110182138c0ad832d01560e9c31a432d8bd22cec2fe41cf823a25420adc0af02e2051c307839d02b60ee40e785f50bfa102c254859b0a4e30aa0e7c16d0cc61854205833282db02ac2fd89b107d22c7a0adc39d015e05c40a3860f02b604740b68b1f132215d41b186690bce2ad20b6c4530bee17f422583e282b7051c2f4815b0c19055e307817102ae02bc0b681cf0a1e11cc236846509c60c1c4a5832d06c5073e5cf83131746051c08483a70dca19cc30889b1162105b61898ba302e202bc0ab860f0dca0c4c5d180090036044c0b6860b0c02198407e88e882db0c4c5d1816d039e06d425483a30a1e199c308811d062e2d04084431788e6119440741cf97e225120b6c36108e611942678bf114b502be18980af0a1a143c5d1862a815f0e1c307817102ae073c18b838f015e1894311839f065e17fc08e83570626005c2e5838b0b4e16842d485750c56059c0b68ad71746272c0a282f90c2d0e3e0e786250c1e0e1c311839f065e05c418b85ff023a103c0b284530012005c00880c10bd6019c055804d0b9614b443583ec870f073c312817102ca183c239801708ca00442678b9f098e03042f580ab11a90c5e312847308ee119433683170a360cb62678bc4862f0c4c28685110a1e187c196862a839f0d840b8860f039e189c18380ab070d073e0b8860f08e611b42ff840f023a18bc2718535157a073c2f185e5173e167450185eb074e0c5a1b1c4dd0cd10cce1d2849c862f31442f541cf97e2114c0e7862f0c461374293832f0b3621cc1f6415788ee11cc29f83630cbe05c40b2860f08da138c26e815708ee119432e851b0a1e252a0b8c38f06c605c432f86210c0e0c5c550865c862f0d8c1c781710c0e0b24326831306c60e3c56b8ba3054205c43038317002e004416583330c7d0e3e5128316870f18bc31184dd065e2ad42f1859d07460e3a0b8c317144a0c5c1b1865f0c1e05c422786450cad05c630783630cbe1374239846d09c6106422e8171070e281a0b8c1210832005c00881710186037c577438787b619545f883868b37166c2f0838887b7271418385f314ea208445542a394660a8c1ed463190020af230bc2ef0536309c5a346018a1e19822f6c27516550c5e40d86370c2e112c307847308da18e427184dd062e17b431985c50c610c5e3368601081e0c4c5d1850d089a0c5c2938535158e177c2f08a1f0b66150429884c509520dec1dc86309037183c40d84dd0c71206e1e6847708ca146c287847308da138c4a545ed8c66185c0048017173e17b404e80871155203e5d0881b101d)) (q (ReplayFast.packedGroup 6 0x10442268c21046e0a8c13784d9076e2b5c5d182a1093e0c3c06f832588220f142738243056f0adc15c89de8547274415142379812113413781b709b20edc6108411078a0d9c01b8a8f046e0de218fcb05037508de6048c2108221134010826f06ce00dc5478299036e13641db83c501c60c7c2f98397071a0c9411b807f13c207f21c6c44d053213641ce820706a3204440b835110250c7e26c8c0918421044226826f06ce00dc54781b7076e0f1418f437983d20c7e4e8831f0bd906de2088af31812308422684d9076e008458b829906ce1044188837908aa0e740db8c0f107220fc29385350707166c26e832f18b10df62108ada836f3024610844d09b20edc0108b1705320d9c208831106f206dc2c987f3098e2be44b280e7177d0de64238b5d108620f43fa84c7081625940df81c50b1500de01b8ad8804313641db839d1842302401085350a22149c1bc837d058e0e0c22383510a821ffc2e9840b095230aa1c1c527181e201426e860c86fb0de4010851109b20edc1ce8c2108223024164838d09520e0c2c9837c871b149c29a860d09ba0df422385410ba616cc298840b07072bcc3a0437d95e607021bcc0210a22302461084d9076e1044263837915e60b240e0c5270e8e1cfc20584a903810de626385270a22303c16388050ffa102c0e0cc2b0b35008661081c1098e0de4163802086f330842088af305921d2a0e0cc09184213641db841103822bcc16483788383302426c8511076e0e740e08049058e200c405840b0952294c573854283833024208844d18420a0418884d905320d9c1be81c11806200a1bec26f01ce2be436241c18956260c44d81c112c90de63a58745051a1d321b4c9f50b850d9e22684111612121c21343619476177a1a8c4dd0a6a111c26383570afa16442e68368865b103402884ac864b09bc6108325089a302414c84d9076e0f14178823500fe0b74187432589b20edc226841118120f144e880370bda2b5c18fcba308e214140dd4311806e14b45db83e085d7119c5fa842685d31bac1ab841a853310445e4848d084d09fe5158439060a282c09680b9015e28f41de83f3188202c404a837d005603bc137827e851b13842e24287969608cc15e428583561aec15e4081885e10cc040420192160804488413b82760f2c2a6428389920a141418918850b13244874283840223f2103c207064a23f410688a8840f23dc62288a28407080c103424f829207b2105c52703db14e40f682fd18961692104c81d05fe1ef207dc10101f61d3a103c2070412084c1054209915e082445a40138026001404d424b80062de2124c03b138106ee2f9839716a906b61868918816b007c1874039920a06ec0d688fa804703e45a8401f803e0bd401c8131004609b41348131016900e6185801f05ea2484185801f05ea09a4124803901ff289c07f4039861609b4134803881ff049407f42498e3a0bf41808717144a1c0201cc98d141600e211dc10d027908a62518b8c84370bd44904219925e14bc49a40b5816a086410d830709be24ac10ec0bf13b2139c05f85b0843702d410c806d0966137c10d888511120c2c29780bf111612c428d421b809e04d41ee421984320c1c40688090042143c1d5832d10160ecc49f40b584b20c2c26c80b504320c1c1d98809065a202a10cc06d09660e3205ac4df156a137c26c839d0bc617942ce85c11406290425480b51526137c60783b309ce201449983e905fa1ebc51287f8816b137c18383b109ce1ffc49983e905fa1eb451287f6804709b413482590cf202d426c839d0d7a137c55a85e30b8213fc27e86b7060e008a05ac26904da02d201cc41915de048452b845d0616316c0048039002902d635e868d15420422004c96d0832004400480af15de02d422e419b822a147c129417b82f6066c51f89f10431066e0cd817b923e0a0c1438285125a23e44b088e4803f0c2c00f4039804e00e405ac3b300d1007e1348625003e02d451287a8816b09a400f826d0d6602d43b240f58b1a137c2de84fc816b142c3fa40998a2214d426f8ab308962e92011c4c70d71007e3128a25003d00862638808803f18941868269053202d407a8219003e0f5428f401f84d20c343128299016a026407a8219136e03cc490850d04da07fc114821d043607bc17182e1114a008460a801f11a2008c34f80870ea1008e18080a90d1a021c35e401f803e1daa010c21901f2008443688f3087a01fc127825111960e4c47f4021924624a40bd83670aee1dac3d7802306f2051c5048020845309a4186892112160934495824912062e2412588d0843323e414688e481eb09a418682e9016b094c51f80f30432276c019843115d90266312830d04d2026451f8227045208644ed831108622b3c17540998c4a0a641868507016a0b8445f823b061a02d413482990a0e22fc49080f50c4a0b3413680830456026421c8145086614344a9844b11f2057c14685650ad223942ac85d913d60e5c08b8a0106f6049420a81410d7a1ec41ce804916450c4621c8433044e30a205ac625061a02d4174c219092502d6186862505d20bac10d821d12420d8414c82cd04d2254c13d801f91f22294494828d0d0e007c23f88e50aee27ac1bc892306220c7c20280b485d30c3449082990a0e143431282cd04d214cc171895311f20a34174844b0a8a) (q (ReplayFast.packedGroup 6 0xcb41de8021101905660c78c050a91003e007844f03c22dec20c810908ba14dc183839d0762029c029804f10c6063c25485d50b82140206cc265010a106452c8af901f201240ac855701b107de182895701cd014e20c80cf1066165441784a90a4e1154197805283c307dc00781e1060e082c0d58109077a1d3c431809510d20e8c492420b83ee003c02781e0837f06fc49041e1860e033c39484a9106607842db87bc83c3033c182830f03c2042405c84e70b2a185a0f0c04d124e21fc0f084b2835705240d541f7801e1dec0fac1cb14561e940a2820a83a313741c741cb83a21e920e1c149089615fa0dfc30b122106ae29b819b8896063c5348c18809f14e444e8a6c801f013c2278b7b0832117418383b1001d0606254816b865e098c27440ad8fa61f6c26e843e814f1e943cc87a108aa149c254859b065e2ddc5d8400f815e14dc084800f04d211bc18780e705f2031405380ad10d1029e0df81f4801f042420c8af914b202bc1ce81c3171e003c07380a710c621a45eb8c370fbd029e17e8bdc809f013c136830f05f20c1405387a50e9e03743ef8149023a0c1c43484e1078e218a053c19b009e09b41878305012e0ef407580a703a2008c0b583eb0b0d05ae29c8950804706042ef844b0045013e1838109009e1e943a7809510c60eb425481ab0395013e18385390212013c17c830503a205240b581f58fa607b61d68be2809f0c3c134806d009e0bf444041d18dfa16dc3af41cb8e9e218c43486c30fbd071e51087a4838b0b2438741b7859a212439a827f0b6e1f220cdc19b036d06fe0a5816a836f212439a85b70f9206ae18282cb0169008e2c0802282bf05244ff8c0d01f20f9c623813c8047287c2b0853713fa1514011814902be0b520c2c1491831060653687de82bf07ac0af412b825617320afc561143e057c2a38083177105fe1648786825728a42fc40e985922122047c08f14d502ce1b9823c81030b2441a400590ce149c00287d701021d24164884114560c14512814510a20bf40f6821b1055020600280e90fad016e0d68928800b0014084879d0a16219a002c867000a1e72029cc590b350016095874908322be452c8af31876201c42e82c7181e21040028865076e117407c805b0896051c29a86670cca0464081885100a602cc17f8aa50bbe15842c0816105a6020c0f5808082570474433853512a21e72088c42306f903a6332866701cf106457c85c3004e2962070c3ad01522a6c06fc9c7152d037604a8867076e03745d78863075212a449c8483136903760358859059204644244095889e0ec422e83f1137e029c183886306b212a404980b90fbe051c54b856d0ac201ac2da8859144e2122035c1490a6e112c0358867060e113c1ac83b110c6117425483f1137e029c04980b90fbe2a5c2b68561143e0e02049c131021201341d6888312722b241a48aaa80d72d5c123803d021202e43ef403d8896051c2e685d710b6159c0ae80f914b22c743a7402180920134084826f01de03b404180a70042219c263844706ae174455140218ce619c404a82410f4a2a5c3ef400587460cbc22985270a6a13742cd8adb0b8a1614210832d15fa1d22000cc090822113461080df00020a8c18840019812037c2598021036213641db8c21000a0c2c07080e701ca0c3413684d5000200f40bf812b00d603743d6809308ae303c0de84a9088e051c3ff83e3100503764c9895f04262302049c1c703a221ea035c4b3057a25c444281c511f500f660480df000a09b40358c091842008406f84d9076e00f404987ef0fe21fd43f984df0b89024e26c800501ca0c342268c2104da135445b8c090042037c0008a8f078a024c14d842708c207dc17181548127001418582ba807b12cc01c400189aa13641db839d089a30241e28003000201ac45b807f03ea07e44de843d08c211c41708427007a1472035c4b300720af2000c00109aa10441e2831d034e22dc2518351056a00f608782a4800b302422680df1842104411b803d000627d44dc80e9000a024c035808d847a02341194093889a01ac17882f505322f2c5f9406b896613542348203057a25c40e58897037e2242002c44d082200f44fa89b901d2001411b8c0901be12cc61081ab00d60c2404984d50af2080c0c282d70575024e18482f105ea273415d406b850e01ac11e808d891a2f52035c4d50c6100f611b8c0901be12cc0db8c21151e00f4007846702fe060423a8bf500d6133c15082350af20a145458800808f01fc16e403d981230845478237036e11340d884d9076e0f141208111007a2f2c18f403d83620904088803d18123084547823701be12cc26c83b708220f14083829b05420c3c18182b70486188c06e808d012604bc1fd8046848713542bc82851726200201ecc0918422a3c11b80df096606dc26c8411078a038c035800b007a2754294851d05360a8415d81b30c460a1c18181f4822313641db845f08c2138c11b85191812308454780df036e17cc088800d16a6069c1214241860a02c211bc41109b20edc2268c211812109c22f846109c6123460485f701bf11340d884d9076e30842088c0904de11bc11b82a306ce0ca44f78427006a117c230848709c607a407180df102a1234120832585ea223a120c5c309aa07dc10183250b120902194c2a30a320ca424f43679812) (ReplayFast.packedGroup 6 0x10441e28b6d0c0e0ccc19181530252050c29585ea8417112c5008a8d0f9d082625483ad146d07d624a866e83c30a4c14a89ee83b7146419141cf890e12ba0e5c10f039903de08280f6838f08fc48141439376050c23d41b78896210c0c2c0870c1e30420bfc4e110ad05b61e2848d0975057e25287b907b1050625c84d08247137c4a1411984ea28bc15d8bcf07f207c42518b628213084c45240ff8cfa1a042028b3081eb113c2d040e987620d645c281a7066a128429140e78762148a022c4010946011206fc4450b7626ac20940dd96920f4a00cc44f076229f2003c183000e00640be81130555035625189dc817b29a42a140bb88561d0205bc0bb017a0072011c53908aa0ba2007c3ad0b361614207804d0ae500360068023001e1d7c31581f6801f003406a800f000a04241d580b681b30c3445e40d581aa0364011800d001e001426383031876024c18787990f0e147c137826d0952144425984d513450366006800f000a131c17782f10c861e1c28f877b0a220c3412e898481ab00343c8800d0a6e003c00284c7088e151c2e68a29038d027629482be812b0c04040c4ab0fd501ae5ba8234807b048c0a0400d804600f44d6800f000a049418189570126147c199841914b21b9457c824b004e045c1e5800d04f6054c15d856b094601ac084809d010e2fac0d381d90aea2cfc0ed82f10c860c9c24b89bb08f60bb40a189c9164211641cd86d9012a231a035c3030576106457c86c9171900f6035865d0cb600f4073802280d7003c002808100d502b61a981608103008c01e83050172255c057896c80d7091c084403d807a003c002844900d61f3429a84c7010101ae056803c804701ac51280230f4a003c00288cf0f2101ae0078005004601ac08483ab0ebe02de26387a504c603d2035c02300d61e443af8023001e001426384470f4a02dc3cc89c506022ea428881190f0d02de01187a5001e001426383a909be145c521406b8396008e0118a2500d5025626f8b6080d7003c035870f000a131c224874f0a6a02061b08a4280d701ac084800f000a02043ef84df0a6a098c54985bd14522aca040c1090756021c05480df01a901ae011806b01021f4c04a811913890206007806b000a04740408b3b01b9020659c84e710c621a45b083bf074224f2035c339001e001403580050752137c29a85ce80d703740354023801e0014011873b119e1d3a035c869051a218a011c023145605141828a0b001e0014224806b08aa14d426680ad103a0b2429383e3098e20d442a8081175e042442683ab09be12a430640ad801e233c002408185ea01a2035ca2b028a112442c84c70a6e01ac2a388690b9a0e8427083a48047008c387873b001e00145ab85cd1452288401e4023801e001401e80230212091c28587cc8047003c01e80810a6a02b405b826d0046073c3e640238b6e008a05bcb1b000902b6007808105ea0c240564081812a16dc04040ad800a13542248535098e151c49885d70412159c26680ad028e1f3201ec00f000a21643ef803d16ad02d626383ab071502b60a48c1e80d309b4010400f889e003c1838069015a2dec20c89ad021211743ef87d3075a0ec425484550a4e14d41c187da815b01a4183800f089e28943ef87d3012a12a45138a3d08ba137c084839d014f29043f28ab480d30c1c007844f014e2dec20c810908ba0e741d880690f4a1e643d080ad0a6a149c055838e80d3042420c8a59024a0c0c57c80270126147c08b83cb001a09ec03482c5057614ac0ed81d905e202d41808218816b036441940a7860e003c05386fd0f4a1e6420784a90a4e02b455a85e10b660b2429887870a1a2052056c4db09ba2eac3d040a7860e06d400780a70e9e1d0c29a84a90a4e071439a8a27147a142c08440a7828e0c1c007844f016a28f422e8109076202b443180a710c102b60568109009a0c0c0b282ef145e09d418780c514fe074c1528b7f155e02a443c40b5944e02b60a385af01d21d3a053c3a702d9003e227800f014e106422e830710b20e741d8884d08aa14d4293885509520e0a053c00f0e761e4404080a70f9a0c1442c853509be2ad42ef8a1f031e207416582f50169029e08e8b3910b1024e177830301fd014e154823901f230e2010c305061d003e010844f001e024c5bd8419021211741848537060e0e741d88053014e0bd405b815f0a4e02bc225851114ce2cf42e685d70baa1664514858f0b821bac056866b01cd057e29380af083220ec3288845095225b426e83e50f9102de4318849165e102c254844b151a175c2e985670b1e16cc0af40938042003c04986fd0ef60bd40bf4093801e008418380930e521d0c17a81b50952078439a4093801e0c341848021060e06d405b82f501d2149c0c286b1012a0b240078309024e0c1c22782cd107604b45158171095205dc4fd84390082024c1d880c2830b0b240db40b7860e113c4128833095216dc3de812d145605dc21c80b702120eb404983b1030902de1838825077a02e441784a90b360cbc1d185850bf602dc52941e18e9e149c29b81c5889614443274185904a20bc41984a9009a2e442cd4095838a1f22010c44f00422dec20c810908ba0c1c1ce83b10356029a010c1f50a6e063c2e685d710b628a42b3858f14da112c183874f10c602544348185036a12a41d1810914a6))))) (q (q (q (ReplayFast.packedGroup 6 0x85c04c8abd0d55026629a818f0baa17040ac850109ba12a43e8405981320034222811503fe147c07084d50202180c30287050e622b8429a85270a1e101c15a808b067a193c2cb82f911921cbc25384ab0e66049c050809f00b21c52080c1ff09aa040428884c911e103fe50e847681c30034222830701c21cbc29a85270a1e101c07dc4a90c9d038600683070a3e0454080851111de0c34476826501fe28f42018b30813300040ff80e10142022426a825d01322b8406c40e18002104404c867d0a6a0c1c195872f01a21cca05ec5110157061411f4023801e008c0ae80ab01c203ec59780bd0da1038607080ab8832051c00084d9073a02ac368823f036e066c2af832b084a0ff442340ab889a10640a381ff0432144422584c9182e175c2b3816101f202ac2e589ef08e2067454c895c843313641ce8001083202142aa83070656144460b86df0dd2175c20584a90b1e2bfc529415d8e6e14440708001017a1a22011c0230e6e1f2c32981f68047003c070802302ba07fc17b844d0002104410b87cf0d5e144414c8085099209942dc85d501f215ec2e589ef042a118c2388505033a07ac268829b116d085e33681f682bb0004208844d004607fc39e8689010a0bdc28882990b72175407c857b099209944f789f3042e2f2c28382891532261a011c02301c3003428a810114be169c2e98c168047000420881ff004626b4357808504b6132416284d50142036606c88c280472894388400f801e008c59d800f004608640a387e7001a0004368844b028e02a454b856d0ac20e1c0ae884301f21294070883c84330b24011415f85fe05e2055c4150155054e13482aa8157086451a409d878a054a011c00f013a057c011800d14b203e4055419f824a10641788303057e067c15d40238002003c29a8023019e296416b86bf0a4e08da011c00105ba0b8401182cd0d990b8626c839d0556025400f42dd94b20b5e07c844b028e0b5c0ae42ab85e20826181830e82bf008c0af816b801a143c18082b482bf051c00084f70cf904a600681010157111406e409d801e027439b844b0832051c07d8a5901f205742b185a714be02ac00640fb96f6000461d8843001a0cf441e40ab89b20e740b5409d801e02ac20c80fb013a04a43658af3149904a600681010a3e106452c8af9004e045c079812902be2dec61d81d18d5a0596427833d10a5057e35686d682530bc4181828b061e0b940e982ba813b000428886cb14b203e43db86d7013a074207dc00f028e058c00784d9073a106452c8af901f201240a3844b02ba15942ac8b228183216c5ff40ab8e5602ac3448001001a147c08a80fb16161ab4178873c8157144406587e9001a104415580ab0e7a0a640af87b70bae174c3a280f90b1e16cc10440ab8822184c30a82f1060604a419580cb02ca1d3405583a705ba12941dc85f30bfe030446e42dd8e8a2c2460342d78b1a157a166c16911750616534820a80470c0416e401b8742008a007c00f0035027636582f10dad003e04e82c90f96112c16685270a6a112c207841100021a8c00781850f8a0f6419084a50a1a03e4305864f0bbe129c56383af0f8d003e00086a30822112c3e18185001e1f1419587c681bf143c06f409d9456051404e87e7001902765158145060a049c5058a25025a0b2409886070a1a273426c839d00021044225816b0416175c2b3815d01f202742f3416b8da205ac0db42cd801a03f406e42858bb622ea0e8c3030639058e0b1800c81a312a420583ad0a4e07442cd832f050a1614068833e8223149c26e82cd065e0442166c52708aa12a42cd832f15f9053625483da8037053416682d700361ecc3df858905b90b5e390872b05c21c7a166c2cd135a033c3d987bf0672102c293853514620712166ca250e0502b61d5860f015908de20584a90389082e2258a0080f310545ce8078829b0bb40a6820b14b2006c07c87c10f961ab417e800d000208dc166420b94b203e400d82d70a2204ac10542d78f9e106428886ad0b72003400086af010e0c4200dc125060a07dc336801a829b0bb417487050e5a1cdc51582fd0866053416b832305690ba617682e901320c7a191c50d0c0e003218fca2b086604b41828177029a1854309873d0532175c2d587e1001a104430389cd058e007c38e8171057e01041af80370b910bb61768a25063e1f2c225830305e2296418780f9003e09b435184df156a037425585e3001a170426c839d14810c7e18182f1063b0c3c163801e86230b143ec42ed85da289438242ed944a0ba604c871085c30bf416ec51105690b5e0bc872c85ab1f6419e87d4859b112c29a8a95056a177c2888a1f16b21f1211bc419089e0c1c22e839d152a0ad42f186cf0a22170411b84b514810b16183832b0faa06043ee42b588962842155c689016a1d2a154c52b0be90a8e286850f0e26003214dc0a108a22cb214cc44b14cd0a4e29a818e851b02fc07a428787460a16254828482d70c1c1958b5d107a05ac42340dd880e143c06e40bd899202f411f4181874e0602142c4dd09fe16f42cc8a29071109fe25487d4849723341da424389160f22099c40b0265006e00d83fe84830eb41f6423f88960d8a11bc50d0a221c4c3514235860e0cac4ef421b889a104411e823500ea304a10cc5070b95054e4d48c12828714ec29e4129889a) (ReplayFast.packedGroup 6 0xbd409a83dd01d504d609a887c806f049c067861b0c320b7415e8339001a04b4505814f082205dc15480b7039e00da0b0c2f505de19d437a86ff0de213241328539010e03ae006815d0359021e2218bf9080e04a42e684a7184a28a420e8ac70df5013e02782f500360c34184816101be00340f0815d010e1b2c2fe84c901d6043c5e041618896013c165840f05ea0bbc00d830d0612149c29a8aa1001a13640f0815d010e05842648bc1053a0a840ba8ba3162a080a0b0c0cf0be20af425480eb0c9e043c0c64087889a1044043819b019d021e19c84a9009a21f4443888509de073c24c8888809f0bd4177801b04b6013c395868903561cf2027c52705ea0bbc00d825b061a013c0ae80870cf6093c33f40b582ea080a043c19b082214d42258527019e12a420580d10c9e1c9c286832b13de021c392404f8a6a112c17a800d17f2101c28785cd0baa0b7409482b5145215ec26484a7095212ac55a8ac709e6013c340841d0d09013e17a82ef010a058410a8295053e1b544b981e9059e1c5a00dc30d0612006c172804f001e0b1429384d9073a14d405a82f1050a0b243488ab10ea90a1616286f30de2144460b85cd1452063c55a40b5858a0bdc05a82c90efe08b62db8754816b1bcc33a86ed0dea0b1c17f8a210dde034c2f1822d0b822ccc0f4404f80360bd40ae82ef05ca0c34184804f00b60a1405a869d05ce1df2142c68b0ea6066e2648b66816b16dc3b982e70d25016e33a86ed0dea1bfc37882ff099209944bd404f859a013c02d86af0f9e06ac3df405b80b61b2c37186d680b702d40cd805b103d066e0a384110a6e22ec0cd885b105a2a5c195886e809f2cec14286a1009e1a92142c2850f6a0b9e264826503590b36166872b0d12016e264826500b50b361668703009e1c1a172c01b08222be200dc00d00361b04170c00f0886101c28782c50252280425380ab0b9a10745148ac705bf1bec1648784858b1e2416486fe8157309425482c90f01006e006830d05de0bd416f82c5080e135422180ab0a1e0b742648b670a86175c2d58a5f07a203e418c8bc117fa1a0c04486890cfe1a1400d83a106d50b7e17a82ef001a0c1c16280ab836a143c16e84c90a86175c2d58a5f01f202ac09a8bc10daa222a055c50f0992150c2e68a2901561bb437f8a210de902ae28784c90a86175c2b38443015612a40948711047e1a22055c6810e8a02ac38442dd8886033c254812905b71cac06f877c858b04f407c82f505de110c28782c514be169c2e98543145a132440f42d988c22daa069c913114e034c44041e385fa1bd20d1c1e30346073a16bcadd0c750586132891c82bb13540b082a102b90b360a38535059a19fc0cd8720858b04f407c810d057f0f7400641a1877a2c4a0a7ca2b025a0aa40a7817709120684061408781f2021a14dc4c901b10a6639c833d0e750a2626e83a70a910676263819c81ff1cf43a2872b0e9e03fc57b4005888e0012141c0fd0201096e20c8aee831b14340c6423788862fe2118c407025103961ba80e48457036c626406f80de0032005c00b166d088e56088a4843f140c45f40a5814a21fa0cbc1ff03f1065619086e0819b01d410f8b34814b229406688d0805300a45db409b83fe026a03fc197032a11845a2404780fe011c05242198a0a0b7c0a040e581ca08ac05040c9882e2ff4064834e8427137c27087a2841b07b437b41fb8f3e0c6c3cd41b7897a130c052c0a503f90676223835c831f137c37f41858992160a0b5c4c313c103ae09682bb12ae1724020817680f72f0c5e681fb05ce01ec22c80ea82bf021404586d302be1aa20b1c29f053a0f8200ac419002a0cac057415d82ba2e8a00ac41912da316c195801482c32b5c0aec37109b103ee2038527088a143c09480fb167a270a0acc46308e213420a0c4c10a7d04a62938535103103ee29387390a6a03ea084c29f17860a0c11182068203111452f85ad0b4e15a42e9816108522fe2070c0f90e56207c056c10d0d5a0032043c44b098e021c05640bd88322c3204fc20d11f10266494810911f1008e0128ae4801f003c011805902620264000809e813304c404c809f822a003407e88e4813307fc09880990be62ae40fa8411089a07fc47c88a504262b0449484bd091a134204cc1ff03ea104422683c513de27cc5e5850515322cb40aa88b680b3008c0078059061a003407e8131022a09744714059801e07fc18682f7089a104400081f509b2016414d823105b60a0a02cc3c503fe120410382d9091a0502011c023001e016404c8147089614d40c785d70ace298452c4099813214d40b581470002066c33e4099813e026400681150a3e040204cc09f03fe113400080a109aa132406c80990d062ebc2c98684813f051c0b18001060e02f404cc6810a4e14d411b405980b2027c04c80e103fe1354570800d0a3e04a436787c501160cf446487c318760282094c1ff09aa2b844d682f70a1e266a070c09f0251026604f8419089e2dec183832b08ba0e740948099015e07da04fc1ff000207d404f80a109aa03840ac86a315c203620acc1ff03ea000404f80a109aa038426c85350992063c2e68a2901b2149c11b8abd0d4e0ecc35540d9810a099406c40e183fe26b417b8801116e0c2c0ba409981321a8a04fc00109b20e741838419065614d40c785cd1452)) (q (ReplayFast.packedGroup 6 0x17340678a2909922ad455e84db09e613c402b84d5079e26144bf829f01c601ec1014057860e03ea027c2f500360c2400a82ef009e1354000800d088a0c3429a8407025208dc25385cd14520c4c55a404f800200340d88b7b147a0c1c003802b08061114550850f02520ad4254871b138500ae51e83f5077a113c05c815b016205cc115802b018d005600d804900b6016400a87890d3a0b1c28882c50ede01943cd840b09520eb4027879f10ea175c2e9858f0b662922027c01500b60164162801b0f120b1c3b780650f36106434e832b03021e8a00ac05b00b20c34184801b0a6a005402782f100ae03ac006851f0886101c2878237025217345148ab509e6247202bc05700e21a4c34588f50d2e0bfc308405788322a0405e812118b6049c2198027022e117402b807907660baa038c04900e20194042819d0b9a28a40438a210eaa0b1c3a840878bd21dfa042c783058e1daa038c5270a6a01c41d5819d0b9a175c514858f010a1e2c5108758810b111c20584a9067a193c1a08bfb001901c63c1878d0eb621c43ca404f802a14d402d8059061a0c2417b84d501420614293804f00e2047c164878317be1a42038c185014226b4038868b11ea1a5c2238301175101c60c284d504ca2f7c4bd83010eb5013e3b880cf0eee144420584a9088e193a00ac53500b60164186830900360c1c02782f1002a23340698084802b0c1c2278419002a0cac22e839d00e21a4c043869480e314d4038878b0eb205bc3cb4071810e03443c7404f860e14d4027807100da23340648085801a110c203850f0a4e02ac327407189920c1c2278419065611741ce852700e21e143cb8511081612a45f6404f8ee2013c16486f080b70c3400d804905ea016c042877d0d3a132405a84d501422f7c3cf40b584ca1324183879b081612a41d685010b1616fc3d188b106561044006408580b60bd4177808509aa028405a84c90aaa22a205ac81f0d96091c416408580b60bd4177830d0612006c0248307010a02ec00682db0992037c28786890e8a150c1d688b10ba50216183844f08320054195845d073a021426482a30a86175c2ea85670b1e170405a86e907321b7a05ac23f04fe1402042c131019e1b2c07087bf1062102c2548a5702362b4a02dc08505ea0bbc18683090036036407f84d501420614077805b023e042405a411f8cea2f7c37c405b85ea061405082ef00b60424006844d02c6081a084c40f079a110c09484a702122a9a077c7730c32186c37880ef0b6e00343a98411089a0da207fc309061a0bbc17a808501b214d400d83070176003422180ef0992151c2e685d3145216cc2938ab5157a153c26d80fb97561e5a077c0cf0de2103416e40d981b2307400680ed98ae0f7206cc419089e0c1c00a832b08ba0e7402784c900e21a643c787970eba099451084a917b5013e20c844f08ba0e74195804e810b02140958292816b0034226816301690216225853501b2021417a830d0036033c19c806d0a4e102c25482dd0c9e00342868411089a058c4fa8ba3111a2b8a06cc2f5010a0bbc1868c1d001a028426a844b01b2033c1ee80ed01f202f2076c2930b9a28a455a84c90896101c094815f09e622f206cc339081612a458b81290019021617a830d00360c1c076800b017626cc0068445060e14d45508527036a143c1ee823705ba193c07c85d7099212a42d5868107a2099404280d90daa047a076c44f083211741ce832b0612005418382f505de14d422582a301da082c00685cd0ba604340ae8a2915ae2af418c837312ee033c14d86da81db14d42038237025217342548a29157a1f44510884a81d70f141258411089a13644fa8baf068e2e8c56b8bcb178e06ea069c307089e10440e689ef15ae179c1958067160e0d0c2818248819310440e681f513de2c2457140bb80da0f1420881db0396019c01d849b15c60a7c14e89ee80af13641e0834700ca015c5d18ad7160e04e408281a717d1023e067833d1059021e205811109521e14168875c80e3044456386950bc61704144404f8832033c0888778806f14dc1e184430a1e08dc58783550bad006e01b801b06120c34000800d0d8201c417082ef05ea013c0c284d5178203e4043404f83620ef451e80ef01da025c02782f6810f0f74041c8950a6e1e4a038c6ff0a6a021a003c46708f2146c0034037806e003c17a82ef00360004006830d00e2135407e80d302620ce41df80cf01de13242a98bc080e30ef40778083050500de00d830d061201c412d80b90002003422283c3001e0bd41778037080e143c04780dd145604a40e08145095202ec14c408f882e0efc4e280ef01da10cc3b18173006227da01bc25b036228f40d083070162184c01b860880e3003c17a801b06120c34177808f0002003436080eb077e03bc07680710ec600c406440eb81f6037607f874a81a7111406e81d0811f06c400783bd147a03bc076804f87ea0fcc4ab8bcf058609dc020808e806f100c254812880370c24186801b006e096c0078127009e0b14164861f0c3a1a44512812d02e2282c170877f02ee27ec020800d003a104417e89b901a5013e12d800f0cea1bfc170800d144a04b426c8177031e0e440f1826312f900de186801b009e0c2412d816105ea0bbc20782cb006e132412e813501d61a743c98537112a00340ae8b6681d7) (q (ReplayFast.packedGroup 6 0x1062268411078a001c02b89ef08e214145dd8047013a08e2001c44d0822001c02080030179010e1e28007094a0f642f98bcb178e03c40fe836f111d010622680070436018c046403d890601aa01cc039065628340694039941a038a014c0550079007e3148008802b01c40798066802329ec4bc4009800e004400f82ab00120c3c17c8305002a036c01c808716b6216c01488bb00dd005606e86ee802300240088a25060a04b45058a2b02ee27ec21a843900820fcc292845d01aa0e7400a804308ba0e7425584df14821f9455f404387220b2c00384ab008a1384021874d13a62622022c96b132a06e41a588988087001c12884e112d2274c3a6401580b20b2c022867e802301240048011009e0054165825f0a161c1c05882fd0bc6137c2e08a930e160c1c0f68708802b001c021804b002a1f3c123887f0fb20c1c0364015823a012c12f80a9152e15bc2b8855d0ab2005408f80d680871c4439e825f0085013e004804900220b2c00380810a6a112c33f867705fe137c521800f0bbe15842c08a1f0876013c5468547033a09cc28684c50d06019c18382270d6e12cc00c84e71329020635786d704c2010e17d81be80230124004800f0606010c008881514fe055c12b854a80b30b2c3444049801201645128048808b0bf4040404185862e2402089dd008a030c19a845b0729016602c80498092098416586ff0dea063c17e8a6d0bc6170454986f9060e083202cc30300920b2c00386ff0dda031c18081eb03da020421886f7073a2b52024c2cb0ce900e607086b501561af2004c009003e00e405a82f9060a29640438129009a1ad4014c50b0ff5002652c8039001200a400680490b3e0124004830505f2296407c8007141a01643e7404980120c1452c80f705f203e450680490ec100a63608419024a0f140908229061600a2024c0f9012a14dc20c80070152030402480d9060e0cac25980c50616236a060c30b01f5002652c80ef009a03bc004800714b203e406087cf07ba003426c810d073a04ca060c059001e29c415f4059828e112c36b80a90956016441b8a71001a143c52f83db0182168a077c00901de03da004c95714160022077ca5901f203bc0958761073a0f7409a40ef94b203e407782ff141a003426c810d073a04c2077c53714b203e420c84ab058e1e245388049001a0364221850f060e0f6c292813e812b1a2c34e80ef012a283408f413589b2003207bca5901f21e4c31081f707ba1d5c006830101ed021e3d587510f62112c043404d809a003a08fca19001903de50c8080810f021c00740ab8896021a01cc11f078a10540928a7101ee29941558af9003e113409080ab045200e2099c00f02571a2c0958760826302541638788825712ac053c4df014d00a62268415025606cc01485a8825710540868c1d01fe129458141298d1a1dbc54a826303da137c2f187690b820c1c549876a8243113426c841513da12cc1a58345090e08ec28e8a32823f024c360819f14b209ec1bf411b888a08c2002c76f0ed6001428784c717510466293850f185a2a52087c4ab0d35042627c8926820f0efc10e8afa81ff06440018007082211340e580bc81f703ec133869c81f706a43c48511095625e45e9897481df0bf434e40eb8ea21bbc2d7876e81c720f419e884281c30b2435940dd8ede1a34593875081b71bbc33c871d0a161c02059c3710165031e06386fe81b3131c3cf40d3908e1b440c0883c8193111c5d340c78dda290c3d38254817b304c0464017802e06ba031c8d702d9010e13e8042802309d415d806300222fba031c07903e207bc13a814300c60194033810f020e14640d2406380f207bc0038c3d0322064c09780628177093449540b5800e0c3a058c70714da1c42014c961005204f2056c63b0e4101ae035823c815725844ed8033083d023e0c1846702fa11e428d8066810f14dc51185df0ac2160450f804e810b0e841ef407b800e24a201dc39f00750086003802080f3001c5174071800e0ab2033c007054d019600382a480c70bcc08c4061804e04ea02fc00703e5016e0038b9680b30a040bd4057889a179a029c00703220ab40168232809f14d40038149087628041ae82d304e6143426281eb00a5013607c80ac809303e40868895001900fe1d6804d0b6616142ae8133048100ee18d8441065e1772002c443000900ae4fa84a500ce00ec01f89c08037143c16b4015881203f409b4007861a006c00a8001001a001c02c802b0f120b1402f82c70edd00ae28f84070a6a110c2878129046e12a42e68a29156a2af427984f113020edc1df8796800f0054000800d03620c2400d82ef05ea013c00387930efa110c287840718aa13242eb85d30b560f4401581fb00c630ec3b7803785961bfa015c4070c5a012422783bd147a0c1c01583f10f361d8445880370746036c4df87a2800f013c17a82ef002a000400681b10612006c0038407088a0f0c000850f011e13242a185d70b560f4402b863b06321cf43a580dd029210ac0318417077e27143a6842f06620e54122834c80af018462b81d0800f2dec51e8307000e0fc40158b7b077a113c20380490a1e015c26485430bae174c2d5863b0e7a1d1438888b1006e0e8c06d8c1a80af1cac3ba881e809f0054000800d05de0bd40278407061a006c29a84430a1e04a411b84a70952) (ReplayFast.packedGroup 6 0x111400a874b01fa014408e850f0ab50086004800104de00140068041004200dc5508718806f12a408d40218956046a00ac3a90996267a002c00904de000c0108015000a00dc01d83b7017212cc01f818509aa267c185899d06021d6c1d487588077002401b8005002a00841378003030a135427384b3007e137c4d04037800a0054010800904de000400184b3007e009c2738122804f2eac05f89e901e9001600a800904de09640028a3d07e60fd4013830b01d20b0a002c021001209bc26f80150ed200040068003002e1dac265803b0eda02e43a8830100090056010800904de0004006804100060c1c0c28011002a001417e8952802b0b2c37c86fb0a6a12ac00a4021801209bc3b78041006d0026003830f05f2000400680410006005c00483030086132401040438992006c0e1873c8043110c600400980020034003830f05f2000c00b80210606010c3c9876108860022021c4df0006005c12e891b0006005c12e80bf13d2208a020c003002e001c5bd84d5186500fe0d481bc807b000c26480168073000c26a4035806a000c323846508e6135c03d4035815e11cc18a846d09ca039a015c00304ba005a00fc35b09720dea00bc035001e00d400b801f019e00ac1e6808f00720c1401e881f0c8225b45508720807b00ac28787750d5a2a3407c85d314b216cc39585270a9d00e601587b50eea1ab462b8702803f00d400b80cf0056007c40f852701da143c1e1840b08ae112c39080ad023a03f42ad85a306760f6a00fc02b0a1e1dd43568a8d01f2173452c81690e55005e1818a7f000e30f413a807902a2024c187881503a6019401c8001002e007a01ccbc3170207e201ac03500721d4c216877c80731df41808035819e00ac254840b02321df2015c00d0072000401586cb0a4e14d406784a90be217bc205868f0896193c2868305025a00845d189ef024e05dc12c8035016e0a1c3634039801a00ac067840b00021a8434786cb095214d429381c50d7e00f401c867a807b000401586cb09b20e7406783390822044458b832b0d8d00e601580010d1e051c08e863d0d9500ae01c803f0ea600fc01e803908221efc06785350a4e12a419c840b038a03443d9802b0f7500fe10b803d819e12a41d6803d014e1caa01ec03d007e032c05084d506ca1df201fc3ad0952029a01ec411089a0cac0c088310a4e00fc2f08a44807300e401e8a59021a003a01ec039028e00f432586490e56047416488170152059c42d88bb0596207c02f82bc807b142c01cc77d0a6a149c01c8ab10de100e629385350822296408680cf09521dc420580d10a221de4298832b0b8e0614064877680570cac58b40278ed21db4143876e803f017c1384009829615fa001c007000601a400440158742021426e85bd09f500464e2842f020d0026004801f000609b4000830f001a0be418180270022000c13680148023101c00881790232283407e8b288023004438e87750ff500462878261095600444ba4027800609b418783030012000400682f918762dec52c80f9009a28340b24009803e000c1368001061e0be40158039001200560c380151786223c02d8bb31702025c0e4400980060004006850f004e0b2c0044027880e009c37a86ff021e1bb201cc003000200345bd8a5901f2283406c80828057000c1368208804f1bbc5bd8004803f000c000800d04da0c3c17c801f001e101c3c484430a1e04645d484ab0952131c3b2878104d61e0a00fc00f00060004006851304da0c3c17c801f058a149c2a884431749007e0018001001a09b418782f916f61b241638004801303ac3a8814b0ecd000e004801f030e09a4010802708220f1407f800303b600ac1818a71002e1364183803908de2b8c097849a8057001c314401f801209a40108027089a10441e28007001209a400b8045007a2a7c00f802b0be6010c078818b031204bc02089a502da08e40b581fc80830c1c19588cd09360122015c4d900ae11ac2948047031200ac02083b3151d00ae56b844d08220f14252832b032a00ac024c2b703cd007e003801e808711342088003008623340d181e8808f27bc22684110006010c015849e807b01140138411000e002413486c114b20494014810b020a2cfc18784d908de007401c818b03aa00f44f8821f058100f626c844d08220f140038ba3084e0dc41b6832b012208e403e843d028211ac294833700c100e6013844d078a001c004826900060244059823316862e8c10c81b6804f00241348021007a009a00ac18704d201c400a8b81093a30d40298bd10cb1009e0048039030e01140038269061e009c5e1832500b62ecc5bf8307155e127a013c07100ce127415982b1055e009c542403d802e00e40478009030e0114006800704d2106452c8c230052040c59f830f01f20be402481e5155200f40238067089e0cac14882790cb208cc0a081b7141a139c2cf850f02fe21da024c007061e049420c82b9055e019c5e183251766090c11a4047800e0024134830f05f2296407c8b3f0072040c20c80291846005c0478187008a003401e82910cb2131450680828073147c0228007001209a418782f9060a00e40078115000e0b14129877f045a1bca01cc51f001a110c00384190d8229640928b3f00ba03e408b803901e61454007828b03aa0b042928a0d029a1e6a022c1530011)))) (q (q (ReplayFast.packedGroup 4 0x3400a80030036088a00ac003001a0c3404c400d80060034185830d04b230cc4858a6f002e02ea006c003001a000c00881dd002a00bc26981d306160aec1c28af9007a00645e0808911510066019829713c9005600180010442004406681df0032139c027400d84de00540068040809f0c34494892709d624aa026c003060e2a1a012c025005a04f2006c0070019011e28480468097065c0014049800e0a3c145811501e62dba023c2e302810116488809f1149005e24781ff13d1000e0018016804707fc011404383fe1b9a020c1ff00fd00fe0ff8158807707fc3f6403783fe2cd201ac1ff02a9004e0ff8012804f07fc300402183fe1b5200ec1ff1531006e0ff847c802b07fc0cc401183fe09c2006c30300f2240453f4009925223e41078910800b00d400e4001800a000400680df002a002400884e704de000400680070082000c00d83bd096613d436a8b8b0a1e265a00dc003002e13240038b18802b00440028001001a001c0208003002e0efc18384d5002a132400d898f0e960e843a6401b8992006a00ac00700220c1c00184d509ce005c26484df13310046004826f000200541838010802b0edc05c8005001209bc000800d0082000c00b84b3004e135401082d5007612a400a8037101100ee3a2885f01fa022c08040378956) (ReplayFast.packedGroup 3 0x16186830b001a002c00284e7000629dc0138213060e008c00b8031005a2b5c0088af509922f04470870d0ce9004602d802100921e040088784802f00140018a77060e113c109801309ce026c03980770992266401f801501ca0ddc1f78411040a007c01081130a7e205414782df0f0200460c08690800b000c0088025083200a400a8957024a296415481d9057603cc00280750e4500565de844f06ea1172005c00d06160c3400a800b00061064543844f008604940ec82bb05860fdc11184bd008e00d2005c015009a000c006830d002e006425e803b003a002c40a8049001e1a445c180a48033088c0014017861a)) (q (ReplayFast.packedGroup 2 0x244410088f9121608bc0038925038e001c0eb81088013000400180070012229454889108013001c00180010012088402240099252244410888a4800b089400440018002002c006830d0006004400280131866005420c8411186a016c00740118006004453b830707622eac26c828c80232ef402189d71755) (q (ReplayFast.packedGroup 1 0x240058005044a246403a8003014600dc02584bf12360c5c27682d907762452002c0010012002c00180070009002e00480010006001c619803906ea) (ReplayFast.packedGroup 0 0x10056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17988 : (runProg 6 (evenMask 217) (s17988,get4 s17988 0) p17988).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h56 h60 h62 h64 h78 h80 h87 h91 h120 h124 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u112 := (R u128 (R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127) 128)
  have u96 := (R u128 (R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127) 128)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have good : Claims4 f s17988 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5384,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1096,(R (R u107 Z2241 107) u111 111),Z4056⟩,⟨⟨Z244,(R (R Z6771 u16 16) u80 80),Z244,Z244⟩,Z1307,(R u49 Z2532 49),Z4742⟩,⟨⟨Z478,(R (R Z7308 u16 16) u80 80),Z478,Z478⟩,(R u23 Z1592 23),(R (R u56 Z2866 56) u64 64),Z4921⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z7676,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1993,Z3591,(R Z5118 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5473,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1128,(R u45 Z2306 45),(R Z4148 u78 78)⟩,⟨⟨(R Z297 u78 78),(R (R Z6919 u16 16) u80 80),(R Z297 u78 78),(R Z297 u78 78)⟩,Z1352,(R u113 Z2614 113),Z4769⟩,⟨⟨(R u107 Z545 107),(R (R (R Z7362 u16 16) u30 30) u80 80),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1768,(R Z2997 u126 126),Z4955⟩,⟨⟨(R u91 Z970 91),Z7843,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u56 Z2052 56),Z3688,(R Z5172 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5626,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u23 Z1152 23),(R u45 Z2334 45),Z4328⟩,⟨⟨Z348,(R Z7004 u30 30),Z348,Z348⟩,(R (R u91 Z1410 91) u92 92),(R u113 Z2725 113),Z4802⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z7388 u16 16) u80 80),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,Z1863,(R (R u62 Z3179 62) u64 64),Z5022⟩,⟨Z1001,(R Z2098 u120 120),Z3829,Z5236⟩⟩,⟨⟨⟨Z185,Z5796,Z185,Z185⟩,(R u56 (R u23 Z1208 23) 56),(R u113 Z2507 113),Z4600⟩,⟨⟨Z389,Z7167,Z389,Z389⟩,Z1509,(R u56 (R u23 Z2797 23) 56),Z4876⟩,⟨⟨(R Z696 u30 30),(R Z7457 u30 30),(R Z696 u30 30),(R Z696 u30 30)⟩,Z1943,Z3452,(R (R Z5072 u78 78) u127 127)⟩,⟨Z1034,Z2206,Z3883,Z5314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5396 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1102,(R u43 Z2246 43),Z4086⟩,⟨⟨Z263,(R (R Z6776 u16 16) u80 80),Z263,Z263⟩,Z1315,(R u113 Z2552 113),(R Z4750 u127 127)⟩,⟨⟨Z499,(R (R Z7320 u16 16) u80 80),Z499,Z499⟩,(R u128 (R u96 Z1655 96) 128),(R u113 Z2937 113),Z4928⟩,⟨⟨Z921,(R Z7771 u30 30),Z921,Z921⟩,Z2017,Z3641,(R (R Z5126 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5481,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1134,(R u45 Z2311 45),(R Z4166 u78 78)⟩,⟨⟨(R u23 Z308 23),(R (R Z6928 u16 16) u80 80),(R u23 Z308 23),(R u23 Z308 23)⟩,(R Z1356 u92 92),(R u60 (R u56 Z2645 56) 60),Z4776⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R (R Z7366 u16 16) u30 30) u80 80),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,Z1780,(R u107 (R u91 Z3041 91) 107),Z4960⟩,⟨Z989,(R u56 Z2061 56),Z3712,Z5195⟩⟩,⟨⟨⟨Z141,(R Z5642 u127 127),Z141,Z141⟩,(R u23 Z1159 23),(R u45 Z2338 45),(R Z4366 u127 127)⟩,⟨⟨(R Z352 u87 87),Z7032,(R Z352 u87 87),(R Z352 u87 87)⟩,(R u60 (R u28 Z1429 28) 60),(R u62 (R u56 Z2749 56) 62),Z4807⟩,⟨⟨(R u45 Z628 45),(R (R Z7393 u16 16) u80 80),(R u45 Z628 45),(R u45 Z628 45)⟩,Z1879,(R (R u62 (R Z3184 u30 30) 62) u64 64),Z5030⟩,⟨Z1005,(R u109 (R u107 Z2140 107) 109),Z3860,Z5241⟩⟩,⟨⟨⟨Z190,(R Z5842 u127 127),Z190,Z190⟩,(R u96 Z1238 96),(R u113 Z2511 113),(R Z4648 u127 127)⟩,⟨⟨(R Z400 u80 80),(R (R Z7186 u16 16) u80 80),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1515,(R (R (R Z2838 u87 87) u120 120) u127 127),(R Z4888 u127 127)⟩,⟨⟨(R Z747 u16 16),(R Z7534 u30 30),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1964,Z3458,(R Z5079 u78 78)⟩,⟨(R Z1041 u92 92),(R u43 Z2223 43),Z3976,Z5320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5435,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1111,(R u112 (R u107 Z2269 107) 112),Z4100⟩,⟨⟨Z283,Z6788,Z283,Z283⟩,(R u28 Z1323 28),(R u113 Z2556 113),(R Z4755 u78 78)⟩,⟨⟨(R Z506 u78 78),(R (R (R Z7334 u16 16) u30 30) u80 80),(R Z506 u78 78),(R Z506 u78 78)⟩,(R u49 (R u1 Z1688 1) 49),(R u62 (R u60 Z2959 60) 62),(R Z4936 u127 127)⟩,⟨⟨Z926,(R Z7784 u30 30),Z926,Z926⟩,Z2032,Z3671,(R Z5142 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5493 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1141,(R u109 Z2316 109),Z4220⟩,⟨⟨Z328,(R Z6937 u30 30),Z328,Z328⟩,(R u91 Z1398 91),(R (R Z2676 u120 120) u124 124),Z4784⟩,⟨⟨Z565,(R (R Z7373 u16 16) u80 80),Z565,Z565⟩,(R u107 Z1815 107),(R (R u60 Z3073 60) u64 64),Z4983⟩,⟨Z993,(R u112 Z2077 112),Z3719,(R Z5207 u127 127)⟩⟩,⟨⟨⟨Z161,Z5726,Z161,Z161⟩,(R u23 Z1166 23),(R u109 Z2360 109),Z4446⟩,⟨⟨Z359,(R (R (R Z7059 u16 16) u30 30) u80 80),Z359,Z359⟩,(R Z1489 u30 30),(R (R Z2782 u120 120) u126 126),(R Z4837 u127 127)⟩,⟨⟨(R u109 Z660 109),Z7411,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1887,(R Z3236 u64 64),(R Z5057 u78 78)⟩,⟨(R u28 Z1009 28),Z2176,Z3875,Z5278⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6674,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1250 u87 87) u120 120),(R u113 Z2515 113),(R Z4690 u127 127)⟩,⟨⟨(R u65 Z437 65),Z7288,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1547 96),(R u56 Z2846 56),(R Z4906 u78 78)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z7601 u30 30),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,Z1981,Z3464,(R Z5089 u78 78)⟩,⟨Z1077,(R u107 Z2228 107),Z3992,Z5344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5455,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1122,(R u112 (R u107 Z2275 107) 112),(R Z4130 u78 78)⟩,⟨⟨Z292,(R Z6853 u30 30),Z292,Z292⟩,Z1342,(R u113 Z2602 113),(R Z4761 u78 78)⟩,⟨⟨(R Z511 u78 78),(R (R Z7339 u16 16) u80 80),(R Z511 u78 78),(R Z511 u78 78)⟩,Z1731,Z2992,Z4943⟩,⟨⟨Z932,(R Z7791 u30 30),Z932,Z932⟩,(R Z2047 u111 111),Z3680,(R Z5159 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5617,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1145,(R u109 Z2326 109),(R Z4252 u127 127)⟩,⟨⟨Z335,Z6967,Z335,Z335⟩,(R u91 Z1404 91),(R u113 Z2712 113),Z4791⟩,⟨⟨Z593,(R (R Z7383 u16 16) u80 80),Z593,Z593⟩,Z1837,(R u45 Z3121 45),Z5003⟩,⟨(R u28 Z997 28),(R u112 Z2086 112),Z3756,Z5214⟩⟩,⟨⟨⟨Z177,(R Z5742 u127 127),Z177,Z177⟩,Z1201,(R u128 (R u112 Z2475 112) 128),Z4528⟩,⟨⟨(R Z379 u16 16),(R Z7109 u30 30),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1500,(R (R Z2786 u120 120) u126 126),Z4868⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z7429,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,(R u109 Z1918 109),Z3395,(R Z5064 u78 78)⟩,⟨Z1021,Z2202,Z3879,(R Z5291 u127 127)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z6732 u16 16) u80 80),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u91 Z1284 91),(R u113 Z2519 113),Z4735⟩,⟨⟨Z459,(R (R (R Z7298 u16 16) u30 30) u80 80),Z459,Z459⟩,Z1572,(R u56 Z2859 56),(R Z4913 u78 78)⟩,⟨⟨(R Z776 u111 111),(R Z7658 u30 30),(R Z776 u111 111),(R Z776 u111 111)⟩,Z1989,Z3496,(R Z5095 u78 78)⟩,⟨(R Z1091 u87 87),(R u107 Z2234 107),Z4026,Z5365⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5389 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1098,Z2242,Z4070⟩,⟨⟨Z247,(R (R Z6773 u16 16) u80 80),Z247,Z247⟩,(R u28 Z1309 28),(R u113 Z2549 113),Z4743⟩,⟨⟨Z488,(R (R (R Z7311 u16 16) u30 30) u80 80),Z488,Z488⟩,(R u96 (R u91 Z1599 91) 96),(R u113 Z2921 113),Z4922⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7678,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1994,Z3613,(R Z5119 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5474,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1129,(R u45 Z2307 45),(R Z4156 u78 78)⟩,⟨⟨(R Z298 u78 78),(R (R Z6920 u16 16) u80 80),(R Z298 u78 78),(R Z298 u78 78)⟩,Z1353,(R u113 Z2616 113),Z4771⟩,⟨⟨(R u107 Z547 107),(R (R (R Z7363 u16 16) u30 30) u80 80),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1774,(R (R Z2998 u124 124) u126 126),Z4957⟩,⟨⟨(R u91 Z971 91),Z7844,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u56 Z2055 56),Z3707,(R (R Z5177 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5631 u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u23 Z1154 23),(R u62 (R u45 Z2335 45) 62),Z4334⟩,⟨⟨(R Z349 u87 87),(R Z7005 u30 30),(R Z349 u87 87),(R Z349 u87 87)⟩,(R (R u91 Z1411 91) u92 92),(R u113 Z2726 113),Z4804⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z7389 u16 16) u80 80),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z1867,(R (R u62 (R Z3180 u30 30) 62) u64 64),Z5023⟩,⟨Z1002,(R u45 (R u43 Z2103 43) 45),Z3830,Z5238⟩⟩,⟨⟨⟨Z186,(R Z5806 u127 127),Z186,Z186⟩,(R u56 (R u23 Z1211 23) 56),(R u113 Z2508 113),(R Z4620 u127 127)⟩,⟨⟨Z392,(R (R Z7176 u16 16) u80 80),Z392,Z392⟩,Z1510,(R (R Z2834 u120 120) u127 127),Z4877⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z7459 u30 30),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,Z1949,Z3454,(R Z5073 u78 78)⟩,⟨(R Z1036 u92 92),(R u43 Z2216 43),Z3884,Z5316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5402 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1105,(R u60 (R u43 Z2250 43) 60),Z4088⟩,⟨⟨Z267,(R (R Z6777 u16 16) u80 80),Z267,Z267⟩,Z1316,(R u113 Z2553 113),(R Z4751 u78 78)⟩,⟨⟨Z500,(R (R (R Z7323 u16 16) u30 30) u80 80),Z500,Z500⟩,(R u128 (R u96 Z1660 96) 128),Z2942,Z4929⟩,⟨⟨Z922,(R Z7773 u30 30),Z922,Z922⟩,Z2018,Z3654,(R Z5139 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5482,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1137,(R u45 Z2312 45),(R Z4168 u78 78)⟩,⟨⟨Z309,(R (R Z6929 u16 16) u80 80),Z309,Z309⟩,(R Z1357 u92 92),(R u60 (R u56 Z2646 56) 60),Z4777⟩,⟨⟨(R u107 Z556 107),(R (R (R Z7367 u16 16) u30 30) u80 80),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1781,(R u107 (R u91 Z3045 91) 107),(R Z4965 u127 127)⟩,⟨Z990,(R u56 Z2065 56),Z3713,Z5197⟩⟩,⟨⟨⟨Z158,Z5718,Z158,Z158⟩,(R u23 Z1162 23),(R u62 (R u45 Z2339 45) 62),(R Z4368 u127 127)⟩,⟨⟨Z353,(R (R Z7053 u16 16) u80 80),Z353,Z353⟩,(R u60 (R u28 Z1433 28) 60),(R u56 Z2750 56),(R Z4812 u127 127)⟩,⟨⟨(R u45 Z634 45),(R (R Z7395 u16 16) u80 80),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1882,(R Z3232 u64 64),(R Z5035 u127 127)⟩,⟨(R u28 Z1006 28),(R u109 (R u107 Z2141 107) 109),Z3861,(R Z5246 u127 127)⟩⟩,⟨⟨⟨Z191,Z5957,Z191,Z191⟩,Z1239,(R u113 Z2512 113),Z4650⟩,⟨⟨(R Z403 u80 80),(R Z7193 u30 30),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1516,(R u56 Z2841 56),(R Z4893 u127 127)⟩,⟨⟨(R Z748 u16 16),(R Z7536 u30 30),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1967,Z3460,(R Z5080 u78 78)⟩,⟨Z1042,(R u43 Z2224 43),(R Z3980 u78 78),Z5321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5436,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1114,(R u107 Z2270 107),(R Z4118 u127 127)⟩,⟨⟨Z285,Z6794,Z285,Z285⟩,Z1339,(R u113 Z2557 113),(R Z4757 u78 78)⟩,⟨⟨(R Z507 u78 78),(R (R Z7335 u16 16) u80 80),(R Z507 u78 78),(R Z507 u78 78)⟩,(R u113 (R u65 Z1714 65) 113),(R u60 Z2962 60),Z4937⟩,⟨⟨Z927,(R Z7787 u30 30),Z927,Z927⟩,Z2038,Z3672,(R (R Z5147 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5498 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1142,(R u109 Z2317 109),Z4224⟩,⟨⟨Z330,Z6942,Z330,Z330⟩,(R u91 Z1399 91),(R (R Z2679 u120 120) u124 124),Z4786⟩,⟨⟨(R u28 Z573 28),(R (R Z7374 u16 16) u80 80),(R u28 Z573 28),(R u28 Z573 28)⟩,(R u107 Z1819 107),Z3105,Z4984⟩,⟨(R u28 Z994 28),(R u112 Z2080 112),Z3733,Z5209⟩⟩,⟨⟨⟨Z172,(R Z5731 u127 127),Z172,Z172⟩,(R u23 Z1167 23),(R u45 (R u43 Z2393 43) 45),(R Z4468 u127 127)⟩,⟨⟨Z365,(R (R Z7060 u16 16) u80 80),Z365,Z365⟩,(R Z1490 u30 30),(R Z2783 u120 120),Z4851⟩,⟨⟨(R u109 Z663 109),(R Z7414 u30 30),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1888,Z3337,(R Z5058 u78 78)⟩,⟨Z1016,Z2178,Z3876,Z5279⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6677,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1254,(R u113 Z2516 113),(R Z4692 u127 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z7293 u16 16) u80 80),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1550,(R u56 Z2847 56),(R Z4908 u78 78)⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z7639,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,Z1982,Z3465,(R Z5091 u78 78)⟩,⟨Z1088,(R u107 Z2229 107),Z4008,Z5345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5456,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1124,(R u107 Z2277 107),(R Z4132 u78 78)⟩,⟨⟨(R Z294 u78 78),Z6874,(R Z294 u78 78),(R Z294 u78 78)⟩,Z1343,(R u113 Z2603 113),(R Z4762 u78 78)⟩,⟨⟨Z512,(R (R Z7340 u16 16) u80 80),Z512,Z512⟩,Z1742,(R (R Z2993 u124 124) u126 126),Z4946⟩,⟨⟨Z933,(R Z7792 u30 30),Z933,Z933⟩,(R Z2048 u111 111),Z3683,(R (R Z5164 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5619,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1146,(R u109 Z2327 109),Z4254⟩,⟨⟨Z341,(R Z6973 u30 30),Z341,Z341⟩,(R (R u91 Z1407 91) u92 92),(R u113 Z2713 113),Z4793⟩,⟨⟨Z606,(R (R Z7384 u16 16) u80 80),Z606,Z606⟩,Z1847,(R u109 Z3150 109),Z5006⟩,⟨(R u28 Z998 28),Z2088,Z3763,Z5215⟩⟩,⟨⟨⟨Z178,Z5789,Z178,Z178⟩,(R u23 Z1204 23),(R u128 (R u112 Z2478 112) 128),Z4530⟩,⟨⟨Z380,Z7113,Z380,Z380⟩,Z1501,Z2787,Z4869⟩,⟨⟨(R Z693 u16 16),Z7430,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u109 Z1924 109),Z3433,(R Z5065 u78 78)⟩,⟨Z1025,Z2203,Z3880,Z5292⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6764 u16 16) u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u91 Z1292 91),(R u113 Z2521 113),Z4736⟩,⟨⟨Z471,(R (R Z7302 u16 16) u80 80),Z471,Z471⟩,(R u23 Z1586 23),(R (R u56 Z2861 56) u64 64),(R Z4914 u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7663,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1990,Z3531,(R Z5096 u78 78)⟩,⟨Z1093,(R u107 Z2238 107),Z4028,(R Z5372 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5390,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1099,(R u43 Z2244 43),Z4072⟩,⟨⟨Z261,(R (R Z6774 u16 16) u80 80),Z261,Z261⟩,(R u28 Z1310 28),(R u113 Z2550 113),Z4744⟩,⟨⟨Z489,(R (R Z7315 u16 16) u80 80),Z489,Z489⟩,(R u96 (R u91 Z1604 91) 96),(R u113 Z2924 113),Z4924⟩,⟨⟨Z906,Z7683,Z906,Z906⟩,Z1995,Z3620,(R Z5120 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5475,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1131,(R u45 Z2309 45),(R Z4160 u78 78)⟩,⟨⟨(R Z299 u78 78),(R (R (R Z6923 u16 16) u30 30) u80 80),(R Z299 u78 78),(R Z299 u78 78)⟩,(R Z1354 u92 92),(R u113 Z2617 113),Z4773⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R (R Z7364 u16 16) u30 30) u80 80),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,Z1775,Z2999,Z4958⟩,⟨(R u91 Z982 91),Z2056,Z3708,(R (R Z5182 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5632,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u23 Z1155 23),(R u45 Z2336 45),Z4336⟩,⟨⟨(R Z350 u87 87),Z7023,(R Z350 u87 87),(R Z350 u87 87)⟩,(R u91 Z1412 91),Z2734,Z4805⟩,⟨⟨Z618,(R (R Z7390 u16 16) u80 80),Z618,Z618⟩,Z1875,(R (R u62 (R Z3181 u30 30) 62) u64 64),(R Z5028 u127 127)⟩,⟨(R u28 Z1003 28),(R u109 (R u107 Z2129 107) 109),Z3831,Z5239⟩⟩,⟨⟨⟨Z187,Z5817,Z187,Z187⟩,(R u56 Z1217 56),(R u113 Z2509 113),Z4626⟩,⟨⟨Z395,(R (R (R Z7179 u16 16) u30 30) u80 80),Z395,Z395⟩,Z1513,(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z4882 u127 127)⟩,⟨⟨Z724,Z7479,Z724,Z724⟩,Z1956,Z3455,(R Z5075 u78 78)⟩,⟨(R Z1037 u92 92),(R u43 Z2218 43),Z3885,Z5318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5407 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1107,(R u43 Z2251 43),Z4092⟩,⟨⟨Z276,Z6779,Z276,Z276⟩,(R u28 Z1321 28),(R u113 Z2554 113),(R Z4752 u78 78)⟩,⟨⟨Z501,(R (R Z7324 u16 16) u80 80),Z501,Z501⟩,(R u128 (R u96 Z1666 96) 128),Z2946,Z4930⟩,⟨⟨Z923,(R Z7782 u30 30),Z923,Z923⟩,Z2020,Z3656,(R Z5140 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5487 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1138,(R u109 Z2314 109),(R (R Z4186 u78 78) u127 127)⟩,⟨⟨(R u23 Z310 23),Z6933,(R u23 Z310 23),(R u23 Z310 23)⟩,(R Z1359 u92 92),(R u56 Z2647 56),Z4778⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R (R Z7368 u16 16) u30 30) u80 80),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,Z1782,(R u60 (R u28 Z3061 28) 60),Z4980⟩,⟨(R u28 Z991 28),(R u56 Z2068 56),Z3715,Z5199⟩⟩,⟨⟨⟨Z159,Z5719,Z159,Z159⟩,(R u23 Z1163 23),(R u112 (R u109 Z2356 109) 112),Z4428⟩,⟨⟨Z354,(R (R Z7054 u16 16) u80 80),Z354,Z354⟩,Z1466,(R u62 Z2754 62),Z4827⟩,⟨⟨(R u109 Z657 109),Z7399,(R u109 Z657 109),(R u109 Z657 109)⟩,Z1884,(R Z3234 u64 64),(R Z5041 u127 127)⟩,⟨(R u28 Z1007 28),Z2155,Z3873,Z5262⟩⟩,⟨⟨⟨Z192,(R (R Z6234 u16 16) u80 80),Z192,Z192⟩,(R u96 Z1241 96),(R u113 Z2513 113),Z4652⟩,⟨⟨(R Z404 u80 80),Z7236,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1518,(R u56 Z2843 56),(R Z4904 u78 78)⟩,⟨⟨(R Z749 u16 16),(R Z7569 u30 30),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1970,Z3462,(R Z5081 u78 78)⟩,⟨(R u23 Z1044 23),(R u43 Z2225 43),Z3984,(R Z5326 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5437,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1119 u30 30),(R u107 Z2272 107),(R Z4120 u127 127)⟩,⟨⟨Z286,Z6801,Z286,Z286⟩,Z1340,(R u113 Z2558 113),(R Z4759 u78 78)⟩,⟨⟨(R Z508 u78 78),(R (R Z7337 u16 16) u80 80),(R Z508 u78 78),(R Z508 u78 78)⟩,(R u113 (R u65 Z1720 65) 113),(R u62 Z2965 62),Z4939⟩,⟨⟨Z930,(R Z7788 u30 30),Z930,Z930⟩,(R Z2043 u111 111),Z3675,(R Z5157 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5602,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1143,(R u109 Z2324 109),Z4228⟩,⟨⟨Z331,Z6959,Z331,Z331⟩,(R u91 Z1400 91),(R (R Z2680 u120 120) u124 124),Z4788⟩,⟨⟨(R u28 Z579 28),(R (R Z7375 u16 16) u80 80),(R u28 Z579 28),(R u28 Z579 28)⟩,(R u107 Z1827 107),(R u62 (R u45 Z3108 45) 62),Z4985⟩,⟨Z995,Z2082,Z3735,Z5211⟩⟩,⟨⟨⟨Z175,Z5732,Z175,Z175⟩,(R u23 Z1172 23),(R u45 (R u43 Z2394 43) 45),Z4520⟩,⟨⟨(R Z377 u16 16),(R (R Z7064 u16 16) u80 80),(R Z377 u16 16),(R Z377 u16 16)⟩,(R Z1491 u30 30),(R (R Z2784 u120 120) u126 126),Z4853⟩,⟨⟨(R u109 Z664 109),Z7419,(R u109 Z664 109),(R u109 Z664 109)⟩,Z1890,Z3392,(R Z5060 u78 78)⟩,⟨Z1018,Z2200,Z3877,(R Z5284 u127 127)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6690,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u91 Z1281 91),(R u113 Z2517 113),(R Z4733 u78 78)⟩,⟨⟨(R u65 Z449 65),(R (R Z7294 u16 16) u80 80),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1556 96),(R u56 Z2852 56),(R Z4910 u78 78)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z7655 u30 30),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,Z1985,Z3467,(R Z5093 u78 78)⟩,⟨(R Z1089 u87 87),(R u107 Z2230 107),Z4016,(R Z5351 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5458,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1125,(R u45 Z2300 45),(R Z4138 u78 78)⟩,⟨⟨(R Z295 u78 78),Z6905,(R Z295 u78 78),(R Z295 u78 78)⟩,Z1350,(R u113 Z2604 113),(R (R Z4767 u78 78) u127 127)⟩,⟨⟨(R u43 Z519 43),(R (R Z7341 u16 16) u80 80),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1754,(R (R Z2994 u124 124) u126 126),(R Z4951 u127 127)⟩,⟨⟨Z934,Z7808,Z934,Z934⟩,Z2049,Z3684,(R Z5166 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5624 u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1147,(R (R u109 Z2328 109) u111 111),Z4256⟩,⟨⟨Z344,Z6978,Z344,Z344⟩,(R (R u91 Z1408 91) u92 92),(R u113 Z2714 113),(R Z4798 u127 127)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z7385 u16 16) u80 80),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z1858,(R u109 Z3151 109),(R Z5011 u127 127)⟩,⟨Z999,(R u112 Z2090 112),Z3826,Z5216⟩⟩,⟨⟨⟨Z181,Z5790,Z181,Z181⟩,(R u56 (R u23 Z1205 23) 56),(R u112 (R (R Z2483 u80 80) u111 111) 112),Z4532⟩,⟨⟨Z383,(R Z7139 u30 30),Z383,Z383⟩,Z1506,(R u56 Z2795 56),Z4870⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z7440,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R u109 Z1931 109),Z3434,(R Z5066 u78 78)⟩,⟨Z1027,Z2204,Z3881,(R Z5297 u127 127)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z6767 u16 16) u80 80),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u91 Z1293 91),(R u49 Z2528 49),Z4738⟩,⟨⟨Z472,(R (R Z7303 u16 16) u80 80),Z472,Z472⟩,(R u23 Z1587 23),(R (R u56 Z2864 56) u64 64),(R Z4915 u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7664,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1991,Z3540,(R (R Z5101 u78 78) u127 127)⟩,⟨(R Z1094 u87 87),(R u107 Z2239 107),(R Z4048 u127 127),Z5382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5391,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1101,(R u60 (R u43 Z2245 43) 60),Z4080⟩,⟨⟨Z262,(R (R Z6775 u16 16) u80 80),Z262,Z262⟩,(R u28 Z1311 28),(R u113 Z2551 113),Z4745⟩,⟨⟨Z495,(R (R Z7317 u16 16) u80 80),Z495,Z495⟩,(R u91 Z1610 91),(R u113 Z2928 113),Z4926⟩,⟨⟨Z920,(R Z7701 u30 30),Z920,Z920⟩,Z1996,Z3639,(R Z5121 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5480 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1133,(R u45 Z2310 45),(R Z4164 u78 78)⟩,⟨⟨Z300,(R (R Z6924 u16 16) u80 80),Z300,Z300⟩,(R Z1355 u92 92),Z2628,Z4775⟩,⟨⟨(R u107 Z551 107),(R (R (R Z7365 u16 16) u30 30) u80 80),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1779,(R u60 (R u43 Z3005 43) 60),Z4959⟩,⟨(R Z985 u87 87),(R u56 Z2059 56),Z3710,Z5193⟩⟩,⟨⟨⟨Z139,(R Z5637 u127 127),Z139,Z139⟩,(R u23 Z1158 23),(R u62 (R u45 Z2337 45) 62),Z4340⟩,⟨⟨(R Z351 u87 87),Z7024,(R Z351 u87 87),(R Z351 u87 87)⟩,(R u60 (R u28 Z1428 28) 60),(R u62 (R u56 Z2748 56) 62),Z4806⟩,⟨⟨(R u45 Z622 45),(R (R Z7392 u16 16) u80 80),(R u45 Z622 45),(R u45 Z622 45)⟩,Z1876,(R (R u62 (R Z3182 u30 30) 62) u64 64),Z5029⟩,⟨(R u28 Z1004 28),(R u109 (R u107 Z2139 107) 109),Z3859,Z5240⟩⟩,⟨⟨⟨Z189,(R Z5827 u127 127),Z189,Z189⟩,(R u56 Z1220 56),(R u113 Z2510 113),Z4628⟩,⟨⟨Z398,(R (R Z7184 u16 16) u80 80),Z398,Z398⟩,Z1514,(R (R (R Z2837 u87 87) u120 120) u127 127),Z4883⟩,⟨⟨(R Z746 u16 16),Z7507,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1962,Z3456,(R Z5077 u78 78)⟩,⟨(R Z1040 u92 92),(R u43 Z2222 43),Z3886,Z5319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5434,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1108,(R u60 (R u43 Z2252 43) 60),Z4096⟩,⟨⟨Z277,Z6781,Z277,Z277⟩,(R u28 Z1322 28),(R u113 Z2555 113),(R Z4753 u78 78)⟩,⟨⟨Z505,(R (R Z7328 u16 16) u80 80),Z505,Z505⟩,(R u96 (R (R Z1672 u80 80) u92 92) 96),(R u62 (R u60 Z2958 60) 62),Z4931⟩,⟨⟨Z924,(R Z7783 u30 30),Z924,Z924⟩,Z2021,Z3658,(R Z5141 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5488,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1140,(R u109 Z2315 109),(R (R Z4188 u78 78) u127 127)⟩,⟨⟨(R u23 Z320 23),Z6934,(R u23 Z320 23),(R u23 Z320 23)⟩,(R u91 Z1397 91),(R (R Z2675 u120 120) u124 124),(R Z4783 u127 127)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z7372 u16 16) u80 80),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,(R u43 Z1789 43),(R u60 (R u28 Z3067 28) 60),Z4982⟩,⟨Z992,Z2076,Z3716,Z5200⟩⟩,⟨⟨⟨Z160,(R Z5724 u127 127),Z160,Z160⟩,(R u23 Z1165 23),(R u112 (R u109 Z2357 109) 112),Z4444⟩,⟨⟨Z356,(R (R Z7056 u16 16) u80 80),Z356,Z356⟩,Z1477,(R (R Z2781 u120 120) u126 126),Z4832⟩,⟨⟨(R u109 Z659 109),Z7406,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1885,(R Z3235 u64 64),(R Z5046 u127 127)⟩,⟨Z1008,Z2175,Z3874,(R Z5267 u127 127)⟩⟩,⟨⟨⟨Z193,Z6478,Z193,Z193⟩,(R u96 Z1244 96),(R u113 Z2514 113),(R Z4672 u127 127)⟩,⟨⟨(R Z405 u80 80),(R Z7263 u30 30),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u96 Z1546 96),(R u56 Z2844 56),(R Z4905 u78 78)⟩,⟨⟨Z750,Z7574,Z750,Z750⟩,Z1979,Z3463,(R (R Z5087 u78 78) u127 127)⟩,⟨Z1076,(R u107 Z2226 107),Z3990,Z5343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5442 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1121 u30 30),(R u112 (R u107 Z2273 107) 112),(R Z4124 u78 78)⟩,⟨⟨Z289,Z6824,Z289,Z289⟩,Z1341,Z2574,(R Z4760 u78 78)⟩,⟨⟨(R Z510 u78 78),(R (R Z7338 u16 16) u80 80),(R Z510 u78 78),(R Z510 u78 78)⟩,(R u113 (R u65 Z1723 65) 113),Z2982,Z4941⟩,⟨⟨Z931,(R Z7789 u30 30),Z931,Z931⟩,(R Z2044 u111 111),Z3677,(R Z5158 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5607 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1144,(R u109 Z2325 109),Z4232⟩,⟨⟨Z333,(R Z6962 u30 30),Z333,Z333⟩,(R u91 Z1403 91),(R u113 Z2708 113),Z4790⟩,⟨⟨(R Z587 u16 16),(R (R Z7379 u16 16) u80 80),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1833,(R u62 (R u45 Z3115 45) 62),(R Z4990 u127 127)⟩,⟨Z996,(R u112 Z2084 112),Z3739,Z5213⟩⟩,⟨⟨⟨Z176,(R Z5737 u127 127),Z176,Z176⟩,(R u23 Z1174 23),(R u45 (R u43 Z2395 43) 45),Z4524⟩,⟨⟨(R Z378 u16 16),(R (R Z7065 u16 16) u80 80),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1497,(R Z2785 u126 126),(R Z4858 u127 127)⟩,⟨⟨(R Z665 u78 78),(R Z7425 u30 30),(R Z665 u78 78),(R Z665 u78 78)⟩,(R u45 Z1892 45),Z3393,(R Z5062 u78 78)⟩,⟨Z1019,Z2201,Z3878,Z5286⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6702,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u91 Z1283 91),(R u113 Z2518 113),Z4734⟩,⟨⟨Z455,(R (R Z7295 u16 16) u80 80),Z455,Z455⟩,(R (R Z1570 u78 78) u126 126),(R u56 Z2853 56),(R Z4912 u78 78)⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z7656 u30 30),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,Z1988,Z3495,(R Z5094 u78 78)⟩,⟨(R Z1090 u87 87),(R u107 Z2233 107),Z4020,Z5364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5463 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1127,(R u45 Z2301 45),(R Z4140 u78 78)⟩,⟨⟨Z296,(R (R Z6917 u16 16) u80 80),Z296,Z296⟩,Z1351,(R u113 Z2605 113),Z4768⟩,⟨⟨(R u107 Z542 107),(R (R (R Z7344 u16 16) u30 30) u80 80),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1756,(R (R Z2995 u124 124) u126 126),Z4953⟩,⟨⟨Z936,Z7833,Z936,Z936⟩,Z2050,Z3686,(R (R Z5171 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5625,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u23 Z1149 23),Z2329,Z4272⟩,⟨⟨(R Z347 u87 87),Z6980,(R Z347 u87 87),(R Z347 u87 87)⟩,(R (R u91 Z1409 91) u92 92),(R u113 Z2720 113),Z4800⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z7386 u16 16) u80 80),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,Z1862,(R (R Z3153 u126 126) u127 127),Z5021⟩,⟨(R u28 Z1000 28),(R u112 Z2093 112),Z3828,(R Z5221 u127 127)⟩⟩,⟨⟨⟨Z184,(R Z5795 u127 127),Z184,Z184⟩,(R u23 Z1207 23),(R u113 Z2506 113),(R Z4552 u127 127)⟩,⟨⟨Z386,Z7160,Z386,Z386⟩,Z1507,(R u56 (R u23 Z2796 23) 56),(R Z4875 u127 127)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z7456 u30 30),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z1939,Z3451,(R Z5067 u78 78)⟩,⟨Z1028,Z2205,Z3882,(R Z5302 u127 127)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z6770 u16 16) u30 30) u80 80),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1305,(R u49 Z2529 49),Z4740⟩,⟨⟨Z475,(R (R Z7304 u16 16) u80 80),Z475,Z475⟩,Z1588,(R (R u56 Z2865 56) u64 64),(R (R Z4920 u78 78) u127 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7674,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1992,Z3589,(R Z5116 u78 78)⟩,⟨Z1095,(R u107 Z2240 107),(R Z4052 u78 78),Z5383⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17988 ok17988)
