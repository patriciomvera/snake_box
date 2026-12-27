import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s35752 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359083) (lf 90117) (lf 90117)) (node (lf 10805829789) (lf 1035940071326974004) (lf 10805829789) (lf 10805829789)) (node (lf 869299194036617376) (lf 7969624018563054534664) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 128108608413863) (lf 7305676353091263610912) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1138699) (lf 1138740) (lf 1138699) (lf 1138699)) (node (lf 1035927981061849222) (lf 8265123232001670463546) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512069) (lf 7969786148149640167432) (lf 13490512069) (lf 13490512069)) (node (lf 1666396739890462770) (lf 1044953871946547238) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879587985) (lf 15301927012) (lf 11879587985) (lf 11879587985)) (node (lf 4228243495) (lf 136354475212896) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 7453223273088327909388) (lf 16040714439) (lf 16040714439)) (node (lf 17249018049) (lf 1071984269159415896) (lf 17249018049) (lf 17249018049))) (node (node (lf 85231410240267290920763402) (lf 9150566931048665137180) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135802505322647) (lf 134702523744288) (lf 135802505322647) (lf 135802505322647)) (node (lf 105784551419033653416149022) (lf 5903651740395191353366) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375405))) (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 1335331) (lf 102266795671606) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 7231799291609604079624) (lf 13624729795) (lf 13624729795)) (node (lf 128108541542600) (lf 6272640672762163413028) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112710479126669) (lf 100064618528822) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267570048622602) (lf 981890277923536960) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 128107668906121) (lf 7453367386077380771848) (lf 128107668906121) (lf 128107668906121)) (node (lf 8121147479) (lf 127555698294832) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 126452897726550) (lf 14161240211) (lf 14161240211)) (node (lf 4362477615) (lf 9150639026026098540640) (lf 4362477615) (lf 4362477615)) (node (lf 5839151171) (lf 7969786150348663422988) (lf 5839151171) (lf 5839151171)) (lf 3227913)) (node (node (lf 1286173) (lf 8412553061706957799468) (lf 1286173) (lf 1286173)) (node (lf 1414164371814563866) (lf 134702523793446) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025179297) (lf 7305658333195195957270) (lf 123710025179297) (lf 123710025179297)) (lf 3440955))) (node (node (node (lf 1409392645) (lf 819740903148535836) (lf 1409392645) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 125356540198966) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840344261) (lf 7231844327605877866504) (lf 125907840344261) (lf 125907840344261)) (node (lf 129207851638955) (lf 1044931881579446308) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385031) (lf 918839882200645643) (lf 385031) (lf 385031)) (node (lf 8633913991695749628042) (lf 136352864600136) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634004080183119200394) (lf 6124985642184786214924) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 141303956300009) (lf 127556101013566) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12282159251) (lf 1117021359509012586) (lf 12282159251) (lf 12282159251)) (node (lf 3959857203) (lf 134705744773128) (lf 3959857203) (lf 3959857203)) (node (lf 1549291054346977352) (lf 6272586620770541846548) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3195157)) (node (node (lf 86321998758028) (lf 125355869110316) (lf 86321998758028) (lf 86321998758028)) (node (lf 96111964126363120197550110) (lf 1103503966308384816) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007363) (lf 7969876227838769135638) (lf 15504007363) (lf 15504007363)) (lf 3211591))) (node (node (node (lf 7231862348606289805445) (lf 11543830572) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125355869642914) (lf 8043645209526441345082) (lf 125355869642914) (lf 125355869642914)) (node (lf 98531217821735768226848774) (lf 828753600028393480) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076833839) (lf 855785095410728998) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695903) (lf 1117002667811340360) (lf 1695903) (lf 1695903)) (node (lf 130304007577765) (lf 9150566957436944203852) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062962225558880396) (lf 6051225687487578062860) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17248936159) (lf 130857454469230) (lf 17248936159) (lf 17248936159))) (node (node (lf 14563942549) (lf 7527091322972686172188) (lf 14563942549) (lf 14563942549)) (node (lf 30239992635415) (lf 1103490770289606676) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245066907) (lf 891813891221798932) (lf 122610245066907) (lf 122610245066907)) (lf 3244321)) (node (node (lf 14966595743) (lf 12482723892) (lf 14966595743) (lf 14966595743)) (node (lf 12819292335) (lf 134705745313866) (lf 12819292335) (lf 12819292335)) (node (lf 9003056068993060733092) (lf 6494019610548032061466) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391835)))) (node (node (node (node (lf 155659) (lf 3260783) (lf 155659) (lf 155659)) (node (lf 15100813471) (lf 15033172020) (lf 15100813471) (lf 15100813471)) (node (lf 1153027619828400288) (lf 6051198663690790535176) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 9076870068535266394310) (lf 7305703374689027883040) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 614411) (lf 119856096297012) (lf 614411) (lf 614411)) (node (lf 2617548809) (lf 8043681241621995257920) (lf 2617548809) (lf 2617548809)) (node (lf 14564270279) (lf 855785093397463048) (lf 14564270279) (lf 14564270279)) (node (lf 2007219) (lf 7969786166841337839658) (lf 2007219) (lf 2007219))) (node (node (lf 1543675923) (lf 15704342539) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 136354877866086) (lf 11879702695) (lf 11879702695)) (node (lf 15101190345) (lf 828753600296828940) (lf 15101190345) (lf 15101190345)) (lf 3227907)) (node (node (lf 120407194837147) (lf 11543150636) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076626847213796245654) (lf 134705744969760) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025195727) (lf 6125039690877872898070) (lf 123710025195727) (lf 123710025195727)) (lf 3522861))) (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 6644080675) (lf 8043645207327418089526) (lf 6644080675) (lf 6644080675)) (node (lf 15235375299) (lf 1044917586049024008) (lf 15235375299) (lf 15235375299)) (node (lf 1925227) (lf 7453232293481722200100) (lf 1925227) (lf 1925227))) (node (node (lf 112711552835717) (lf 1026920779659116598) (lf 112711552835717) (lf 112711552835717)) (node (lf 129204361732267) (lf 8486484164185122619456) (lf 129204361732267) (lf 129204361732267)) (node (lf 58829174317131) (lf 7453376393276635529224) (lf 58829174317131) (lf 58829174317131)) (node (lf 7986667575) (lf 8191237171017337569328) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836931262867980292) (lf 1053962168901124186) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362477585) (lf 1103464381204840456) (lf 4362477585) (lf 4362477585)) (node (lf 14698569875) (lf 882806691430170636) (lf 14698569875) (lf 14698569875)) (lf 3195149)) (node (node (lf 15944730714125) (lf 8412580083304722071596) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276699) (lf 134705745018918) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272225) (lf 828759098526138390) (lf 15101272225) (lf 15101272225)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 10469212171) (lf 4630683653) (lf 4630683653)) (node (lf 55528894275619) (lf 981884780365398070) (lf 55528894275619) (lf 55528894275619)) (node (lf 918844288368394372) (lf 8191075019440519381000) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1062978719843958954) (lf 7305793448880598712356) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1187979) (lf 1008911878707740736) (lf 1187979) (lf 1187979)) (node (lf 24741897609229) (lf 8634058121173113978952) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167996997) (lf 7010429357724455305228) (lf 5167996997) (lf 5167996997)) (node (lf 9445854497302812360920) (lf 127556503666756) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10805764245) (lf 8043555121041219354652) (lf 10805764245) (lf 10805764245)) (node (lf 12282388643) (lf 1103478675124649996) (lf 12282388643) (lf 12282388643)) (node (lf 15101272265) (lf 828750302298767380) (lf 15101272265) (lf 15101272265)) (lf 3211543)) (node (node (lf 2214846487) (lf 981879282807259180) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405495) (lf 134703463465030) (lf 106115691405495) (lf 106115691405495)) (node (lf 1876069) (lf 1071984264730230806) (lf 1876069) (lf 1876069)) (lf 3342663))) (node (node (node (lf 319495) (lf 94563771711499) (lf 319495) (lf 319495)) (node (lf 125355869642884) (lf 8265042167208377647162) (lf 125355869642884) (lf 125355869642884)) (node (lf 927851487757353094) (lf 7453232278088559411208) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040943823) (lf 972878685722574886) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140957193) (lf 981896878013235276) (lf 1140957193) (lf 1140957193)) (node (lf 1062946280693907620) (lf 15301640278) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449731147) (lf 828747003226963980) (lf 7449731147) (lf 7449731147)) (node (lf 16577847487) (lf 8781541996272953114686) (lf 16577847487) (lf 16577847487))) (node (node (lf 12416458889) (lf 102265050841116) (lf 12416458889) (lf 12416458889)) (node (lf 11437512784544503578646) (lf 1103473178237517846) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060489244826) (lf 7305793440084505690132) (lf 122060489244826) (lf 122060489244826)) (lf 3227943)) (node (node (lf 12819095703) (lf 12885426228) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 134705745477726) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808365639) (lf 7969849208440028119066) (lf 61029808365639) (lf 61029808365639)) (lf 3277151)))) (node (node (node (node (lf 548883) (lf 3408241) (lf 548883) (lf 548883)) (node (lf 106113677893777) (lf 16643981364) (lf 106113677893777) (lf 106113677893777)) (node (lf 5570601027) (lf 7231790284410349322248) (lf 5570601027) (lf 5570601027)) (node (lf 9076870068535266164902) (lf 127555698163744) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1663115) (lf 126452897726516) (lf 1663115) (lf 1663115)) (node (lf 162730271342600) (lf 9150503900445091135552) (lf 162730271342600) (lf 162730271342600)) (node (lf 14564270277) (lf 999900281473581064) (lf 14564270277) (lf 14564270277)) (node (lf 1859795) (lf 7969849217236121141290) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 16644137080) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 1053962166686400598) (lf 12819226795) (lf 12819226795)) (node (lf 15101141137) (lf 1044926382410612748) (lf 15101141137) (lf 15101141137)) (lf 3318163)) (node (node (lf 102815008776339) (lf 1026915279751774252) (lf 102815008776339) (lf 102815008776339)) (node (lf 136902151184567) (lf 134702523777060) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321375) (lf 1044923084546768918) (lf 15101321375) (lf 15101321375)) (lf 3473717))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 112162400469046) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 7453178234893030866952) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630363545428901930) (lf 7969759141945038684196) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 7527046280383705464964) (lf 900822189115768890) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102816082649251) (lf 8043699260418551283784) (lf 102816082649251) (lf 102816082649251)) (node (lf 113813212455107) (lf 7969903241739952013320) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023655) (lf 7969885249331675054128) (lf 2023655) (lf 2023655))) (node (node (lf 10537312389) (lf 1053965467167572064) (lf 10537312389) (lf 10537312389)) (node (lf 106114751766673) (lf 1103478674856214536) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106488855) (lf 1071957875780075532) (lf 48934106488855) (lf 48934106488855)) (lf 3326221)) (node (node (lf 2214830093) (lf 8043681230626878980140) (lf 2214830093) (lf 2214830093)) (node (lf 104466155454618) (lf 1103490771766001706) (lf 104466155454618) (lf 104466155454618)) (node (lf 6913040483) (lf 8191147084731138834454) (lf 6913040483) (lf 6913040483)) (lf 3473729))) (node (node (node (lf 11074084997) (lf 981870490002604060) (lf 11074084997) (lf 11074084997)) (node (lf 3557072901) (lf 1116992771199778870) (lf 3557072901) (lf 3557072901)) (node (lf 1026932878649892996) (lf 828752500516749320) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906726061) (lf 828755801064947750) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695889) (lf 13422878792) (lf 1695889) (lf 1695889)) (node (lf 1351106279510409228) (lf 119860458373196) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13758980293) (lf 7969660049559096819724) (lf 13758980293) (lf 13758980293)) (node (lf 9445854496202495295672) (lf 999907981276201030) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10805764233) (lf 837755296490618908) (lf 10805764233) (lf 10805764233)) (node (lf 837769598262853778) (lf 134705744805900) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794139) (lf 6494001592850987663380) (lf 1794139) (lf 1794139)) (lf 3326231)) (node (node (lf 4228112411) (lf 8634058105779951190060) (lf 4228112411) (lf 4228112411)) (node (lf 12953575607) (lf 134706147819630) (lf 12953575607) (lf 12953575607)) (node (lf 128108474425509) (lf 7010483408616565243930) (lf 128108474425509) (lf 128108474425509)) (lf 3244363))) (node (node (node (lf 1368199) (lf 1053936877918584843) (lf 1368199) (lf 1368199)) (node (lf 30239724199971) (lf 12482953274) (lf 30239724199971) (lf 30239724199971)) (node (lf 1035941177349128326) (lf 828755799051681800) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1076488969238724782) (lf 1044939578295173158) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3288473609) (lf 1117004867103031372) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 123159932829786) (lf 1433647) (lf 1433647)) (node (lf 1695947) (lf 6272613637970259607564) (lf 1695947) (lf 1695947)) (node (lf 140753999085758) (lf 1044943978355015748) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 828750302433935496) (lf 10469687324) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015777091735) (lf 1103503964563554326) (lf 105015777091735) (lf 105015777091735)) (node (lf 745549) (lf 8781532965983954173972) (lf 745549) (lf 745549)) (lf 3457321)) (node (node (lf 53328528777233) (lf 1026926274868150324) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691389105) (lf 5903588682303826657288) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407277777123) (lf 6493992592248802672672) (lf 131407277777123) (lf 131407277777123)) (lf 3391845)))) (node (node (node (node (lf 1138821) (lf 3539313) (lf 1138821) (lf 1138821)) (node (lf 15100813457) (lf 1035947767908483124) (lf 15100813457) (lf 15100813457)) (node (lf 13356277955) (lf 6051207670890045292552) (lf 13356277955) (lf 13356277955)) (node (lf 136904835915977) (lf 1044942876427452448) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000833945388945089052676) (lf 900819990092513334) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58826892337187) (lf 125357211287616) (lf 58826892337187) (lf 58826892337187)) (node (lf 128106595131529) (lf 7305766411889671651336) (lf 128106595131529) (lf 128106595131529)) (node (lf 2040053) (lf 882806693846089776) (lf 2040053) (lf 2040053))) (node (node (lf 10403111059) (lf 123154362794070) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 8634103167064992415834) (lf 16040583343) (lf 16040583343)) (node (lf 123159128408208) (lf 1044928581433901068) (lf 123159128408208) (lf 123159128408208)) (lf 3547567)) (node (node (lf 8043492070650799079562) (lf 8043600165833586163756) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1531963) (lf 1103503965503078436) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 6493992586751244533782) (lf 1843297) (lf 1843297)) (lf 3424567))) (node (node (node (lf 872488965) (lf 1105931) (lf 872488965) (lf 872488965)) (node (lf 12013854883) (lf 9150503894947532996662) (lf 12013854883) (lf 12013854883)) (node (lf 11953940561512599404548) (lf 6272613635771236352008) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 130307900137643) (lf 7231916400593078714404) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 253969) (lf 102260353220619) (lf 253969) (lf 253969)) (node (lf 6862972516324592599178) (lf 123158724870216) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129206375243971) (lf 5534689831825006821388) (lf 129206375243971) (lf 129206375243971)) (node (lf 206716307161176) (lf 8191327243009885143088) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10256777031044682629126) (lf 1053967666190827620) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105564995960976) (lf 1103490769484300296) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332287348809) (lf 7969885229540465754124) (lf 53332287348809) (lf 53332287348809)) (lf 3260687)) (node (node (lf 88521223348365) (lf 8412634126500250615852) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356244535) (lf 134702523875376) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772459235) (lf 891813891356016662) (lf 15772459235) (lf 15772459235)) (lf 3195205))) (node (node (node (lf 13221601413) (lf 819749699241558060) (lf 13221601413) (lf 13221601413)) (node (lf 55528894341157) (lf 9150566945342316298294) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687899719) (lf 7969732104954111623176) (lf 56630687899719) (lf 56630687899719)) (node (lf 1067481769849749676) (lf 7453277330577507614758) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1302663) (lf 1008916276754251848) (lf 1302663) (lf 1302663)) (node (lf 95119232770189) (lf 128656551526476) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871693) (lf 6124994649384040972300) (lf 130305886871693) (lf 130305886871693)) (node (lf 17181868268) (lf 999917876880851032) (lf 17181868268) (lf 17181868268))) (node (node (lf 14563860617) (lf 981870486713958428) (lf 14563860617) (lf 14563860617)) (node (lf 1387137825643986964) (lf 1103473178103300116) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232909905995) (lf 8191102047635353419796) (lf 52232909905995) (lf 52232909905995)) (lf 3277083)) (node (node (lf 6375858207) (lf 9150611975841031946284) (lf 6375858207) (lf 6375858207)) (node (lf 105015911309471) (lf 134705745264708) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108474179749) (lf 6493992588950267789338) (lf 128108474179749) (lf 128108474179749)) (lf 3277139))) (node (node (node (lf 9740205138888510980100) (lf 109960223064116) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127005875298467) (lf 126456320278586) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964745) (lf 7010555456314998652936) (lf 48933166964745) (lf 48933166964745)) (node (lf 974947) (lf 1044942876830105638) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 14630469643) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 136354072559706) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 6125057699778824273932) (lf 13893198023) (lf 13893198023)) (node (lf 2105593) (lf 1044946177512521798) (lf 2105593) (lf 2105593))) (node (node (lf 972878685320429704) (lf 126454307012636) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105015642841239) (lf 134705744920602) (lf 105015642841239) (lf 105015642841239)) (node (lf 630813) (lf 8781559987581718446100) (lf 630813) (lf 630813)) (lf 3244331)) (node (node (lf 10625756950164884652048) (lf 13690830900) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115288670369) (lf 828739306377019400) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407277777095) (lf 7231871362397781671968) (lf 131407277777095) (lf 131407277777095)) (lf 3359079))))) (node (node (node (node (node (lf 155653) (lf 3391851) (lf 155653) (lf 155653)) (node (lf 106113677910173) (lf 1117004865827602484) (lf 106113677910173) (lf 106113677910173)) (node (lf 1153027620231119024) (lf 8190984947447971807240) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407143526599) (lf 7453250305681208459296) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 106507) (lf 9060401204) (lf 106507) (lf 106507)) (node (lf 1035927981531652230) (lf 9150566947541339553850) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125765) (lf 8191147077034557440008) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023669) (lf 1044957170481479718) (lf 2023669) (lf 2023669))) (node (node (lf 1319057) (lf 15301640203) (lf 1319057) (lf 1319057)) (node (lf 7449468967) (lf 126459138850916) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 7969732107153134878732) (lf 16040845519) (lf 16040845519)) (lf 17248821441)) (node (node (lf 85232590831888008332066826) (lf 819749693805723692) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7010591510958326464662) (lf 1103489671583268896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12913153249393756454942) (lf 6125012669280108625942) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391789))) (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 8043618185729653817398) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 7305586267904576503816) (lf 14161600707) (lf 14161600707)) (node (lf 1117020816129425608) (lf 6494001601647080685604) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112711552868493) (lf 100061329932299) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884532267569981440010) (lf 1026926274868330560) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8560262138234951729288) (lf 7969876220142187741192) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8121147447) (lf 8781505959779352690736) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 136348502523990) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477613) (lf 9150621013826612281444) (lf 4362477613) (lf 4362477613)) (node (lf 5839151123) (lf 8191147079233580695564) (lf 5839151123) (lf 5839151123)) (lf 3260681)) (node (node (lf 18143888236565) (lf 105564659515436) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414162721943142426) (lf 1103486373450989606) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 17248821471) (lf 7969741119849947774998) (lf 17248821471) (lf 17248821471)) (lf 3162431))) (node (node (node (lf 2483134469) (lf 819740903416971292) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 126456051843126) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 7305631303900850290696) (lf 125907571875973) (lf 125907571875973)) (node (lf 1071986469458690250) (lf 972878685588357156) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 647199) (lf 12886007872) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 981894675970048072) (lf 1417261) (lf 1417261)) (node (lf 8634058124478226456714) (lf 6272559594774731063308) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 141303956185305) (lf 891820490707484740) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12282224791) (lf 774704901304713244) (lf 12282224791) (lf 12282224791)) (node (lf 3557187603) (lf 1103463281961631756) (lf 3557187603) (lf 3557187603)) (node (lf 1549304248486510664) (lf 828747003763834900) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3227925)) (node (node (lf 87971467526284) (lf 126455380754476) (lf 87971467526284) (lf 87971467526284)) (node (lf 11732417495893935505438) (lf 134705745100848) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504007331) (lf 1044942875756363798) (lf 15504007331) (lf 15504007331)) (lf 3227975))) (node (node (node (lf 1105927) (lf 11543085067) (lf 1105927) (lf 1105927)) (node (lf 1026915284114751620) (lf 7527172404258653405242) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768159698950) (lf 7010510420318724866056) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503516619794991923246) (lf 882806693175001126) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695919) (lf 13691314252) (lf 1695919) (lf 1695919)) (node (lf 130304007577741) (lf 9150593979034708475980) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 6125012663782550487052) (lf 1695823) (lf 1695823)) (node (lf 17248936127) (lf 7969876249829001691198) (lf 17248936127) (lf 17248936127))) (node (node (lf 12416360585) (lf 100066027552796) (lf 12416360585) (lf 12416360585)) (node (lf 34638307581975) (lf 1103500665894404116) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 972878684514615316) (lf 122610245001371) (lf 122610245001371)) (lf 3277089)) (node (node (lf 10671579287) (lf 981886979388424244) (lf 10671579287) (lf 10671579287)) (node (lf 12819292319) (lf 1103503968992739416) (lf 12819292319) (lf 12819292319)) (node (lf 9003074083391570215076) (lf 7453250302382673575962) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178845)))) (node (node (node (node (lf 286731) (lf 3285391) (lf 286731) (lf 286731)) (node (lf 10805813393) (lf 15301640244) (lf 10805813393) (lf 10805813393)) (node (lf 1597507) (lf 6124985639985762959368) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 1044931881311010848) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1155211) (lf 123154362794036) (lf 1155211) (lf 1155211)) (node (lf 3288653833) (lf 112163071557696) (lf 3288653833) (lf 3288653833)) (node (lf 15638012103) (lf 882806691161735176) (lf 15638012103) (lf 15638012103)) (node (lf 2023651) (lf 1044931881982099498) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 15704612970) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 136355146301546) (lf 12819243183) (lf 12819243183)) (node (lf 15101173961) (lf 7231871351402665394188) (lf 15101173961) (lf 15101173961)) (lf 3260675)) (node (node (lf 102814874558611) (lf 94563771777068) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653869361651826838) (lf 1103473179177041956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321435) (lf 6493974572352735019030) (lf 15101321435) (lf 15101321435)) (lf 3375413))) (node (node (node (lf 1335435) (lf 3473785) (lf 1335435) (lf 1335435)) (node (lf 2886000675) (lf 8633941017687197483062) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 5903651732698609958920) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030076604459) (lf 7969741127546529169444) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552966797) (lf 1035927978913873974) (lf 112711552966797) (lf 112711552966797)) (node (lf 102815948431523) (lf 9150566950839874437184) (lf 102815948431523) (lf 102815948431523)) (node (lf 99739700883462732043010058) (lf 7969885227341442498568) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040055) (lf 1044942877501194288) (lf 2040055) (lf 2040055))) (node (node (lf 1243008891726479364) (lf 1117012563684425818) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 532529) (lf 1103469878763061256) (lf 532529) (lf 532529)) (node (lf 119860928987282) (lf 891813890684928012) (lf 119860928987282) (lf 119860928987282)) (lf 3244301)) (node (node (lf 1946378261) (lf 9150449846254446313516) (lf 1946378261) (lf 1946378261)) (node (lf 105015911211163) (lf 1103512761730449446) (lf 105015911211163) (lf 105015911211163)) (node (lf 17248821409) (lf 7231916392896497319958) (lf 17248821409) (lf 17248821409)) (lf 3375425))) (node (node (node (lf 4630814725) (lf 10470121500) (lf 4630814725) (lf 4630814725)) (node (lf 3557138469) (lf 1008906378532274230) (lf 3557138469) (lf 3557138469)) (node (lf 8412634141899923931268) (lf 1044923083607244808) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1071985919098699946) (lf 1044942876695887908) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187975) (lf 1035933476472012864) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 9150566955237920948296) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 7231790286609372577804) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445854497302812360888) (lf 1071964475802632260) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10134659209) (lf 8412490002516081475612) (lf 10134659209) (lf 10134659209)) (node (lf 12282388627) (lf 134702523580428) (lf 12282388627) (lf 12282388627)) (node (lf 16711950553) (lf 6125057704176870785044) (lf 16711950553) (lf 16711950553)) (lf 3227927)) (node (node (lf 4228128799) (lf 8265123224305089069100) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405487) (lf 134704671424600) (lf 106115691405487) (lf 106115691405487)) (node (lf 195719848542276) (lf 6125039693076896153626) (lf 195719848542276) (lf 195719848542276)) (lf 3457353))) (node (node (node (lf 581639) (lf 1008900883591462956) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 112162668904506) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 7969741112153366380552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943791) (lf 999900283486847014) (lf 16040943791) (lf 16040943791))) (node (node (lf 2214731789) (lf 981896878281670732) (lf 2214731789) (lf 2214731789)) (node (lf 1062946280693907596) (lf 15435874390) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989319) (lf 7231817308207136849932) (lf 6375989319) (lf 6375989319)) (node (lf 16577716415) (lf 7969903271426765963326) (lf 16577716415) (lf 16577716415))) (node (node (lf 14563942537) (lf 105563585773596) (lf 14563942537) (lf 14563942537)) (node (lf 11437512780695877238806) (lf 1103478675795738646) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122060489179290) (lf 7969876226739257507860) (lf 122060489179290) (lf 122060489179290)) (lf 3260711)) (node (node (lf 14966579351) (lf 105558888153140) (lf 14966579351) (lf 14966579351)) (node (lf 175926223028272) (lf 134706148212846) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808136231) (lf 7305793443383040573466) (lf 61029808136231) (lf 61029808136231)) (lf 3318163)))) (node (node (node (node (lf 548899) (lf 3441009) (lf 548899) (lf 548899)) (node (lf 123705863938193) (lf 119852807929908) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033746499) (lf 7305577260705321746440) (lf 5033746499) (lf 5033746499)) (node (lf 9076870067985174806694) (lf 7305766425083811184672) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155085) (lf 136348502523956) (lf 1155085) (lf 1155085)) (node (lf 162730942431240) (lf 12885606464) (lf 162730942431240) (lf 162730942431240)) (node (lf 15638012101) (lf 127555697967112) (lf 15638012101) (lf 15638012101)) (node (lf 1859763) (lf 7453367404769078444074) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 119855827861590) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 1035953265466703958) (lf 16040452267) (lf 16040452267)) (node (lf 123159128408264) (lf 7010528436916257636364) (lf 123159128408264) (lf 123159128408264)) (lf 3326211)) (node (node (lf 120409073901723) (lf 1035922479140732972) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622839) (lf 1103489671851704356) (lf 16711622839) (lf 16711622839)) (node (lf 14967070927) (lf 8781370837496880168982) (lf 14967070927) (lf 14967070927)) (lf 3522869))) (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 8043699250522946633782) (lf 12013838499) (lf 12013838499)) (node (lf 11953832472922519257092) (lf 7969687068957837836296) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1630361895557480490) (lf 1044928583044513828) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7527046286980976582794) (lf 12483354682) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 129204361715875) (lf 8633995070778330677320) (lf 129204361715875) (lf 129204361715875)) (node (lf 120410416455883) (lf 8191327221019652587528) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023607) (lf 1044943977012838448) (lf 2023607) (lf 2023607))) (node (node (lf 85771907383428) (lf 1053965465221333003) (lf 85771907383428) (lf 85771907383428)) (node (lf 864788446912544912) (lf 134702523547656) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 47834326425623) (lf 8191210129628363997196) (lf 47834326425623) (lf 47834326425623)) (lf 3162383)) (node (node (lf 88521223397525) (lf 8265042159511796252716) (lf 88521223397525) (lf 88521223397525)) (node (lf 104466155389082) (lf 1103503965905731626) (lf 104466155389082) (lf 104466155389082)) (node (lf 7181475939) (lf 1044931880639922198) (lf 7181475939) (lf 7181475939)) (lf 3522881))) (node (node (node (lf 13221568645) (lf 1053928081825431563) (lf 13221568645) (lf 13221568645)) (node (lf 6778429477) (lf 8265123229802647207990) (lf 6778429477) (lf 6778429477)) (node (lf 1630279) (lf 7231862342004387381256) (lf 1630279) (lf 1630279)) (node (lf 15906676941) (lf 828759099599880230) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302667) (lf 13422362635) (lf 1302667) (lf 1302667)) (node (lf 97318390292645) (lf 123158993305676) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906480331) (lf 8191020978444014092300) (lf 15906480331) (lf 15906480331)) (node (lf 2105589) (lf 127556637884486) (lf 2105589) (lf 2105589))) (node (node (lf 12416458903) (lf 864776894657495068) (lf 12416458903) (lf 12416458903)) (node (lf 1387137825643986964) (lf 1103464382010146836) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107586635) (lf 828753600833699860) (lf 6107586635) (lf 6107586635)) (lf 3162395)) (node (node (lf 6375596059) (lf 9150566939844758159404) (lf 6375596059) (lf 6375596059)) (node (lf 12953575599) (lf 134705745215550) (lf 12953575599) (lf 12953575599)) (node (lf 125909316706469) (lf 7305631313796454940698) (lf 125909316706469) (lf 125909316706469)) (lf 3260747))) (node (node (node (lf 1630343) (lf 1116987274916986924) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 119859250413626) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 7305676339897124077576) (lf 1646665) (lf 1646665)) (node (lf 3014766) (lf 7305793449980110340134) (lf 3014766) (lf 3014766))) (node (node (lf 3288604689) (lf 1106006) (lf 3288604689) (lf 3288604689)) (node (lf 3288719403) (lf 125358956118106) (lf 3288719403) (lf 3288719403)) (node (lf 1695943) (lf 828750301761896460) (lf 1695943) (lf 1695943)) (node (lf 140753998954686) (lf 1044946177378304068) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 972865490509791368) (lf 119857237147676) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 101717107859607) (lf 134705744887830) (lf 101717107859607) (lf 101717107859607)) (node (lf 745501) (lf 8191246162823429537812) (lf 745501) (lf 745501)) (lf 3522857)) (node (node (lf 53330676293661) (lf 1116998268757737524) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691389089) (lf 6124949611188743929864) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108608643271) (lf 7305649331493499338784) (lf 128108608643271) (lf 128108608643271)) (lf 3424613)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 15101075617) (lf 1026943867054456884) (lf 15101075617) (lf 15101075617)) (node (lf 13624713411) (lf 6124994647185017716744) (lf 13624713411) (lf 13624713411)) (node (lf 136904835899593) (lf 8781532972581023940640) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81000834017446539126980612) (lf 12214919222) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 126456722931776) (lf 58827831877675) (lf 58827831877675)) (node (lf 15638143177) (lf 7453340364479616499720) (lf 15638143177) (lf 15638143177)) (node (lf 2007269) (lf 891813893100847152) (lf 2007269) (lf 2007269))) (node (node (lf 12013723795) (lf 123151745466379) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 9150612001129799385178) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123159128375440) (lf 828759097855049740) (lf 123159128375440) (lf 123159128375440)) (lf 3383707)) (node (node (lf 8043618172539944263818) (lf 8412535047308448284716) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34638576050203) (lf 134705745002532) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018337) (lf 6494001593950499291158) (lf 53332690018337) (lf 53332690018337)) (lf 3522871))) (node (node (node (lf 1409359877) (lf 9060401163) (lf 1409359877) (lf 1409359877)) (node (lf 15235080355) (lf 12214517814) (lf 15235080355) (lf 15235080355)) (node (lf 11953940561512800755716) (lf 6493974564656153624584) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 131407411962059) (lf 7305703376888051138596) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385041) (lf 981886979388424203) (lf 385041) (lf 385041)) (node (lf 8633859947400709554314) (lf 125357748158536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314784459) (lf 5682263784414951669772) (lf 129207314784459) (lf 129207314784459)) (node (lf 25233924214) (lf 1044953872617635888) (lf 25233924214) (lf 25233924214))) (node (node (lf 10256777044238822162438) (lf 1053967664244621323) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105564995944592) (lf 1103492968507588616) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526963769431) (lf 1044943974596919308) (lf 66526963769431) (lf 66526963769431)) (lf 3293455)) (node (node (lf 720662262378037388) (lf 11543429164) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356244511) (lf 1103489672657010736) (lf 35738356244511) (lf 35738356244511)) (node (lf 15369789635) (lf 972878684648833046) (lf 15369789635) (lf 15369789635)) (lf 3227973))) (node (node (node (lf 11074183301) (lf 864785695783780396) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565667) (lf 8634103147273783115830) (lf 125905692565667) (lf 125905692565667)) (node (lf 98530627489893313900199942) (lf 1044925282630533128) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 7969786164642314584102) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 1026930675263766600) (lf 1433735) (lf 1433735)) (node (lf 130303739125925) (lf 136353133035596) (lf 130303739125925) (lf 130303739125925)) (node (lf 15906480325) (lf 6272568601973985820684) (lf 15906480325) (lf 15906480325)) (node (lf 17249001711) (lf 127557845844056) (lf 17249001711) (lf 17249001711))) (node (node (lf 14564139159) (lf 1008892084880834588) (lf 14564139159) (lf 14564139159)) (node (lf 169328347742228) (lf 1103478675661520916) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232909840411) (lf 7453250299084138692628) (lf 52232909840411) (lf 52232909840411)) (lf 3293467)) (node (node (lf 10805829787) (lf 9150638997438796218412) (lf 10805829787) (lf 10805829787)) (node (lf 12819325111) (lf 1103500669249847366) (lf 12819325111) (lf 12819325111)) (node (lf 130307497435301) (lf 7231862351899992031258) (lf 130307497435301) (lf 130307497435301)) (lf 3178841))) (node (node (node (lf 13490004101) (lf 112159514787892) (lf 13490004101) (lf 13490004101)) (node (lf 127005875364007) (lf 128655343566906) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 7231916385199915925512) (lf 48933166948361) (lf 48933166948361)) (node (lf 974899) (lf 7969885243834116915238) (lf 974899) (lf 974899))) (node (node (lf 1187981) (lf 14630871130) (lf 1187981) (lf 1187981)) (node (lf 3154468903) (lf 125359358771296) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 6272631652368769122316) (lf 14966972619) (lf 14966972619)) (node (lf 2105569) (lf 1044953874094030918) (lf 2105569) (lf 2105569))) (node (node (lf 972878685320413320) (lf 128653330300956) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 100617327796375) (lf 1103472079396962336) (lf 100617327796375) (lf 100617327796375)) (node (lf 1567305452923486236) (lf 1044953870738587668) (lf 1567305452923486236) (lf 1567305452923486236)) (lf 3260715)) (node (node (lf 10625756967207516225564) (lf 981896874993221684) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197695665) (lf 7231754255613330292744) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407277777063) (lf 7305658338692754096160) (lf 131407277777063) (lf 131407277777063)) (lf 3408231))))) (node (node (node (node (node (lf 548869) (lf 3441003) (lf 548869) (lf 548869)) (node (lf 123705863954589) (lf 704564) (lf 123705863954589) (lf 123705863954589)) (node (lf 1153027620231119008) (lf 5534689829625983565832) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 135805726941383) (lf 828759099197227040) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 221195) (lf 5771788299) (lf 221195) (lf 221195)) (node (lf 8486322024707295297670) (lf 9150639005135377612858) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147973) (lf 1044931879700398088) (lf 128106595147973) (lf 128106595147973)) (node (lf 2007267) (lf 1071984265803972646) (lf 2007267) (lf 2007267))) (node (node (lf 1450129) (lf 15436144742) (lf 1450129) (lf 1450129)) (node (lf 7449600047) (lf 128658162139236) (lf 7449600047) (lf 7449600047)) (node (lf 13893214409) (lf 1044925282898968588) (lf 13893214409) (lf 13893214409)) (lf 3162371)) (node (node (lf 85232590957989897410068490) (lf 837764092583641132) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651925158) (lf 1103490771094913056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913153249393488019486) (lf 7010456384819777716246) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3440941))) (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 8412553067204515938358) (lf 2885984291) (lf 2885984291)) (node (lf 15235342531) (lf 7969669054559328321544) (lf 15235342531) (lf 15235342531)) (node (lf 136355080093896) (lf 828753601907441700) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 95118293049477) (lf 1008906381149601846) (lf 95118293049477) (lf 95118293049477)) (node (lf 96218878664867) (lf 8265123235300205346880) (lf 96218878664867) (lf 96218878664867)) (node (lf 1663051) (lf 8191237149027105013768) (lf 1663051) (lf 1663051)) (node (lf 7986798679) (lf 7305793455477668479024) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 1026940571136852058) (lf 1220629) (lf 1220629)) (node (lf 401453) (lf 1103458883646619656) (lf 401453) (lf 401453)) (node (lf 12470404365078690807826) (lf 1044931879968833548) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3326217)) (node (node (lf 18143888236557) (lf 864785692227010604) (lf 18143888236557) (lf 18143888236557)) (node (lf 11584834533905444192282) (lf 1103489671985922086) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101321377) (lf 8191102048734865047574) (lf 15101321377) (lf 15101321377)) (lf 3244351))) (node (node (node (lf 4630618117) (lf 918820095219302428) (lf 4630618117) (lf 4630618117)) (node (lf 3557072931) (lf 128655075131446) (lf 3557072931) (lf 3557072931)) (node (lf 125907840311429) (lf 7453205256490795139080) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071986469458690218) (lf 127555698196516) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 647215) (lf 12885426187) (lf 647215) (lf 647215)) (node (lf 26941055131685) (lf 8265123239698251857992) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058124478159274122) (lf 6493920523659648335884) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 141303956185273) (lf 972885284000301124) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 100615985488019) (lf 7527046286976412385308) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959873587) (lf 1103466580496564236) (lf 3959873587) (lf 3959873587)) (node (lf 12691900407449987498056) (lf 7969687075554907602964) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3277077)) (node (node (lf 1302559) (lf 128654404042796) (lf 1302559) (lf 1302559)) (node (lf 11732417495893667069982) (lf 1103512762401538096) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15772442819) (lf 8191246163922941165590) (lf 15772442819) (lf 15772442819)) (lf 3260743))) (node (node (node (lf 73735) (lf 11543863340) (lf 73735) (lf 73735)) (node (lf 125355399856260) (lf 109963645616186) (lf 125355399856260) (lf 125355399856260)) (node (lf 127007083520195) (lf 7231871349203642138632) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040943847) (lf 891813892429758502) (lf 16040943847) (lf 16040943847))) (node (node (lf 7600842271574581133446) (lf 13690830859) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130303739076749) (lf 14630469718) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 6272586616372495335436) (lf 5302214727) (lf 5302214727)) (node (lf 17248805055) (lf 8191237178713918963774) (lf 17248805055) (lf 17248805055))) (node (node (lf 14563844233) (lf 8043600157037493141532) (lf 14563844233) (lf 14563844233)) (node (lf 65424633159703) (lf 134705744871444) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410684874907) (lf 127555698065428) (lf 120410684874907) (lf 120410684874907)) (lf 3162407)) (node (node (lf 12819095707) (lf 1008908577555300404) (lf 12819095707) (lf 12819095707)) (node (lf 7084410014100092207262) (lf 134705745428568) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9003074085041038983332) (lf 7969786158045244817434) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162463)))) (node (node (node (node (lf 548875) (lf 3309935) (lf 548875) (lf 548875)) (node (lf 12953329821) (lf 15435874356) (lf 12953329821) (lf 12953329821)) (node (lf 4765294659) (lf 6493920521460625080328) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 882806692772347936) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1269899) (lf 125351036878859) (lf 1269899) (lf 1269899)) (node (lf 3288637449) (lf 8043699256020504772672) (lf 3288637449) (lf 3288637449)) (node (lf 13490512009) (lf 891813890416492552) (lf 13490512009) (lf 13490512009)) (node (lf 2023635) (lf 891813892698193962) (lf 2023635) (lf 2023635))) (node (node (lf 5570207763) (lf 16644104312) (lf 5570207763) (lf 5570207763)) (node (lf 16040468655) (lf 1008926169741606998) (lf 16040468655) (lf 16040468655)) (node (lf 13758963857) (lf 7453232280287582666764) (lf 13758963857) (lf 13758963857)) (lf 3285391)) (node (node (lf 120407060603027) (lf 981879282806980652) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653868811560468630) (lf 1103475378200330276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195679) (lf 7010483406417541988374) (lf 123710025195679) (lf 123710025195679)) (lf 3391797))) (node (node (node (lf 1597579) (lf 3539321) (lf 1597579) (lf 1597579)) (node (lf 3422871587) (lf 109963377180726) (lf 3422871587) (lf 3422871587)) (node (lf 1613893) (lf 6272586614173472079880) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098570) (lf 1044926384021225508) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 6346382602072256233604) (lf 1053942377423388726) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129204227498147) (lf 9150639008433912496192) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291179273090748661770) (lf 8191246156226359771144) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712130791) (lf 8781532981377116962864) (lf 16712130791) (lf 16712130791))) (node (node (lf 1243022085866012676) (lf 1026943869403299936) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 4362477585) (lf 1103472077786349576) (lf 4362477585) (lf 4362477585)) (node (lf 52232775721031) (lf 972878683977744396) (lf 52232775721031) (lf 52232775721031)) (lf 3260685)) (node (node (lf 18143888187405) (lf 7527172396562072010796) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816351084699) (lf 1103478677137915946) (lf 102816351084699) (lf 102816351084699)) (node (lf 1153045214564909216) (lf 7305703369191469744150) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3408193))) (node (node (node (lf 9463472261) (lf 85770967367708) (lf 9463472261) (lf 9463472261)) (node (lf 3020201989) (lf 1026920777310191670) (lf 3020201989) (lf 3020201989)) (node (lf 1026930679425286276) (lf 6272631650169745866760) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726117) (lf 7969885242734605287460) (lf 15906726117) (lf 15906726117))) (node (node (lf 1302673) (lf 1116998269764829248) (lf 1302673) (lf 1302673)) (node (lf 1351106279510458404) (lf 8634085142770878251080) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5167996941) (lf 7305577262904345001996) (lf 5167996941) (lf 5167996941)) (node (lf 9445854497302812229816) (lf 909835988728627270) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12416376981) (lf 8486276978811053899804) (lf 12416376981) (lf 12416376981)) (node (lf 12550824099) (lf 1103490769752735756) (lf 12550824099) (lf 12550824099)) (node (lf 16711885001) (lf 6493992585651732906004) (lf 16711885001) (lf 16711885001)) (lf 3277079)) (node (node (lf 6375612447) (lf 8412697176895033917484) (lf 6375612447) (lf 6375612447)) (node (lf 106115691405471) (lf 134705074077790) (lf 106115691405471) (lf 106115691405471)) (node (lf 195719848542244) (lf 6272613645666841002010) (lf 195719848542244) (lf 195719848542244)) (lf 3162443))) (node (node (node (lf 1122439) (lf 1026915279751708683) (lf 1122439) (lf 1122439)) (node (lf 3691307043) (lf 8043699252721969889338) (lf 3691307043) (lf 3691307043)) (node (lf 1035937878814244998) (lf 1044926382142177288) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911055) (lf 127555698212902) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473613) (lf 1053954470104891403) (lf 3288473613) (lf 3288473613)) (node (lf 1062944631225090188) (lf 15704342614) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731143) (lf 7305604284502109274124) (lf 7449731143) (lf 7449731143)) (node (lf 16040845503) (lf 1044953873557159998) (lf 16040845503) (lf 16040845503))) (node (node (lf 14564139169) (lf 109961632350236) (lf 14564139169) (lf 14564139169)) (node (lf 101717107957927) (lf 1103490770423824406) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410617757850) (lf 8191237155624174780436) (lf 120410617757850) (lf 120410617757850)) (lf 3309863)) (node (node (lf 14966841503) (lf 981890277923356724) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028256) (lf 5460866824533992112136) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400242012121219142) (lf 7969885237237047148570) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3342687)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454621) (lf 126450683002932) (lf 123708011454621) (lf 123708011454621)) (node (lf 5570617411) (lf 7969660047360073564168) (lf 5570617411) (lf 5570617411)) (node (lf 136904835916005) (lf 7969849211738563002400) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 42334217805837) (lf 837769595577647158) (lf 42334217805837) (lf 42334217805837)) (node (lf 1400875) (lf 119859653066816) (lf 1400875) (lf 1400875)) (node (lf 13490495625) (lf 1071957875511640072) (lf 13490495625) (lf 13490495625)) (node (lf 1728691) (lf 1044943976610185258) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 119852807929867) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 9150593986731289870426) (lf 12819226791) (lf 12819226791)) (node (lf 1008919579920498832) (lf 7453250294686092181516) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 3449251)) (node (node (lf 120409073868947) (lf 1116987273641361452) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711688377) (lf 1103490771363348516) (lf 16711688377) (lf 16711688377)) (node (lf 14967070879) (lf 6125057705276382412822) (lf 14967070879) (lf 14967070879)) (lf 3359031))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 8265060179407863906358) (lf 15235063971) (lf 15235063971)) (node (lf 97926681079912863791333380) (lf 6051252706886319079432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407546245323) (lf 828759099465662500) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 7527046286980775231620) (lf 12482723851) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129205167055019) (lf 13422477384) (lf 129205167055019) (lf 129205167055019)) (node (lf 129206509478091) (lf 1044953869933281288) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577781943) (lf 8781541988576371720240) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 1117015861950873696) (lf 1237015) (lf 1237015)) (node (lf 105564995961004) (lf 1103486371437723656) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232641372183) (lf 7305793435686459179020) (lf 52232641372183) (lf 52232641372183)) (lf 3211535)) (node (node (lf 88521223397517) (lf 112161729380396) (lf 88521223397517) (lf 88521223397517)) (node (lf 102816283967642) (lf 134705745051690) (lf 102816283967642) (lf 102816283967642)) (node (lf 7181492323) (lf 8781442895090918227990) (lf 7181492323) (lf 7181492323)) (lf 3547567))) (node (node (node (lf 10000375941) (lf 1053928084040663068) (lf 10000375941) (lf 10000375941)) (node (lf 6778298373) (lf 8412697182392592056374) (lf 6778298373) (lf 6778298373)) (node (lf 47833655337027) (lf 7305649318299359805448) (lf 47833655337027) (lf 47833655337027)) (node (lf 15906676909) (lf 7231916401692590342182) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433739) (lf 109960223178824) (lf 1433739) (lf 1433739)) (node (lf 97318390292621) (lf 125358016593996) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980237) (lf 1044916486805815308) (lf 13758980237) (lf 13758980237)) (node (lf 2105581) (lf 972888582535184458) (lf 2105581) (lf 2105581))) (node (node (lf 14563942551) (lf 10469408796) (lf 14563942551) (lf 14563942551)) (node (lf 169328347856932) (lf 1103466581033435156) (lf 169328347856932) (lf 169328347856932)) (node (lf 6107586587) (lf 7231871355800711905300) (lf 6107586587) (lf 6107586587)) (lf 3195163)) (node (node (lf 4228112407) (lf 8412724198492798189612) (lf 4228112407) (lf 4228112407)) (node (lf 12953575583) (lf 1103490773510832196) (lf 12953575583) (lf 12953575583)) (node (lf 130307766132933) (lf 8781370839695903424538) (lf 130307766132933) (lf 130307766132933)) (lf 3293515))) (node (node (node (lf 1122313) (lf 100064618266676) (lf 1122313) (lf 1122313)) (node (lf 100617059360931) (lf 123157785346106) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933166964805) (lf 7453250292487068925960) (lf 48933166964805) (lf 48933166964805)) (node (lf 24696963120) (lf 7969876236634862157862) (lf 24696963120) (lf 24696963120))) (node (node (lf 9731940489) (lf 704523) (lf 9731940489) (lf 9731940489)) (node (lf 3288719399) (lf 126458467762266) (lf 3288719399) (lf 3288719399)) (node (lf 1827023) (lf 7305631306099873546252) (lf 1827023) (lf 1827023)) (node (lf 140753462083774) (lf 1044953873959813188) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 972878685320429716) (lf 123155772080156) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 135802102669479) (lf 1103469879971020826) (lf 135802102669479) (lf 135802102669479)) (node (lf 794701) (lf 1044943975133790228) (lf 794701) (lf 794701)) (lf 3162411)) (node (node (lf 53330676293649) (lf 13422362676) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691323553) (lf 6272523563778688778248) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608643239) (lf 6494001599448057430048) (lf 128108608643239) (lf 128108608643239)) (lf 3457381)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 123708011454609) (lf 1035951066443415604) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161584323) (lf 6493929528659879837704) (lf 14161584323) (lf 14161584323)) (node (lf 1117020816129425608) (lf 1044943975939096608) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 81000834017453136196747268) (lf 12214255627) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 90067113590792198824411146) (lf 128655746220096) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564270217) (lf 7969849198544423469064) (lf 14564270217) (lf 14564270217)) (node (lf 2023543) (lf 972878686393663536) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 125353386082390) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 9150621008329054142554) (lf 1450033) (lf 1450033)) (node (lf 123158994157712) (lf 7231916387398939181068) (lf 123158994157712) (lf 123158994157712)) (lf 3178761)) (node (node (lf 8043618171440365453450) (lf 102266124582956) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1414164371814629418) (lf 1103512761596231716) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510288929) (lf 828753600967917590) (lf 6510288929) (lf 6510288929)) (lf 3359035))) (node (node (node (lf 2483101701) (lf 774704906874748956) (lf 2483101701) (lf 2483101701)) (node (lf 12013887651) (lf 119858981978166) (lf 12013887651) (lf 12013887651)) (node (lf 125907571876035) (lf 828750301493461000) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407411962027) (lf 7453277329477995986980) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647185) (lf 1008908580172857402) (lf 647185) (lf 647185)) (node (lf 8633913991695816810634) (lf 126457259802696) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314768067) (lf 5903624713299868942348) (lf 129207314768067) (lf 129207314768067)) (node (lf 206716307161176) (lf 1071984266475061296) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10256777044239291965446) (lf 1117018060974129252) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1466419) (lf 1103500665089097736) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 1044953870201716748) (lf 66526426882121) (lf 66526426882121)) (lf 3326223)) (node (node (lf 87971467575444) (lf 119858310889516) (lf 87971467575444) (lf 87971467575444)) (node (lf 35738356211759) (lf 1103490772168654896) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369789603) (lf 127555698081814) (lf 15369789603) (lf 15369789603)) (lf 3342661))) (node (node (node (lf 13221666949) (lf 900814492534374444) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565637) (lf 9150639002936354357302) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 6272640657369000624136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960551) (lf 1044931881713664038) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695879) (lf 1035937874518523976) (lf 1695879) (lf 1695879)) (node (lf 130303739125901) (lf 981896874993303628) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758931085) (lf 6493929530858903093260) (lf 13758931085) (lf 13758931085)) (node (lf 17249001695) (lf 1071975470918910040) (lf 17249001695) (lf 17249001695))) (node (node (lf 10805747849) (lf 1026906483658752028) (lf 10805747849) (lf 10805747849)) (node (lf 1499191) (lf 134702523645972) (lf 1499191) (lf 1499191)) (node (lf 12765570287405265141786) (lf 7231916391796985692180) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3178785)) (node (node (lf 10805829783) (lf 12214255668) (lf 10805829783) (lf 10805829783)) (node (lf 12819325103) (lf 1103503967784779846) (lf 12819325103) (lf 12819325103)) (node (lf 9003074085041039229124) (lf 6272640667264605274138) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227993))) (node (node (node (lf 13490069641) (lf 1105972) (lf 13490069641) (lf 13490069641)) (node (lf 819750800901554310) (lf 136351925076026) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1477220814650114056) (lf 7305703361494888349704) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 811091) (lf 1044943976341749798) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 15033491552) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 126458870415456) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 6493992581253686394892) (lf 16040714443) (lf 16040714443)) (node (lf 2105537) (lf 8781623065464292442182) (lf 2105537) (lf 2105537))) (node (node (lf 1269787) (lf 136349911810076) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 1103473178908606496) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 8781623037976501747732) (lf 1826911) (lf 1826911)) (lf 3309867)) (node (node (lf 10625756967207516225552) (lf 1008918473160097844) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 141300197695649) (lf 7305541231908302716936) (lf 141300197695649) (lf 141300197695649)) (node (lf 135805324288199) (lf 7969741125347505913888) (lf 135805324288199) (lf 135805324288199)) (lf 3424615))))) (node (node (node (node (node (lf 155655) (lf 3457387) (lf 155655) (lf 155655)) (node (lf 12953329823) (lf 14630469684) (lf 12953329823) (lf 12953329823)) (node (lf 1153027620231053472) (lf 5903624711100845686792) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 131407143297191) (lf 7231916398394055458848) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 352267) (lf 9328836660) (lf 352267) (lf 352267)) (node (lf 3288653861) (lf 109964048269376) (lf 3288653861) (lf 3288653861)) (node (lf 110514274869385) (lf 8781442887394336833544) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007251) (lf 7305703380186586021930) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 15435874315) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 136354743648356) (lf 11879702699) (lf 11879702699)) (node (lf 15101190349) (lf 6272640659568023879692) (lf 15101190349) (lf 15101190349)) (lf 3195139)) (node (node (lf 102815008792731) (lf 864785690750517292) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361651925142) (lf 1103500666699710496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12913148743045081579550) (lf 8781343815899115896854) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3457325))) (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 3422855203) (lf 105565330604086) (lf 3422855203) (lf 3422855203)) (node (lf 14161633475) (lf 8191029983444245594120) (lf 14161633475) (lf 14161633475)) (node (lf 136355080077512) (lf 7305658340891777351716) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 112710479093893) (lf 1008906381418037302) (lf 112710479093893) (lf 112710479093893)) (node (lf 102816082665643) (lf 8412697187890150195264) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033081294923) (lf 1044942874816839688) (lf 50033081294923) (lf 50033081294923)) (node (lf 7986798647) (lf 7969876242132420296752) (lf 7986798647) (lf 7986798647))) (node (node (lf 29139004465171) (lf 1053962166686400523) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362477613) (lf 1103463281693196296) (lf 4362477613) (lf 4362477613)) (node (lf 14698569923) (lf 855785093665898508) (lf 14698569923) (lf 14698569923)) (lf 3178765)) (node (node (lf 2214830107) (lf 8043645201829859950636) (lf 2214830107) (lf 2214830107)) (node (lf 105015911276715) (lf 1103500667102363686) (lf 105015911276715) (lf 105015911276715)) (node (lf 17248821465) (lf 1044926383081701398) (lf 17248821465) (lf 17248821465)) (lf 3309887))) (node (node (node (lf 2483200005) (lf 10470088732) (lf 2483200005) (lf 2483200005)) (node (lf 29140078338083) (lf 136351656640566) (lf 29140078338083) (lf 29140078338083)) (node (lf 1026932878649893058) (lf 7969714090555602108424) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1071986469458493610) (lf 7969849213937586257956) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 81605370723245044590002182) (lf 105562176667712) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 8486484168583169130568) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 828743704692031500) (lf 1679437) (lf 1679437)) (node (lf 136904835801273) (lf 999906881764573252) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 819742003734659206) (lf 94568469331996) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12550856883) (lf 1103472078054785036) (lf 12550856883) (lf 12550856883)) (node (lf 136904298930377) (lf 6272613642368306118676) (lf 136904298930377) (lf 136904298930377)) (lf 3162391)) (node (node (lf 2214846491) (lf 136350985551916) (lf 2214846491) (lf 2214846491)) (node (lf 11732412989545260630046) (lf 134703329247300) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772442787) (lf 1044957169407737878) (lf 15772442787) (lf 15772442787)) (lf 3293511))) (node (node (node (lf 188423) (lf 94567060389932) (lf 188423) (lf 188423)) (node (lf 1026915284114751620) (lf 8043681238323460374586) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127007486189767) (lf 7305658325498614562824) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407411994831) (lf 909828290939273254) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1187857) (lf 13691347020) (lf 1187857) (lf 1187857)) (node (lf 792728653582860428) (lf 15033172054) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 6493947545257412608012) (lf 6375989323) (lf 6375989323)) (node (lf 16577847519) (lf 1044943977952362558) (lf 16577847519) (lf 16577847519))) (node (node (lf 14564139157) (lf 8264961085922410414108) (lf 14564139157) (lf 14564139157)) (node (lf 11437512784544503578662) (lf 1103472078725873686) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122060489244874) (lf 7969849205141493235732) (lf 122060489244874) (lf 122060489244874)) (lf 3211559)) (node (node (lf 14966579355) (lf 1026922976333217844) (lf 14966579355) (lf 14966579355)) (node (lf 1581121) (lf 1103512765085892696) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 127555698114586) (lf 1892455) (lf 1892455)) (lf 3211615)))) (node (node (node (node (lf 286739) (lf 3375473) (lf 286739) (lf 286739)) (node (lf 15100813469) (lf 15704342580) (lf 15100813469) (lf 15100813469)) (node (lf 5033730115) (lf 828743704423596040) (lf 5033730115) (lf 5033730115)) (node (lf 9076843046387410583718) (lf 891813892027105312) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1400971) (lf 125353654517812) (lf 1400971) (lf 1400971)) (node (lf 162730942447652) (lf 8265060184905422045248) (lf 162730942447652) (lf 162730942447652)) (node (lf 128106595147913) (lf 972878683709308936) (lf 128106595147913) (lf 128106595147913)) (node (lf 2023603) (lf 127555698245674) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 16643981323) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 1035947767908483158) (lf 11745452199) (lf 11745452199)) (node (lf 15101173905) (lf 8191102043237306908684) (lf 15101173905) (lf 15101173905)) (lf 3293443)) (node (node (lf 120409073885339) (lf 1008900880973856812) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526455) (lf 1103478676735262756) (lf 12953526455) (lf 12953526455)) (node (lf 15101321423) (lf 7305631311597431685142) (lf 15101321423) (lf 15101321423)) (lf 3424565))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 8043681236124437119030) (lf 11208532131) (lf 11208532131)) (node (lf 42336097181763) (lf 828747002958528520) (lf 42336097181763) (lf 42336097181763)) (node (lf 1630363545429098538) (lf 7010528450110397169700) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7526974222789667537028) (lf 1116992772206690358) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 129205167038635) (lf 112163608428616) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291233317385788735498) (lf 1044943974328483848) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130743) (lf 7453376415266868084784) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312403) (lf 1035951068658057312) (lf 10537312403) (lf 10537312403)) (node (lf 106114751783085) (lf 1103473177297993736) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232775720983) (lf 127555697999884) (lf 52232775720983) (lf 52232775720983)) (lf 3293453)) (node (node (lf 2214830101) (lf 109962706092076) (lf 2214830101) (lf 2214830101)) (node (lf 104466155454634) (lf 1103489672254357546) (lf 104466155454634) (lf 104466155454634)) (node (lf 1859683) (lf 7969786155846221561878) (lf 1859683) (lf 1859683)) (lf 3440961))) (node (node (node (lf 10000343173) (lf 981870489734168604) (lf 10000343173) (lf 10000343173)) (node (lf 6778363941) (lf 1053942375477067830) (lf 6778363941) (lf 6778363941)) (node (lf 1026932878448541828) (lf 6493992579054663139336) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906726093) (lf 1044953871812329508) (lf 15906726093) (lf 15906726093))) (node (node (lf 1433745) (lf 13422362631) (lf 1433745) (lf 1433745)) (node (lf 1351106279510458380) (lf 13690912844) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5167947789) (lf 7453151215494289850380) (lf 5167947789) (lf 5167947789)) (node (lf 9187586568371679461560) (lf 972886383511928902) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14563860629) (lf 819740897712701468) (lf 14563860629) (lf 14563860629)) (node (lf 12550824083) (lf 1103500665357533196) (lf 12550824083) (lf 12550824083)) (node (lf 136354476007624) (lf 8191093040436098662420) (lf 136354476007624) (lf 136354476007624)) (lf 3293463)) (node (node (lf 2080595991) (lf 8486484153190006341676) (lf 2080595991) (lf 2080595991)) (node (lf 12953575611) (lf 16443572408) (lf 12953575611) (lf 12953575611)) (node (lf 195719848296484) (lf 828750302701420570) (lf 195719848296484) (lf 195719848296484)) (lf 3195211))) (node (node (node (lf 1237127) (lf 1035922481355735084) (lf 1237127) (lf 1237127)) (node (lf 6912663591) (lf 8265060181606887161914) (lf 6912663591) (lf 6912663591)) (node (lf 1035941177416278150) (lf 6494019600652427411464) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040911023) (lf 1071957877524906022) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731785) (lf 1053954472319729740) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693858444) (lf 16643981398) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449862223) (lf 7453178237092054122508) (lf 7449862223) (lf 7449862223)) (node (lf 140753999085790) (lf 8781623061066245931070) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 14564139145) (lf 112160655638556) (lf 14564139145) (lf 14564139145)) (node (lf 105015777091751) (lf 1103500666028621846) (lf 105015777091751) (lf 105015777091751)) (node (lf 794715) (lf 1044942875622146068) (lf 794715) (lf 794715)) (lf 3408169)) (node (node (lf 1318945) (lf 1008911876090232884) (lf 1318945) (lf 1318945)) (node (lf 175926222913568) (lf 5682227753418909384712) (lf 175926222913568) (lf 175926222913568)) (node (lf 13208400242012121219110) (lf 6125057710773940551712) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375461)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 12953329809) (lf 1008926169741606964) (lf 12953329809) (lf 12953329809)) (node (lf 6644359235) (lf 8191020976244990836744) (lf 6644359235) (lf 6644359235)) (node (lf 128108608659657) (lf 7305793446681575456800) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 80999653353768227677749252) (lf 864791193073483830) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 32438747504683) (lf 123158187999296) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107668906181) (lf 7231979435594699227144) (lf 128107668906181) (lf 128107668906181)) (node (lf 1108019663920054450) (lf 1044953872214982698) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14161191059) (lf 119856096297046) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 8486529214475047567450) (lf 16040452263) (lf 16040452263)) (node (lf 113263389507728) (lf 7969759128750899150860) (lf 113263389507728) (lf 113263389507728)) (lf 3482023)) (node (node (lf 6862900449933387776138) (lf 100067101294636) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 136352328261814) (lf 1103500666968145956) (lf 136352328261814) (lf 136352328261814)) (node (lf 1008928926708908190) (lf 6272631657866327261206) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3408183))) (node (node (node (lf 1089541) (lf 85771235328007) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 8412634131997808754742) (lf 11476983971) (lf 11476983971)) (node (lf 11953940559313576148996) (lf 6125039683181291503624) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407546245291) (lf 7010555471708161441828) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 139275) (lf 12483387450) (lf 139275) (lf 139275)) (node (lf 129205167022243) (lf 119860189937736) (lf 129205167022243) (lf 129205167022243)) (node (lf 120410282221763) (lf 1044957168468213768) (lf 120410282221763) (lf 120410282221763)) (node (lf 2039929) (lf 7969903263730184568880) (lf 2039929) (lf 2039929))) (node (node (lf 10256632915856606773254) (lf 1035953267681312868) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 97318457409680) (lf 1103489669972656136) (lf 97318457409680) (lf 97318457409680)) (node (lf 1777753) (lf 1044942875085275148) (lf 1777753) (lf 1777753)) (lf 3244303)) (node (node (lf 86322065875085) (lf 8043699245025388494892) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 1103512761998884906) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 882806692101259286) (lf 15504023779) (lf 15504023779)) (lf 3178821))) (node (node (node (lf 11074117765) (lf 1116978478555529244) (lf 11074117765) (lf 11074117765)) (node (lf 29140078338053) (lf 8634058111277509328950) (lf 29140078338053) (lf 29140078338053)) (node (lf 47834058006599) (lf 7453223270889304653832) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906480301) (lf 7305703377987562766374) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695883) (lf 981894675969933323) (lf 1695883) (lf 1695883)) (node (lf 130304007577771) (lf 126457528238156) (lf 130304007577771) (lf 130304007577771)) (node (lf 112713566560397) (lf 8781316788803793485836) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007277) (lf 127556906319946) (lf 2007277) (lf 2007277))) (node (node (lf 12416376969) (lf 85767678754844) (lf 12416376969) (lf 12416376969)) (node (lf 169328347856916) (lf 1103472078591655956) (lf 169328347856916) (lf 169328347856916)) (node (lf 6107521051) (lf 7305658332095684329492) (lf 6107521051) (lf 6107521051)) (lf 3244315)) (node (node (lf 6375596055) (lf 8486511174787770613804) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309487) (lf 1103500669115629636) (lf 105015911309487) (lf 105015911309487)) (node (lf 130307766132901) (lf 6272631660065350516762) (lf 130307766132901) (lf 130307766132901)) (lf 3342667))) (node (node (node (lf 4899086345) (lf 102263909990452) (lf 4899086345) (lf 4899086345)) (node (lf 127005338427555) (lf 125356808634426) (lf 127005338427555) (lf 127005338427555)) (node (lf 40136939708425) (lf 828759097586614280) (lf 40136939708425) (lf 40136939708425)) (node (lf 3014704) (lf 8191237165519779430438) (lf 3014704) (lf 3014704))) (node (node (lf 10805715085) (lf 1138774) (lf 10805715085) (lf 10805715085)) (node (lf 4228259887) (lf 128657491050586) (lf 4228259887) (lf 4228259887)) (node (lf 1958095) (lf 7453205258689818394636) (lf 1958095) (lf 1958095)) (node (lf 135255903944894) (lf 8781623064364780814404) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 972878684649324680) (lf 125354795368476) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105015642841255) (lf 1103490770692259866) (lf 105015642841255) (lf 105015642841255)) (node (lf 794653) (lf 8781541973183208931348) (lf 794653) (lf 794653)) (lf 3195179)) (node (node (lf 10625612834976808796176) (lf 981894675969933364) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 141300197744801) (lf 6493884492663606050824) (lf 141300197744801) (lf 141300197744801)) (node (lf 135805726957799) (lf 828753601639006240) (lf 135805726957799) (lf 135805726957799)) (lf 3539301)))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624773776) (lf 1117018059967332404) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235326147) (lf 828744803935240200) (lf 15235326147) (lf 15235326147)) (node (lf 136355080093924) (lf 1044953871543894048) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 95118293082253) (lf 12214951990) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 136352327729216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15638012041) (lf 8191210127429340741640) (lf 15638012041) (lf 15638012041)) (node (lf 8121147495) (lf 999900284157935664) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 125351037157387) (lf 12013756563) (lf 12013756563)) (node (lf 3288719405) (lf 9150639022727563657306) (lf 3288719405) (lf 3288719405)) (node (lf 6107619411) (lf 7453277316283856453644) (lf 6107619411) (lf 6107619411)) (lf 3211529)) (node (node (lf 8043618172539877081226) (lf 8043618180232095678508) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414164371814629402) (lf 1103478676869480486) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321433) (lf 7231871356900223533078) (lf 15101321433) (lf 15101321433)) (lf 3391803))) (node (node (node (lf 4630585349) (lf 85771235524636) (lf 4630585349) (lf 4630585349)) (node (lf 15235113123) (lf 123157516910646) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311491) (lf 7010483398720960593928) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407411765419) (lf 7969786163542802956324) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 253963) (lf 1026922976333217803) (lf 253963) (lf 253963)) (node (lf 8633913990596238000266) (lf 128656283091016) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8043708269824413548682) (lf 6051198665889813790732) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 25233924184) (lf 972881985465417790) (lf 25233924184) (lf 25233924184))) (node (node (lf 84023517546408279781031942) (lf 1117018061242564708) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691421747) (lf 1103503963624030216) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769417) (lf 7231799298206673846292) (lf 66526963769417) (lf 66526963769417)) (lf 3178773)) (node (node (lf 87971467575436) (lf 123156845821996) (lf 87971467575436) (lf 87971467575436)) (node (lf 34638576148511) (lf 1103500667773452336) (lf 34638576148511) (lf 34638576148511)) (node (lf 15772475619) (lf 1044939577221431318) (lf 15772475619) (lf 15772475619)) (lf 3162439))) (node (node (node (lf 13221798021) (lf 918828887084204043) (lf 13221798021) (lf 13221798021)) (node (lf 94569074278532) (lf 105565599039546) (lf 94569074278532) (lf 94569074278532)) (node (lf 98531217821732469624815622) (lf 6494001586253917896712) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927727) (lf 8781442903887011250214) (lf 7449927727) (lf 7449927727))) (node (node (lf 1433759) (lf 1053952273028038728) (lf 1433759) (lf 1433759)) (node (lf 97318390243469) (lf 1117004865827684428) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906480269) (lf 1044917586317459468) (lf 15906480269) (lf 15906480269)) (node (lf 17249001663) (lf 127558248497246) (lf 17249001663) (lf 17249001663))) (node (node (lf 12416458901) (lf 1035913683047710748) (lf 12416458901) (lf 12416458901)) (node (lf 34638307680279) (lf 1103489670777962516) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245066955) (lf 7305703368091958116372) (lf 122610245066955) (lf 122610245066955)) (lf 3211553)) (node (node (lf 12819112095) (lf 1026920777309929524) (lf 12819112095) (lf 12819112095)) (node (lf 12819325087) (lf 134705745281094) (lf 12819325087) (lf 12819325087)) (node (lf 9003074085041039229092) (lf 828753601236353050) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3277145))) (node (node (node (lf 900799099506311300) (lf 425995) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1035923583015338118) (lf 981886979388653626) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1477229061188665352) (lf 7453277314084833198088) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 811059) (lf 8191327237512327004198) (lf 811059) (lf 811059))) (node (node (lf 1187977) (lf 15033524320) (lf 1187977) (lf 1187977)) (node (lf 7449468971) (lf 128657893703776) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 7010501415318493364236) (lf 14966972615) (lf 14966972615)) (node (lf 17249018081) (lf 1044953874362466378) (lf 17249018081) (lf 17249018081))) (node (node (lf 50031738724379) (lf 981870486714236956) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802505322663) (lf 1103478676466827296) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690034775) (lf 1044957169273520148) (lf 53332690034775) (lf 53332690034775)) (lf 3326251)) (node (node (lf 10625756967207516209168) (lf 1026932871938015284) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 141300197630113) (lf 7453115184498247565320) (lf 141300197630113) (lf 141300197630113)) (node (lf 135805324288167) (lf 1044926383752790048) (lf 135805324288167) (lf 135805324288167)) (lf 3457383))))))
set_option maxRecDepth 524288 in
private def p35752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b604580ac8167022c05945dd8d3617722f2c69b0bc9178634d85e08bc71a6c2f1407f80da01fa365c6990d951b3e34c86ce8d9b1a643664f0d811a3c320ccc08d0331065e0468196833b02340ce446d80e611b2237c07308dd3d362108f4c9e6b014479a4fb781fe3eda837c6fb0db141b618c8fcca0d7194c36c5069810a042c0d18180a0cf171401a50658f221e1e40b8786a0c7137c2d5506187fa1b643298262a0bf1c0c789500583a201a41b190049e8b16947a24ff78bb2112a238c07308e11d667fb87588f4f1fac3d347698ed220843d247d78f521f5a3a9c82f0ea5417604180ed0596010c04b505b821204da82cc2ed20af03e419c5055820a0e3c19c5053811a079c821505184a63c62827c033089d413611782648eef1ddc1514f1d811e3c72825c06d00a201fa824c4ff0c251ce62cc81fc818f1ce4063504782ae0e32822c10509e60392821c105203313d40724fbf9f7e026a3a5c30d06711d1640587448e6f019406380650e6e20843a59019026d41061f481f6a07f03ec0e1503d810e3f3a81dc3630e1940e63df871ca06f20643da87b307dd40d63aa87c0a06701c4245860108dd40c62638516a037104c80d502f820a1f0a816c4c70a3140ae3e087cf90621f3a3e1c08f060e0392261c09109851d1e063874702711cce06387330e6e20bc410871d0f8601e4002845a898b0244262502980e20c24072502781a2038c19b50258072026a811c0d1067140867df8096a03f16a428d473d8e7a031a80ec0cd01be0cda80dc62b095d40661ae827ca02f1ccc063481d90662074340501585860cca809cf9d0ead1df63f5877c8f7720843dd501184620baa3e4c7a90f913efe7df80c6a01f015c16c900d8462097a39ac735018d402e1178faea0130194074809700f2401e390872aa00b043c09b429d87360a727fac0df1fe9400e043829ca0030a3c7ffc77110551e36419878c9ffb0c8c1f74ffb82020fe47f6479f90661e7a7fcc06501de07240fb81371f3a1d827fbc80b0ef53fd606683389fe70d047ca4ff182020ce2234c07309e610642344fef8efa1fac3974fed86120ce27f5c8270f5d3fa6184827c9fcf1e443b8c8170ee11f8641987e09fcb122c28b4f8786560faa3cecf870f393f8e1c78386904f20a4413473b8e76031a7f0c38f08093f7e1a083569fbb0fac38dc71b0f393f6e10a84069fb30d041aa425581ee09523a0c74110621c7a7ebc341073e1e7441a88230d753f3627b80e49f7b03d47de4fab86823f323bbc0c71f561dda3bac82f0ee93f5611585eb04e53f4e41087689fa31d84390c8210e413f3e03380c70e8e04fa7e6c3551f020e7a7e5c8350f393f267c986ba8f1b1e341aa472990621ca27e3c8310eed3f1610a84089f87071c0d28fc1818e02647dfc733105e1c9a7dec08b009a02b27ddc737018d1f1e41087c28edb1db43f587c69f73104c29a84629f6f014479e4fb581223ece27880e49f631d1c063470d8e1a031a7cec8210e951d1e3a588210e6d1c36386873884ab022c0dc8f9c84a320bc3a3424d849a095412889909f3f031c7cf871c9f5f0c54038836f04f91d3640587588e1b1c343a681369f5b073c09b4765905e1d923aac8310ea91efe41787be9f5720c439a4fa98eba07e20cdc08d03353e9e06683328ed71d34405876a9f4b1d1c417871c9f471d7c7d0c8310e8109a604782689e9702447a547118e221db2401c833100509a618882bc84c3098400e8268833f023408c819e9f3f20bc3994f9d80aa02b240ac071062a08bc13e47178e2e20527cdc01f0066097a793c0531e4d3e6607e83368f3702340cf47198e321e6a7c0cf810f393e5e11c823b0d2d0d4e092824306a53de67bc879c9f2b0d5c7c9c8251f2320cc3c64715904e1c543d783ea9f1f0c741f54f8d8d5e1a6438083910d993e2e7a780348e371c6c3d54f8980ae098a7c3c71b0f560fb27c2c3ed06d23e0e3d58795906a1e527c0c8350f153dfe19f826f06cd207e40f86809efb1aac3784f7b80b6098a7bcc83510453dde1d883b3069a0aea3c7c8290f1d3dd60508213037d3dce11f831305753dc610880a1037d3dbe34286d89edb0c4415c4f6b861e0aea28ec433002a1edc41787048a27144c068851c9ed31be43654f67803600c42244f65846608c41da4f6387620ed4047823106220aea7b0c3cf07613cbe2108f2e9ebf024427c842109891b4637f86d09ebb033406885968f4720bc3d14f5b8dfa1b627acc07308d13d5e3e28f5590161d327a9c46b0be717cc2fe86969ea3035c06e80349e9f08cc11a86969e9b01cc27c84689e9713ec2624f498a0603927a3c1170a553d1627a8f4383c2165a7a0c6ad0d9d3cfe01881328fcb20bc3f24f3d80da127c03f4f3b8d321b4279cc6990d561b3279bc5a509ea146a79ac06d01fa01fa799c06d093201fa798c10107f20ce2797c09109f212fa2d5c5ab0db13cb62d186d89e571c0c36c4f258122106c7924f2989e601cc240841908d53c862798f209e4f01b407f849500fd3c9626884f1097d3c8e279848d08d13c86246851a9e3f1a1c36c4f1d86260af278dc23705713c6635d85cd1e2f20943f8c8330fe13c563438f138cae1b62788c117024206f2787c5090a220392786c12103313c2e35186bc9e130c9c33b4f07868a0ee41ce4f05864e0b32781c26f051d) (ReplayFast.packedGroup 6 0x1e28c9c109021e32ea3a0c7410255464626f9162a31f047c3cd474780ce1d1a8c6c05f0bb209928c5c05f0069462637d86eea30f17048c2c6b50d2d460e1798225058a0a7a8c0c0e301a209fc00e807ea2ff078c08c814688a313e42284fb183923ec409e517d83ca0eac18883e4a2f70eac7b6517985c60cee07c80b0866b0cec06783348f5f1e3c3d7517787920d1c1d751758156070a8b9c5ad0a92145a8b8d0b908111b462a586d0a2df16c42e6516d8a9616b28b5c7010db145a607d8518a2cf0e543664451884211aa223c447003e11428b2c7170ced458e07d80b0a2c3106c224515f8156063c0e0515d8fd21e028adc2af076945662dc8642a2af085420251558976159a8a9c18f0ad145462de8034a29f1a6c835514d8b7a16ec01a514b8d1a159a318c089010e18c28a4cfeb07d9451e109820501c9451619382cea2870edc1f65141855e191289fc167037944f615783aea2770d041d1513984620aea89bc089010e44c289ac827100944ce37583b0a26316cc319512f811213a43e6512d8036097a895c08b037d42b60fb90ad012d44a602c80aea24f016c13250c38206430a892c1e102064062891c0670a6a205c7ab813ea2430944393511f835a025a88ec2f707d20f0288dc69b04c944662df8642a22f0bdc1f4873b0f4e0f0288ac0ed0996011404d511381da132c0228830a22300fc23b845d221f40e403c510d9d4e3ac423d8ea49d4f11dc23c8ea6a21701340575109861a441e27b8670a20b078c08c8196a207195c27051018ac23c3287fc30b066d43f604b90ad03f13cce07e80531e6543ee0ea8363026d43e608981db0366065a851c64d214543de0cb819b0242159a87ac051094201fa879c33701c6145a878c105066d419e2e390668c0b15442cb46038c06181434b50ef8d661bba212c42508461a5a3bbc08705fa0e6c3bb50ed8b52144a875c30b21d30fc486e50e7883e1122872d0e507ff0ffc36c50e58b560ce419d80e321c702ac28c50e189ea127428d502585c6409286fc5990a3543760828338a183040486050db890a11aa86cc1a503ed435e03781e901c9435603c90d3a00e0262868c64f0c913e0e7c183eaa19f19a43774fa984a23ea2866c5b90bb9432e1868332a1930c3419b50c7820a145a862c2ff1f75430e2d2821ea1830fd419c50bf83da0f9285ec39b05fa1d4c3ba90bb001e0a8a85dc39b03a206021e6c3cd01c942e618581ed208542de0f68f48a16b103422d50b38ca20bb2858c111028d41b60f4806f20d942be0fc8099215b1ca43af50ab8026116a854c38106f21a5a853c4ff08e13d2618c8f48a14b13fc23750a38b721922850c7430e55427e20c909d89fe3d6284dc75303053efe1648fbea133174434b50978e8604aa7dcc03901d23ee284ac57503f1424e1a0839ca12303fc79e508f89e63d62846c3551f221eb41f5508b82721dac139508982723d54385508789e614521c5c0f70715421617286d8a107179c3124fab9f5604a2840c535027d41fe3e68fa8a0fb167c28d50138272404c0c1507b83da165a82dd05b07c941e609587458e8a1c2a83bc02504bd41d61cc83e4a0c71a043c5505b86321bba822c4f308e1409626f80b0a037193c36c50178bb21132804c5990a9d3fbe07d84dd01613f5e20c844c9fab1df414f4fc38ca20baa7dfc043044a3ee604b8fef053d107e20f841d0d2d3ce637c8f389ea7123c8254f3f8206145241ac6c70c490e2e28d90630a2d0e0e1c1868f07151e9639087a48e6f01c439b4833803e3cfa418c0831f7d20be3518fd6905303ac7e1482180e63d4a14ec0870539207e044901a8b0f13bc2c3481b80d63f5240bc4e71f71203604190089017072482d480780e64112400c08320491ffe02d825e80f3019403c4181810a060204dc08301350276041809c853f021c14f4183810a060a0c2c0850309117e035845e88bb01ac22e40978106025a256c0890959116e035845a88c701ac231446180d61182139c06904e504fe033813e8273019c09c413b80ce04ea09ec067027904de033813689570224255409981060262151c087054512be04484ae8543021c15047fd9052207a3fcc8290ff91e6641487988fe720a43f9478390661e0a384c8210e111f7641087dc8e8720843a147cd905e405a382c82f0e091ed641787cc8f671ed43d947938f6a1e4a3c4c7b50f111dce3da87728feb205c40347ed902e1ffa3e5c8170f951fae40b87f48d0320d434047e9906a20023f1c8350ff11ea63d487ec8f7b1ea43de47df8fd62032292c80b0a491f6640587e88f73202c3ef476390161d8a383c8310e0d1c4e41887b88d03206c340457b8fc615ea292c7d90a49005638980148e1f1c3c00a470b8e160052384c70900291c1e38380148e0b1c1400a50738736074417e83c0a0e3043c7d6c0671f5941a60e39068a06713cc8194fe980e23fa27b9c08f1ee53dae0478f6a9edb023c7b64f698d323da2368c6990da13d0634c8f409e4701cc7914f2181fe3c8279bc1031e6d12fe04884be816b022c05a40b1811602c22efc69b0bbd09f6038827c89830244260428580e20a12140c071050109fe038827e850701c414142c1811e0b0215cc08f05710aee04782ba857b023c15e4f1b811e3c6a15fc08f057d1b2634c86c888d701cc235414780de051a057c08b015d)) (q (ReplayFast.packedGroup 6 0x22a41378936a4eb21d41378890a4e31aac92786f90d92499c06d80cb00da005c01292470c360ce4132927524e249ee1438289190149e68b7927790ee0d5293ac017004a099406580db067201c4036927398d638ac1468e5aa4e301b462c828b01b6005c01290dd24d6099471f526f876e0e32935c0dd019649aa936c90504de226a935c61b0a3549a606e80cb0c32146a75cc28b21ba3ae26d8c28b1b61499e1ca9260a4cb2294137892e984f01cc037806d1966309c2988caca4c70cac4635261a49e3ce2450c92104de228264fc06f00da309c1b18c9ea4bf0a1c642525d802e0094329865704cd496e0c781bca4b3036c0658338a4af0f3c203525580e201bc1ed83470719494e14582891c69494644c826f11b9493e2a69246a49b01cc038924b8b6e183a924c017004a0992923c0dd0196146a922c07100de0f441c1511d839644727c2c1cf03a23e12921c34707614906206847508b548fe7a8846aa47b1404235523b8b7e192a91cc60123a548de33385bf0c1148d626b9233883612fa918c6b30de148be17c80ed1f7548b62b0879aa4573e5c13e52298ab60612913c1cf021e04fa912c4290d2d488e2b18f2ea4430bec139521f80ba113a90ec11d028d486e07a807ea433016c2f15217a2921afa90ac0e5228e03ec909c1bf0386044c3cd521189fa18ec21484c0a41f1fa43c5520d80de01b410d8172a41701c413f802b01c9482641287f10b95481e35886eea40b1a7c35c5045a08a128a901c5b30b9547d635983d123e9480621885caa3ff47fc3f585cd0cf219fc35d8f9306b147fe3c8882b06b247f633d86baa3f71b547ed51f783be46628f3c1bf037a01540584e2f8976138267fc5b719fd38862ef85dd00be45826f0c5b9055219126eec65d0b6a18b26ecc65701560baa6ebc43d088600d26cbcc611cc611dc7324d499ca2399c3158e6e9a8f1fcc4094d438e021b2a6a0c78f06a9344e7478d2f058e3a8267fc6170bb933c61db86f099b70244046856a985b00ac13e4b8d8936035e06b80c90a352dd61a886968d9b152c366492984361022425c92923f6212c47f8573168a23ea485c091011e428c045802d0032193c4854b558cb61bd2494c57723f6212a492c5970de9227e6a48d43034a331a0bfc395122205fc44f886492171384285844c91df0d5c475c793105a1af244fc89f111e0c743518850914f1a6c44ac6550db1223e045808f05d60b9c32a91ec90f7173443bc7eb0f21215641286ba908b0cfc1ab483f811602340e0417f872a24440bf883f1129210e045808d1c4120fe351887707fb092c1f9c33f1f920d520bfd1f723f60b0c0488019011e00ac0bf83f902d20fcc41f829b16ea3764131911b07f920fe06a802b04fa023c0468ddd1bc20a2c61643f3a3f6086c1f943fda14621540488019011e00ac1319061214615e447743f387fa0fcc1fc80d5005609f4161809101160064047825f107e21ec421839b108a428c4478b5490f715dc453484385860064015825f0116023c6cb888f0d361b64329887b012a341c66d83631a2505fe1ca891123f62e340bf884323ce24a2421c84311131a8c19288518d764594415417f8586035406491f9108a0cdc0bf48458536242a0bfccf10122023c851885102fe193c37e888882ff21140bf88ea90a315c4428892499e30244047808d0ada15ac348864b0dfa1bb42034b8d858600640158b8d1c5e2dd412f8dd8971b035416180c90116023c0468ce523f2375c16583371bc12dd6045808d05920b14673483f85860064015825f01aa09f4045808f108620fc1258dd91b2e0e6c5aaccff058e38da447c24b049e223a43dc24b10f52d16048808d0b1615aa494c08f1a8224a40d281a91a8d24a66a0808b011e330c0d18cf09113024400c808f0056023436c86870d0a479c88d856d0c922dd45a2888916aa24a25bac0190056446c047883f10aa2d56125829b17192d16045808d02fe2d145aa81ad16e92146045857110a20254192824f19f938be16191de9c4308540df4d979c5e365c1b18e209bb3022c047808d19c2375c1638dd8a3f7022c046820d037d47e600c802b04bd47de0698029028d47d637e86f28be317c434b51f381160064047802b1eb6373688d82ec9a83022c047808d19ca37340d68d40a3df03548f751f18b6617328f7c0c9067147b600c802b04c91c661b487190d7547ae35183690d7a1c6638c882ca3d33cd420451e7805200640995007807201e48038800a3cb083420251e3811602348f0c20f037d477e06a80c9066d4776187823704fd476e18491d2a3b30164058423d847a08fc34b51d78da60d3434b823f0769475604382f30e75474e117827ea3a313942098463205612ba8e7c1050a31436e20c90daa39b13a420985eb08c5472e0878746a393022427387cca38f03b40798bf0a38b03e416a80b0a38707941d58196a38304048dfc1df01c946f61fc8334a37704048dcc1e101c946de280846ea36b0c1c19b51b389e6145a8d8c231057146be0ef830b07ea0f928d6cf170d7546ae8cc80e5011a0ed28d4d1350c5d469e33a91a58e2e20aa52dc5b10b6a296a887d10f08b5468e325864f097d46862ad84aaa33f18ac256519d8e9a1cb404c4181839e043c0c0519b809204aa8ccc08f062203928cbcf5f1e5e193c3225195862a09f23a0c47b0e82) (ReplayFast.packedGroup 6 0x491c7548c83164f169c36c48c78d421af22d1c28b1b5d000e46384730b46000c942847708f22f5c2398b271d012f5e0388b271ce9231e001928508e601cc03888c71cf611ec5938e72918f168c001928508e601cc4638b272219231e145800290cf3e5435d432d9cd20a2c74e40038b46105423980dd019601cc038806f00da219c63b8c8d18c2307c64784eb0a5a11d417a81d719164a1428b84dd17f205e4263883b00c6086c4638327065a20c4001874690cf4a142d184150afa11cc06e80db019601cc037806d002e00945fd8b3d190232ac61285350a2e304436a86570c9e137c2d68c9110ce0aec5eb8c00982301b459e906e97f710542d1857d08e6037406d80cb00e601bc0368017004a145c5fd8b3918fa308c2978c110db216b432b864f09be219c64882bb17ae2ff25fdc0cb08e6037428b857d00da14b423a8b27188e31ec5fd8c118e06498a5fdc06d01b6005c01286d90b5a195c32784df10ce324415d8bfb17af41846264b2799063aa483745a388e6037406d80cb00e601b42d18bd718262c9c60a8475182243747548d619e56146a5ebc5a308e6036c5eb847708f22d7c6b5924721ba3aa47954bd781b601cc037806d1ac23cc40b945a388e60374065807300de01b42d18bd7191a323c599847519163a9c28d4bd788e60374065807300de01b428d8bd71d9e2f2423d8ea71d852f5e239806f00da11dc23c8bd71d8a3a9e75485ab02f1168e20a85a307f64962726cef108f63bea6b6c47708f23bd22d1c57d02be16b49424415a50a35b42d18e4d082a11cc23b84790df62f5c06e80db01964a7c28b44159ada168c726847908ee01c420a8e751d030a2c75344159ada168c726847900e21054740828b1d75105620a8d6d0b46393423c8071004a4a8472d9287051238fa950c4151ada168c726847900e200949509287051a38aa950c28b0b454a5e43b85ce86cb11cc1b24bd799062f5a726c5a31ada01cc94b9285082a2f6c0388e7b0df600941448e4d0ffe2254893529d89aa12fa94bc5a308f64a146b686fb08e6037406d80cb00e6145c94b8bd5253a443494fcf13066d4a76039807125370a2c7395297819611cc06e8517250a1bec64184db0db1497619388c2a4ab008c00b813299470c741458e2698bb0a2471d45a388e6037406585a30a2d309e6578475194d168e94284151ada309c92a85a3188f01cc0368b3d167211d459b45a3a4ba131c2d285a308e6036c065807300de01b40318025252e32ac6128c4718b2328c0e4804b0db23b4432b864f09be32c419b82bb180213946408c5d01d631344185297a4ba168c94b8f2d00da01cc62a807118ce036c0658657066e4a661438c7ca52f036c065807100da11d46328c530db2195c19b828718f5497600b802524ba446c7965255a50a10546b68c2708e6136c6418f2c9f931aac3644c5d80e201b417a82f318b932de7e48844989b0b1c1658c4c9923231c19388669907009c00b869b0899309e23980dd01b6032c039806d004a32cc6488cad184e11d465b8ca5250e495436a870321ba231c28b8c8309ba0c9c1778866a4ab057c2d64d6da50a10540368d6d0b3e059c648524381b6032c19b4ee5831e490a471c8e3086224026bfc6b324a935b694284151afe35b2768c0dd0196134c28b4d7f88ee01cc2cf8d7e9adb4a1420a859f1ad923ae4758fde9d53009c00b844d0ca611226bfc1671da135b623985a71ad935ee77290eb1d5135b66b681671d8d35ce28b86530c4d35b60138017089a453c2244d5984a6222a6a7c825181f3e444224417804e005c224441580da01cc20a8d7300de105c942441588e603740658c0f08f210546bd907d1afd1056239924708e6303c23b841500de01b420bc59f0b4a05ca20ac0711ab235b480b82891a9d0d9606e80cb0a2d0d862f583031f761f1c2318011082e10547e7836506c24a4635c8c178d02208a607c06d182e01bc6028c0f25224a5c603816d182a14c42d28918a52f01b460b806f03de49fe0b9859f24fd4a563588612a1bf037406590dea5271f143e38f551f76002409c52918b324a12947c5b70bbd497e92f8c6ca51b189c31285b70bc54a2e06d80cb0c4e195419b4829810a20a2944c7cf0ecd172e2d885caa50f176489346119f220d6a306c6110d1618325afc027002e1a6c2268b5e9b9707246e5528588e6491a80bc027002e405a850c5d92491374e0d690a099db33b46e981a919e933b60d681a319d94a0e25d8642a5030d8c1808fb0a4ff11cc93ec8970a9d49d620984aaa397073c8e552718f1a20927f9c2531fb130ae7f986be97df2fbc5f881a918552fbe0d681a317dd428604c90a102553da63558f68a4d700fc03c84350e261c7a934c6551eb5350e35783911a85498644a8264a4a30e5479c508d867e4232927c32b07dd36562988d94a22310348884e2780e601c40368c67126f389c1468e56912f493c93086ab24ce1be4364839324e2225c35586f90d9249ac00b802504ca036c06580710672230c43e89010656232e1298e229143418c1aa48979196228430a88969143499429c88a09197232c44bc017004a099406d80cb00e601bc19c889705120a2c71d8d990a6249a445048cb8c2a186c92848978196036c19c806d002e00941328937189e49a444b826f0656232a44bc32b112d24de934927504a6))) (q (q (ReplayFast.packedGroup 6 0x421471c4229878243ec6bd4227839203bc1b08477000600ec3d4810908e601c4923859f0b4e152c113822907822fe473b42298b3203bc0658071002e3e743b081f9034202bc05684df09ba39e45d290852519089e3d4859f0b320724001810906c201c41138d0b1cee06b47d483c0844f1ea42cf8599039214dc001810906c211cc0388063004e005c22484c709a230046179017082a34346878cf909ca104c29a83c112461d243a886bf0f9e1c1c3e48825095608a411388170ab21a7c40e4c2f821234447418bfd22420f02600c08301123432426c52b0d2d1ea6001812500de01b40b98003024a4a1490685a50b320d843d48109109a0d8423c80db00e23ae473f484d83ae13ac29a83c1189a1d423d4c7a906c214c447947a980060494037806d02e60d84001847301ba032c28d810901b2032c0368023002e16642d28cb303ae13ac29a83c10ea2083c3d4884d0b0215440cc8c330352156c6008cb1183f135405742718082020c08481c917fa03ac39587271f3a1c243e68271026d304e2d48176980f3aa464180dd01b6032c6b090dc969b134428b472f980e11cc06e80cb203e01b40018125085f01bc0bb43c183ae14d409c436186c20f042398d5c86c3000c037836100da04940bb436187820d84039842f0e5e2d34759807300e2395c14490a11c752d3639783c106c201cc0388b4d051639f25c2c027002e2dde2688448969b10bc8508b7690030b2c04b472f86c20f04217807300e205b4886872f051639ea397c07300e211ec94d442f87f249621e0c361000601cc5a68e0f183e38241e0924305c601cc5c28d6a878301cc0388dfb007633d407483c1085e1cac04b82c318260a246f9442f80e601bc6c7810900e237ec7ce90fb21d6384a1e0c07319ea01bc6c7810900e237ec01d80db01b2032c01181a119da065c1cc872f1c260754180836321f61d3c14487a71be60f041f3833305860b4c2178e008e5f008c06c81970732036c065807307e2470c7009015085f01c40398dfb04560bec074808308e6018c013801720061de43be87090e5e0a244008df3098e10bc70e8ff71c2d307e1b08b4d183d308e37c86d8983f01cc038828b1bf5301e001812517ab01bc0368170969b2d340e4806f00e607346e2800300da049493f4b4d88e603740658b4d0a352dde6518073183d2d361b0800317aa1d845a68b77007601cc038806f180e36840849096980f01b4092847300de0a246038073002e009488d8b94969b000c09281c3169a211a60fcc5d1c4d304e00b907697ab16641b080ef03f22d36039800306c22ddc0d68d2b024a11cc5a68ea91a6a11ec69c8d731a752d360378073169a01b436c85a702e52dde0d181a100e601b4092847301b2032c0378023002e02bc26e8b770332304c5ea8c069827032c00b80af09aa01cc23d8c130d0e2f6c2cf856698270494239806f00da301e623817296ef01cc2398b771bd6311c23d8dec86c30d844794bfd835a2ff2602c08704561c1a5fec0eb01312fe6013801709ba11225ebc7430ead10560d690ae86c30d84039806d195d0d86001806d00e601bc94283611886049420a8172919b010423fc0eb1ba51056001806d00e6323423980db0a6e1b1c23f87cb10561afc20a838f21ba23341958c7c882b01b4039859f195a1b1c2d3806f184607240388c67167222bc1b18c9921d631f40798c470db22ff40208c7286c301b4039806f184616942d48cad0a5e32aa001c47301ba032c28d8361000610545eb806d0b52059c6034bd7882a0d84001806d0b5230f220acd570b320d845eb8003082a11cc039806d039a30145998c8d191613ac6098c1f188e2fe260fc73101ba032c03680630046020c07580450e7a0c0417d8517191231c42638099034206948e18c2e982701b40398c8d00de307c29a84eb189930161b0800300e601b460281671825311e2d38c470db131ce06e80db019601cc0368063004a145c26386570c9e134c15d8ca918e6139c17d8831058e0cdc63e4c4781ba032c26f8516980b10541b0806f00da311c602853511e535d60f7806d00c635d439e91c701d62fda6bac2f51ae936e627581cd0b3231326d7c6bf234a19ca6bac2fb18dd34fe239806f00da2ca461485a70d8e34fa6abc361000601c40368c6102ce302a5b0c06d00e22cbc69f4361800601cc038836116c239940b38d569a7f35bc36c4b6186c2000c0398d3f250a169c5b08bc90db12d8606d807302ce36bc5b08c911ae936be86e8d758516357a69fc361000611cc69f8c4700e635d46b9c6c71add34fe69f803f06c2000c20a847301ba036c065807300de018c0128db91da235740eb85171d9a383c26386570c9e137c27380ef057634ac74682fb10620b1c19b8e9a9adf03740658d729ad30b2c04d4d5d8b52491a69fc07317ae0d84761800302ce35a25afc5b70bb920ee41586be86c311dc20a8bd7000611cc06e80cb1a7e2d7c28d80711cc614d40eb84eb0a6e018c2d48e0d0a9603bc41d828b12460d846aad1a70d7d2d7e239800317ae11dc038816716be35546b786c71b5e0a2c6ae4d3f80de36dc0b38d3e8b0b1f143ec85849d8b3304753c28b1989352e145828d1a953a061448d4c9b5f4a2c6b5d25919230fec36c4c4d8f521612623c1670005305614d8f0698232c9c28d4bfb964e491a5ebc4730006) (ReplayFast.packedGroup 6 0x8e462e4d2383ce20e25fec04117f934761868f309a2319446f04d0f83c2430a685c0fb2049202e033880a99071bf46414cfd8c9a45625fcc1e717f133e637c8fc899eb013490d4ced83ce440266fc63d1ee5337637c8f7c99b30c3c78d4cb39eca3e22658c4c3098200cc2139153057d32be36a86ef0dea1a341d58568995b063c2b54cab831e32a62b486950769329604280872275328e281831301c9315e6518c57051638f2651c287051231fa650c3b723f5327e34783ae90db327c436864d10e1327e32a86511275326e117827c99330d1c1c24c9784a61732645c3cf0de1320e1e8923098e70edc9184c71849e45ba637c3090505318e017801b04c91cce3998001001a443a62ec36d050131361178280989712fc8514c498b7219342ef40c5818a1182623d1a30c89311633b91a50d7d310634a8388987f3e9403c4c3d881a117a61cd0b102f530ce07d80b2986313f4189863f0ce130a61159220984b1bec3794c2180b604ca60bced71dc218ac7474c078d6a16dc3044c0381fa0ce25fdcd470ce92fe6090922c97e701b407a8f4897e3013424f921a97df03d48854b858462098a4aec697083e252e2e18034926f17e491e4923846e3daa471c5d900be098c31382db0d861b62400c937051631723d4d0ef07c91cbe32785c50972190a2d1c5a31286094c4a545a38496093c4ae4559952e14ec54f447f855e0ba222bc20d0dfa101222ac30904fd105634f85b124121aea1b0c8fd0a7623ca031cc170d75000e001806306c201bc038841508f2368c23b8dc108e6301c2d1441580de01b42398071184a306c23a8c211852301c60e90a1050e3062001c00325090d960d688008007018c3978361000611542cf85a908e601c40378365082a07346e38da50ab236c220ac06f00e210521b2c5a900de11cc0388365082b36246c885590516362a1b2c47708e601c40378365082a367c6e18559051636aa20ac06f00e22fe466f8cd90ab20a2c66e436581de00ec2cc8415098e0d9222ac0631a7e1cba113c1b5015d0606020841480c7000c1b087a90e5e089c47180630301105e38a86be84e31b1c2a7406388aa11cc641816d082e131c4918041021201c4036806308fe30da031c09308e601b40318271187631148e382f509ca104c22b81d71892167c93e445780c609c402080930106042403680230e1a115c1b18729180a30fc04c8c390342470c5f742718082020c08481c901d609c45fe445582da042423980dd01b201c4036806317f2105c5ff8bf117e6131c04484e50826072422a8bf701e60bd462184570a6a1f3c60184ab1707167c302445588e6320c49142718e561ca47ce84570272031422a827091c706042398b849073158c0cc4181844e1ea4397800306c22e0c0c0928502da20e447181090b32167c5fd840d00920d940e4806d098e135461880bd09d610546014c3180e201b40318c3118be09c45fb4c3183920424038806d01e610545f98c3d18052fee0e4807100da319463d8ca505ea03cc29a84eb0e8d238e239806d16563b445fd418186c21ea4113883917061cbc0b68003021201c403680630302238c2728413186231946208c7b192e0bd40e480f3207530c6084807100da018c0248c31186e30ec61f82f503aa43ec1b1870d0e92471c3838c05044630e48078c3498630124084807100da018c0e48c3118f2317c87d836306021d243868707180a03ac1118c6f17ee403c6274c3183920424239807100da018c0798c3118da318c36383e905ee30cc80481fc986303cc0e4810901ba032c03182f50e1a310c29a907d193d238e239807100da018c6228c6918fe326c0e480f305ea0fa461990df03f906061b087a9044e20e45c1872f02da000c08480db00e201b4031802511c631146348ca118fe0724206804901e60bd422b87550e521c1c602822318ea315c623917b057230c41cc81a30301311e16182d9223e2ffa621c1c901e61d1a5b0c25f0bc5238e1b0872f0f52089c41c8b8302da000c2398c43248e20e40b6806d0b3e169c2a588e30392075c62448e391c61b6423980db00da00941b284c72206193c15d8b611ade312a5b0c07100da311c5b08c6c988f104c272806d00c609c46ba8c030a6a36e2471c06d0dae1a6c59b84e111c5310e272810908e601c403692850b3e311c59f8b2b165e2cc461ec1d70a6a03cc17a874688af1d2422b873498671d843ae8f9d0f9a115e22b81389707089c3d48b830e5d30be07590ac98033d5c2314b8388e601b42ac8b41124711cc06e80cb0a2e146c92185a71e25156606e80db01961b1c86e928b0a36189c114c69b1e55089e113836108ee1ea4397816d08e601c41148dff1bf242846f78c07051a37d2114c22706c211dc3d4872f02da11cc06d82290ab22e0c70c86c721ba4a2c648455988e6320c7548d6a8453089c3d4872f045205b41458e0b051242846f84229844e0d8423b87a90e5e05b41458e06844f0d8423b80030f521cbc23980dd0196089c145851b039203bc01d810901b6009c00b85990b3e169c2ac82290892131c20a8923078243ec69990eb1a45248e07780db01963e743b081fd05120f9c19c8d25202e33f2114c1c9021208a47ce876103f207f40d683e721ba34722acc599039203bc06d80cb002e2fe41148f9d0ec207e40fe828903420f9c05683391776)) (q (ReplayFast.packedGroup 6 0xe5a217d2ef25e60ebc36f92da85630954220854f056201b421742b1887e111441f922f229e110471e854f25de4bcc01792db0d621b7436f86db08da4c2c97c83af2606061c15884dd0386082c07284f11ac636ec76a8ebf1db23b3c76e8e6902124bd42f58d60a45f0f6c359930b19310086046802125f138f69178e3d26094b6e017852b25b54c2e038892326134bbc1d753078ade2be297dd2fb25e548be5738b010a7a2ae26f5c08d00562a3a12ad14f0ca61bf49848b611bd635fc329806f00da00945b0903b072e4c1c12a81b502ee2a3c24d922ea613194c9238b611bd54c0e8bf814701be3dda6f5d14f0ca640ec981808b014e1a3c36f8deb075d4c1e0bc8171093606dc2ee8693151d4c0e329903b2606022c05392db25e54c165778539158137ae6f580db05624bca981c6910d2a14ac2f1818b1ec52d86019801f0b762d82972c6ab079e4b7c66e85030b2e034c972530189864bfe27d84fd24414bf62da865d0c5d4bee06d82ba93f715d42b789faa5f30ec41d9808f25dd4bde046808f07654bd61db8363075e248c73452f3a5de00d4978c18b151d4bbe1a6834f00694bb62de8240a5c30ecc1d8808f0d1e4b82877d0ef25bd4bae1e78404a5d315d42b78a32a07740ec27052e7860e0aea972c1e725a54b8e34791d6a5c31bf41e78f770766475e18986f094971a843518a4a9bc3063c8a784b70dba1b948eb8de11eed337e1d78cdf0d2d3e8e0958fa303f14b7e37e83cf0de54b7620d84c0a5b71a6c1a685bd0d2d4b661088406a5570f2495552d784960d5296ac60f0c1614047ac52d381be07b47bb4ea98ca63aa2968caf10ae22b4a51aca530ae228d258ac6af068e2c5278dcf1b01c94b3e1a383db07614b3614a92cb868e0f6c1d74a57a41e295a964c24b241d4b1e1938c44a5874b0c57f52c58cb619d2961c57712f52c561d7892316294b0657f928b8ade2bda4aec6b112b9488637c92209b4b369437e928aa57f096484651ff824a47fa3c6cf19104a19fc3c652bd8cf649da95dc0550159383e1db8714964721dc8b74b1587263262552c5b51645285e50b85710ade2b8a50bcb150aea2b824fec9fd0ae2285a547c3b507620c4415d495b951e256c2b98a16951f15bc2bb8958951b2a34547857115492a362b78575151907ce0f98e0ea5731a4c1d752b79e2e1ae295ac12510894ace1a383d7075d4ac657a857115ad4abe34c83470d5e1a5a6f5cdeb05754ab651e856f147d4aae1c78c98a55326f42b789bea54f092c16652a58a3e26ea951d2a30ade15cc4ba52a395e215dc4b947158e2a1aea8d6d1ad24054a8618e9224a53f147c5774deb8b7a37aa94dc05f08994a4619f929099631a0c3428608995f333429a8cd2995732ac65884fd195d4a2e1e78c9ea50f00747f4419383260f7c2b4868d0de54a163f18822a28707bc8a1527f8b621a7c78c527d867e1a9c340527184de116472b51518bca177c22291509f1f0edc7c75263a41e29127b5cf6b15f54966259818f195615a434886951ec60ec42f1831109ae0aec0df8f1b004a47da917c6930bb948b62b28696a453096483bd0771e15471e0c791c69e37028478d522583de0fba910c6ab0ddd486e12c920f867e0d52904c4272449471e78f8568a38313f407251a3868e0f241d8516d8d1a15a28b5d16b12de15d44ba516b8aee15e4569515980ae02ba891ca8b0af225aa890c53b12e1447e29d8acea21f03ec057510ba41e18ca880c3b707d543f61218354a1f714a40ca8568a1df1a3c7b050df89e21302861c3db0d661bca856c347230d428621084f90981327e64f86f2a12f0e5c0b85077867e49c2830c4f10a3528967ef8357067e289281dc4f10989409640287f32405405e37c8d9ea02b000c47048df8006237a804d28d0bc93fde18382c09fd700bc01882c101c6131275cc0df01c23ae27e4c0ff00fd3ec63cf8fa982fa44ea7d2c56f152d3e560e08f89824a0d5a7c0c50d01c93df634c86ff0db13dce18e83ee9ed714ec5744f658fd2203a7a4c20101c93bc61ed8ef09e37040c0df4efb8df6481a77ac6fd0ddd018e2da869f00c53bc635986f69da31ac42db86129d9b08fc11885de98e7196c6394eb9858200cc2624ea9888233fa746c1e302320662741c1030a3539fe93886be9b4b0f3c6d24b5f8c2a2d7a73ec803102219ca73cc5b3192d39de3c583549c9b081c1ca84049c7b14ec29f8ab49c2f1ebc1f74e138b664142707c3ef1fd61aea706c01f04c9382e34186d89c0f094c8ff4e01987205e26ffc02501b60b026fdc33105dd369637e8da49bf31a648b54df3a2763e047ec4ded88b217b26f5c2310bc5378606d80349ba711042f14d4f9a9e3c2a6e6d1491e15371e222825d0bc537160ed80e49b87019c7d84879800621e26e0c307067136e600188d09b6308dc18782c09b4b1bd437986b11861368624586130c3d367e35586f29b1f044c0994d8b83b6087a6bdc397179535d607590fc9ae707ac0a3477783a21dda1b2c0f306c9060607581809adf1b5c6e64d6d810648ba6b4c0ef03f135860eb912297e7022c5f9447f8ca211fa6aec0431ad130160348c049aaf35b47264d3f83a648a269dc20f22d934e608291b29a6b0c2c8e04d338082447a14ec2fd0539207e272881e8b0f07642c3481b85fe206a40bc06b102d203601c880c98bb) (q (ReplayFast.packedGroup 6 0x28144f489dd064e147c35486810f56203c9a650638b662ad48318a2ca3c316cc9968a0689b300847be8695031e15b426c91e0885f061c21752fb8d5a4bea547c3d707b22a3a97dc6ff0a8e459e30c86c89eeb1bfc2a59166951f37ac010818f151e3dd401280e509661624656528b99564a2c99392bd95f215c456d528ba5164af296cc2bb004a471a95ed2d9253e4afc95e8a10a5b332ac57c528b995600849788deb0d321aac9919219244a142c6dc522580421bec34c86ab244a0f7494548ef8b6623ba95fc3df030e0ec295ecaef138e243458592910b6623bc523529180421bec6f592cb07b648c418991c6a517061c6f591c7004149761e783af0df6101c183904325bd489666f86f0a433061c37d868d0a56009c8e391d787ba475c1d751c78a1e141c0724cab80421bec6f5818f0b160ec45478193195a471c1ee802519563dd499980e4962b4af42e6494b8b82252a41dc83b0b992bc629d89ba91df096419f8b14869b1a843518a4884ab1e0c3d6402184aa008457d825500420d347bb818f26750d361a6802104aa2a644e0933b031e4b3c5748a410d4214ec505833f064e23ba1a6c021069a09545834a4b8f123c12450c7b50e4d20ee3f5883a8ab34b6435f402180423ddc0c7855924320d3457f8b01137e2b9c5788a3f0b66292c28f88a114113c6e35192909e330a5432d862e96c313a4255455980423ddc0c7855925f63c645b0928a9e3315bc5724b618d4214ec9aa93468ab33ddc1a6935a804300841a68aff160226fc5048b6115cd00861a6855926ba00842b792fb25164aa45728b6184b216cc3508f1880430d342ac935d031e4b3c5b08f1b0d2a15b404884b7244a4d2c010887d11360edc430925d257d2d865b092e09e37063c78d535d938e284412c935b064e4d629adc18f260d4d669678a47211a483c1db879107661e1c9abc2950599156654f8a9313d2268c54e85590d424d5612c93538d724b6678b91f094af4b64072434d869a295c12a8afaa64f1a64993434d94ae0d3457f53278df24c9a9a8c0c70fb216025fdc32b17f647c29a7c7f70fe21ecc408934d87d64c4c33a48a184b20cfc45052f1805e4bc2831c259067e147c58ac6a920c6483a1a6ca570b660d3458a8af114122b9c51f934d0a3e1aa419f9062814f029c0e1534d937e486c51f534b831e12dc91292ee869b1a6412a86f90db20d3432c47fd867e1aa43fe53498b6220729a3c56f13794d162d9862e8f1347c43c487f6a44b04c405381c094af489452b532f8ade2ada52bc255162a4cbc1a692fb14ae4cee2b78af294af4cec52b856f133227449a1c25310ed295e12c83270ade295c33b434d8df21a6436c818f26663c6c34a834d0ada454c1d9809109b216541ee81bf112e082c072531ba63619da43bd20f10ee47c252bc8110fe23e448f88a56a6830cfc99fc25924ef49dc8f85037a06e19da99ec3271e124c6c1f553219a8e19da962d2c519b90d361a683a726414cee2b78a94a67316d4353865d266f09bc2f753358df233742818d9e9e374ccc6f58a8f076a0ec4012831107be3c6a999c593096615aa7c0c4fb0b2d14162828f80a65f4cbc12a93318aea2b52997c57515b215d42d992e1162a28c44da833f265b096443dc87b06a9498e12c9262a657486c4da532984a60cfc93c53278cb21b62991ca8f076a00bc9915325884a11c2991c0330a5608f2990ccdd06260aea98fc54d263b186c67c531b8e2e1ec298cc0e30626249298bc32b1889249637e8924a62b1ac437853138cb60edc66e531189f6130a987c3250ce94c3627884c2a6170c9462253059f421f02981ca0925f715bc50352f580b20702979cdd70bb94b961958674a5c70c9c33a52db805e00cc29552259eee063c972513f8886178212ac255244a33e47b486f9229e46a40c7816d227d489637c861b24492c561ed8b14a44b453c28947e38fc6203a47ec03325b50956912825511fa4b862ba89f8a44b23f45044f899f122c0247ed2f3031e23f47bbc3cf25c123f647e8f7704aa3e262ba8ada9eef23f45804d6389f6130247ed2f3031e095496788fd16c32d8429d8575159d2d860c78575136a2a2c5188327067e1a8c47748fda5e6063c9678a4b04aa4bd46b188fd11fe26fc54b8a3f064e0cfc912842f0b262d8436a8f8907660ec49718f769f13063c1db83dd07d603943d6820b1f223e240de4b618d361b6497d86e502624be421e8b60a44b063c2b486951c1e0ec2477c6bd11de20b409287b3244a06f297ace3d25ea292c35e882b0e2e26fc7848a96a5f749640e0805700b2178a97acedd0aea14fc4da92c715154bce12a91a8a5a7196c37752d184624b9a953c5b70bc149660de81c101ee02c2917c01d0066112290cd17712461acc95551a9a5a215d42b78ad0a30b1a6c2db91849dbb2abc2ba8ab89db30c9c38a4ed5a3521aea767c653003e029c222903a9d7f0c949534de1864a0b326ddc33f0d460d9a6b1c6930b7a2a3a010c3b1076600841a692fa92bb0c8c1f542b199ea05c212ad14f0ca609540c782b10dca0ec41d986950d260d3c047856d1bc2029c2229219038110be06992d28563194c92c8cac84ab453c329869b04aa10fc220844505623d1c06b924725de4bcc217802f1d9a257431242b184aa110492382b1107e453c37e8255088a10fc97992db0d66) (ReplayFast.packedGroup 6 0x4f4e464832b0196036c19c85c90d6e01c41ae93d312624f54932861f1cb94f5603980710b7e4a529e9c6a30b664f46828888a9ab301cc038806f0d6a35643098693071a0edc35f882d19061ecc7c388c89ab3199449885b31ab220ea726c7011c990d960208364a5d71bf497553cf8156440a6e3c6571b8d2fce0f68bf29abb03b46ae4e2f8c9e38ba69dc6ff1a7534e62458d389a6703ac6994d9f8df2367a9cac65527291b3635786ff07261b32471c49311c54a0603492808e1b019c3864f85838e3e1288bc1cb222d439607d90e4a527019c94953cd83924df270bce171fbd4f2e198832f01c94f2602e90e69b3f1aac37783191b3d4f1e358866f0de14f161958850a7871bec2d6531b86564c6c1f553c1a2121bd2527c58f0b5928ae5158813104e1aec3508a4e945728ac1958676a77f196c33953bd80ba11229ddc1df06324ee60818fcca76f1bc418991d70766047c0cc53b5843a4eba8a4d1490d754ece2598566a763100c8ddc30d23754ebe1ea83d301c947ee37d83d30de20c348fd53ad85de0bb419782c09bf7027c6fd53ab8c8a336430953a9a70a0cda9d3c08b012213829d2c08d012215b29d1cd5719690e260a08388a7431a34347812293fb03d405849fb93f627f2718ce3115294e7e2f285df0b7611229cec6930d160e1a9cdc7550e3d4e6610a81c2a72f1ad43075375a6ea291a9cac5bd04b6177a766cecd05814e4e0c6812f03814e461a5879aa71f00d40c592f8a71b49bc38a538b85360b329bfce451a5e0b24747536f940e15c44fc4e318ae22a2a540c24b26dd29be16283ea94db29b4540857114dd29b62b7857514d93486046808f0769345e048937e9a07340c7448d21059238fa681cd03058a0b2c68b4d039a060b1c71853898aea2a2a199c0cb01b60cca952c18d25494e1e18382bca70b0c1c1868644a6cb16e42ef93652707017c2ee4fa781be3e9a9c0c1e50f3544b6017912ca6ff106c01a537d821204e29bdc31105814de6315829ea6ef109c25f5375947e14fc5164d558d2a1a4c6aa432d865a323a9b9c38502b60e329b8c31504fd472e29a91caa6df25743d78fd89ea314a40c68f511ac615b27a8c5670ad213040c68f50a53f4a7c57c536d831215a29b5c68d25a9494e35a93630d2d31de01d80788fd31fa43174c5198ee31449298e24a6d3092c147536784963f629b2c5b90c9240342ef536386924d8a7f7c0591fdd4d6e0f5817898ef4d6c63b5363869600d29b0c4f50a294d7e18b827ea6bb39a47218289191d4d6e146828718c14d661cb8edaa6ab324c750934b851639b29a3c1c3038208043cd53338d2a0e1263bce5324a631da996c351083d1cce0358732a64f06242b64115822a045c34b53238a9a1b22978c6150d5a183a7a4c20b1e914b660df816103814b1e1c983848eef08ac3bb52c5813e06fa952c5290ad1498e09781bca4bb0ee48464ca98b721944157864524ba063c65486ed0765497692e92630b7219441578649012219140558dc71bb212e4176830d04b60ce40658101006a062c0df525d8ca21a6c837925ca5231dd43ae525d8ca216e415786490c8a13f425f802724ba027c8e782eaa5171ba434b525d8b72194415786450c9213f4048866b01ca0f7c92e52638d360f363288f5a87970f2c1e6525d830e0eca914d153195a418e29384c0885f10bc010850f00421c0c10a83cf2452101c34790c90de137ae18686f0885f10bc1a38deb00421bec96583db24624afc18992d8885f10bc26c80210df614dc107850b0b5a32ac90c858b101e418c29e8a05268228ea831d06313e9489635088d4a43326ec29e89ae99572afc29e8aec91bf2a1c29e8a92901f2b9429e8ab68f57134c36c442f8f56271c3d5802109b214dc285925d00421bec2178cf88f571eac5088a9f04b20c9c9ac818f101d1eae01086fb09b214dc67c850b0f56237c217cd3b23c610bc8e3862107ba19bc66e47ab8b6600842858db919561a5419e87ef0f5532ae3558699195648649129322a43332ac9788deb00421a3490c9322a40316cc900525d800621727f0c2951fc144060c7856c9fc312943194d5588564bba430c5b30c5913664308fe11aaa440426c522980421c0c10a83cf080e3ddc0c38843075e0c1c15d80252452196436c868324b948a642191c69aab008443092290d1e085426c8703079e101c378831d0cb635527f0c0210e0608541e48fe0a453008443088430e06085426c92bf079e0ebc2038295060e0aec35f8025104a200c9a2865b20861bd2430c4d910c20d1c88084d910c21a541a392290b6600843f792c7137a26244cb92a51e3548a64f489a32452289a880ca0f138a48a45224861995613649318861141e271412c8e7f0cfe20ea430c5b3220226f44c48571136a218495f92a51e364a444cb51018b660c9c88082591075440601086fb140a1a8435c882b105a1c5c3d986750cb6197450686b122021bc2931c4d913d22a744d182590ab14786350871491df1ad430544d9a51613641a3869500421fbc508880f95de271c5858a4715f2147c47744d9a64e136401083470d1e3dd454e89c5141e2914193825924c642343c883b70e2e4b1226cc0210d1e3dd426c47ef8b16454a26cc347067a13642d9880f137a4a944dd8989132e1aa434087ef192d37b632e8dec901f16cc3d5d1e1265a))))) (q (q (q (ReplayFast.packedGroup 6 0xd5250dc253160d0fce35183f2931f286c127898e93ab094c12589d4a96319fc1aa54aba956281434d8ae90d321e3457754af880e0e5aa56c69b0d32189a2d1c1ad0b4552ae34d8ae904a62812a54c69b00a2099411882610dae33d479a82eaa94f1efc3ed54a58d362bec1298a08a947063c8d14a57a796295a81cd03927b950b626a80fb2859528610a85aca93f1ca45fe549d839a0602a4dc5990a31526607d84dd2251525e240848b17b152563948098a92707549be51498d464522a48c69912214bc602492f0a91f1d3c1b187a707892f76298852f17b9523635a838ca9170d0414d83a2a91319442df8644a66f1a9c99b54879cda36f41b18ec09dab16d432e8ed4a7633f9c9b450ef83c2076c8775335879e4cd480b8cdd0dfa4ec497554858b7e520e33286449a47044c69147898f124e2a445c31d11155206193934e94970a6c525547fa81e184aa3ec4270abe1312a3dc3eb19e3196c678547984b21e32a3bc2ab076951d63328608a8e70c541b7922aa8e3094c3c6546f8cca320aa36c6550bbd46ee28191baa8d74c842e75469897632b292fc50309f64462716c6b10cca182a62dce2d24be316a716ce2d05160a247204e2d9c5a0a3472e4c6d850e31b2a33c06501e20bcc0635465806600ac012801d2611518e1179126a8c3488485c8cdc9f4704240e48fa293fb01344fe545f80ae458a4c2c9a104a62612916d22d0769515e35186ba9b9f194415783b3075e1a4c08f8d230c9133a6a2b8dcf19d1517632985e4a8b7044c08b8568a8b3023c18993b8a8af06b46745455835a068c67153338d1a4ccaa29c6710a061bcaa28c3130581513e353826f06cd5136279846ea8973c1c1dc8fdca893391475082871cd9511e37e93af0de5511608185aca887423ca20c01f00fd33a667981a319d1373e0d48dce943f092c1278a1e985b30b40724f97807a01e21bac28304fe0dd47cb543f8072025aa1ec0cf0a2d50ee0878138a8733d3c8935437821e060aa1ac23d057150ce0f283ab21ed24be0e4892ea86308dc2fd827e84cf1764133542f847a3db2a16c4f10a2d50ae2fa86969b0b072c6c2542986c604f2a13c48108d1509620984e508b9508e01c8078a84303340708516a83f13c496e541d868a0e7aa0dc1e7032d3396043808519c9174e2e98266a65b00cc018932ca8330144132825f282f19542ee54158ca23df2a09c0ff093e146c67a851309e21382a08c5b70c2a177aa07c237061e09f2a06c0fd1fd9502e27c842108e120d624b8834a813106c6b151418c9a4502a03c4ef0cc50dae033806906d5501625d856ca807162c2b45401862e0a0a2c4c589162b13c42b3478d8f1a19e458a478d8f1a1aea133c05f04cd4ffe27d84bea7fb16040c187550fcd4fee3278df8a7f312f42b3488b8b661fac3fa888b0b994fde73e862ca2d313548b453f58ab6377a9f9c5eb1da54fc615a82a700413ece0ed808d02063eca9f7c1db032d4fb632b8334a7d7103c025870aa7d306dc0cc53e79f2e0a0286dc60121b54e6e01d810b034603bc0c1939b00f14f9662e8471264a00cc1ba8280a7c7075c297937ca48313ac92053e181fe01b40f69018a7bf023c18780e4a7bb1394209845aa7b7120484f53d98216071c0c150d588f6132c86a53d7857a0ae411f8642a7ab166c0e68d68a7a70464691474180761d029e8c3f70db142060eb9080a5e3103423a8432a4cb127407f859f26c1469607d84f109aa02bc00f84bea28316e43224c8d991a1eb2899c25324f130fe077880b007630fa759c5bf1d793a16347868d031e44cc8a94e718d7a20b43d9924e9ab318fc2604c8d8f3e24c2423c577108d2eae9218406926b1a346d2856692630d041cf492f81de07dc7e88078925b469435d48d99cca232629a8e6a917b0d0434048a598c217ac6464367868a0ee41b3488ba68a090c14a82e8907701cc038806f0d6a4e5c349838c86bf2324445800311b2225c49a892f1076185c496825306be24c42d991f120a21fdc3518793114a3f646bf88bc86bf2324332835e925f1ac4464483b912e24d444588c900e601c4307924d0b5e24b41298361107524662db807300e24bc2464c8c9126a24bc00188d911164c7c49685b104a6325c3fb87931fb222f46bf920f11492326497835f0cb61a7c35d882b0e2e246497288c892330d7c06e80db0ce224bc34f86bb10561fb432d853324ca17bc2d8892d10d719342f4c69b1eb514ce1c7924486bf4f5c6ac80dd01b201c435b8eb3125e1a7c35d88251056208c3f6879519061bf4452926517561974498835f06ce0cf41a288bd079e3d844928e710dea158c67e861e86bf19744988d591906229437e83b70de21a0c48c83cd01b6032c039807100de0cdc43583251cae366c2f4853306be20725d5cc8324ca24bc0388e850bde2eac30f85b5126219347ad4ed19d7a0abc95c4ebd8ca24502759c00311b201c4039860d0c2e24b46ac9295190616bc45286a327a1356603880731d663b44496860d0006236430c893506c24f4c6ac88a49d67232419580cb01b60ce44978eb327aa225c49a86250d3e1aec415871706c23af29ead3d527af225c49a53d58196036c19c807111920cac0398e5700de366c9ea853112314f5698b88c89d7b0cac75980731d7a126c7584ebd8bd619d2759c07300e23af475985eb1cb9) (ReplayFast.packedGroup 6 0x335403b8cc1038a038406680df0602304465c81e303d6077465d8cd3197a02140779055198a5474aa2875d1e79551603b8cc100d207148e487cd199e13bc2758cd7199a122ca92c421126d54761f390dca0ab01dca944f3d83fa16642cd851b09363342608c07719820d8c0e280e1019a037c5a18f3d200a04f465d81e70516334c1448cc50a5e14d465f90f119a23334170848918213cf603b8cc106c60c040e280df0e9e1e9c1458cc521ba0f9c1e2460985a643c2230c23d058108ee2df863f0c15051607980f1197a54845f640d3aa36332203bc0d31972543403b40d3828a034c03b42398ea21f24230414581be09f400e80cd00ee01fc24680df050654f406f827d003a033403b807f04760a0c24f86b10c11034e0698cd50bf6180466b8ccd09da0d74a908cbd01be127caa28cc92aae03cc66390551989034e06680df04fe007479e407781be2fb403b91d3050632fc1469525198a32e4a8e90dc80ef33545f68065038a033406f85e70bf618042ff8cd7199a13b403b8cb903d2078c0ee8cc9197632f4182808501de444439a8ccb1f8e034c13e940f0442330c14e82c3064a0cdc66240d381b2034c5a182792a4a0dec0a2918b197d01de66a85fb19ae180466684ed17da557403b8cd303da078411c555d97da033406f827d045e32fc1468cc5067254765f68cc7051a33141fc83f1047308e465e4077999a14d466b85e7038a0d7409e87510f9242cc2318077001a0044386830505fe5474664555b9eae04f22c2c52d0b0a4902aacc7d90f8948e62448f4ca16714d423043fb8936407a11cccd517da03bc66481c5019a037c0328b4321660d7464d827d281e0a0c6638cbf003a00cc11d82391986179c30085ff0bf60a3434b8ccd19ae3314276952f22221c846658f9708e6437422483fb1e2a0cda859ccd517da03bc66480e1168648e465f828d198a331c8598cd72aae333430093e4a167038406680df0bf6432433891dd2165555e0e2830509da555429a8cd303ce32ec8c980850e1955569498dc3010e554e0068cc308c6179c8ee523999aa2fb407780df045e48e48e98ccd0bce17ec66b84ed222246346655551851a32faaa7c35d04f955361be9548aa970414662554983d2051aa8ed51d1985551e20784acaa8b0c5407f9521197a0724a9c8f2700fe4f84665801d19a6103413f85350bce3006600813caa270c6449b8501005a03928eac5e7061e330c1848cc5062e335c03382f101c6033c8ea952f0fbe1f1c331862b19aa333c3008ccd08c2118c239840d2a26145a845c39b03093f4e0ea806706c6002c7dd8fcf1fa6003c139400b8012002c845554385e20c241858cc1199208ac1b1922784e61dac913554187d21f343ae873b0f4e0d741b9911d20e632e41cc8cbb0e1a541c0839532aa7f07240e58cb906fa3322a9ec5fb19a954ee667940b199950a62458cd49e473c9c66580ff00fe412c7918cbf199a0a1ca858cc7198a1f148758f5528523322791c01f1e4554e600c80c91e7b3cf466a553788f2167c6685535873254ce0d08196aa63072c17b87ccaa5f021c17e8fbaaa5b056c663502f85ea0bec662902f198554ae1b9952985163302a93c4211e4554961448cc706e633028c5c41f231550c63768cd6a3a30bc417982f505f2330c660943119ad43060aa8cd0985b09dc11c8237045e0b9c1d790c1046e08bc17686510cae08e41da82e7198609dc13c85e7006600bc0158071038606642a881052086437c6168cd3199e13dc0a38cd7197218ac29a91d0aa470fe4663552182d2331aa8fc373198d4a1e943807ea8fb13eca3e551da81e546e1b78cc6aa333edc66a5517850e0a2c66a8cbf1f6e2fb2a8accd102de331aa0fc4d1283d544e2688ccaaa233d34667550f82ae056c5f6847919a154360ab8cc6aa1717ac20684ed08c517de16f8fee8be317dc2f85509890a24da674c09f03851ebe4ae87af25ad227e674889eaa0f03bc0fb550587d22cd25b3cb9716ce54045ca504d8d364132a81c1c90a6204f2a6dc08729b52fae5f58bdf0bd62ea2a80c531295553fe02f844ea00f03a480354fd80aa04caa7dc05d0265413e34d801d209d35ee34c8d7aa9f352aca52c69929f2529429d8a10a9f3529434d86990a76286a5b8c5310a5a2dc25eec52f29552f6e5b68bdb17ba52aaa7bc50108e153d68ee91db05d953ce34c8397179d53c63a3929329df004422d54ed9c8a39b41448c92a9d7152c36454e9876a07941d754e7841216b2a72c16f18b5538e08f8196a9c303f4a6fc05300fd3de62bc8ad691ff12042ee48f791ee14ec47f48fb9e163de478348e791f615c447354dd8116023c7e154db85fa1c3291dc08b00520064046813302be06fa3f4c091011e48ea3c0d38b05361fa43c054d98d36195479540d78ca6035c22093a6a9af023c0468347076953561c98f68a9a70354069884b07c953460d281f8a99f1b541755035902e40d469f54758d6216fca3a54cd86720b9a8a8c65322a10d46019803106a1532e32985dca8ff16dca3f4dff85da0bbc6ff87c2a99325a4a63c57714e953160188527283715b4a0d8566a9872a5c2bb896aa9834adc90154bf8aee25daa5eca730ae625a2a5dc08f0122428aa5cc2ed01f202ba093c343024e0d5a7dec2d51f7952de0aa8386a96b158c7a154b3821204ea116c223045a)) (q (ReplayFast.packedGroup 6 0x50a47ac460d8ed630a22ffc309005e553a2c3cfcf05eb0d7414042a38eb61e9c3be822b06c60a741919072800b00141518cd7061a331418b8cc105160bd2151c587000a046465d8085023a046c0698b430bfe331418482a30c7a54345f68cd50c1a17cc666460d998201a4276873501de32f430690c08c7b0a8c00285ff198a0c246608069023232ec2c3808501a654ec39a950d198e2fb40778c048547046465d80050bfe33141858cc9060e330c1cd8309198208ac2c380e301a6041c0188fc70eaa0a8c0c286290c5615442628cce8bff545c660802f023604745a18cd5198e0dcc14085ff285517c61439519197d161e00280e3023232ec0118029038e074465e8cc92a4234d418a8ec517d900160028cc9205e3304a8b8cc50b0743ac6634005a05e330403481191976021408d80d3020e00bc1db81d1000a07c42c3874d0be2138c280850309fa1cf46668cd3199e1f5c2ad8d3f08260e6c2c184ae8be3001408e811b168618f42f88cd48c7b161c3a6800503e2046465d81d1076e40bc660811d0236041c018802f0fb23f3431e8ccf214e547c7a58cc30aa2422a31ec031000a3f340f88119197607448178cc1023604743ec85870e9a0edc083802f0c7a547c661839b0aae061231ec069168618a437386970c7a1dda7e6c00503e2046465d808501a607448178cc100d200c408d811d0fb21cf43eb85870e9a0edc083802f19a64734667855b1a7e0e6c661951f0c5212bc2098fcca39b32ec85385690989429e03486290c7e1dde3bb8cc28fb31f6466984eb1f9b53dc66647d9968653dc66687d909ca333a2c3c0310236047400281191976074404280d3205e330403481f1018e00a4011807709c603942c38cd3208603fc662880985162fb23ecc6710fa718ec301c6e70d2d161e5a184eb199a180ca14923c83e3008c014807701ce3f32002c119197607441db902f1982046c0698107004600a4017807719ae001407380e509e613d42788ccd19a6333c2f5855b0b0e14b466881f110121f4ca03881f0b0718a4a8f8cc283e313d466984f1199e156c05e874d0fb2060c2c181f102aa32f22c3d1cd2ab2161a002ccd72aba046465d808501a607448178cc100d254ec39d87df0062001466990a70bd63334aa28cd4a14f034ca0386292a790016a9d8031214e3334663902f198217ac03481191976021406981d11f761c843e381572a1e00145f6553b89da13a4a9d555d8d625572a9ec119197607441db902f198201a408d802f2a3e330c115839b2a7a0a7466382c302ae2fb4144912d197d557666b8119197607441db902f198201a4042811d0236034c0838031005e2d0c34b85bf2a3e330c115839b2a7a0a8c3158ccf2aba031c3a681850aa23d2c37b555d8062008c014807709c613b42608ccd0a0a423aa9ec08501a6041c3bd8fc70e9a1cd40c284ed09d215446668f5f199d547e1d882c0a05f547c017827c81a740bc178802f04fa40bca9e8cd7060a034aaabc13f1eae4f72a9ed02f05e200bca9e827ea05f008c660830319ae01dc27b902eaa8b122c84755398c3e3352913c3030a6a17ac913552589da13a46668ccf0122201aa8ec30d01ca0ce428191f4a81b331418b8cd50bf6474caa852879992075465c81cb180b054c65e46098e3a1efc38f847321d6122c2498cc9199a332c180840d0c12330c1158c05020e4a1c1868cd709da17ac22e52878c12330c8758cc90e461d8c38e877500ee43748788f3107ce0b0c65e9003053a072c1cc8cbb2a6607da304c3070c113c8e24f810500ee01b4a9c951519ae01fc00f928719823c8c8478ccc9e47548465e8e4d19a60734a868cb90a6a3c8a943c105093e5034943838f198d54561868fcc9ff7103427684750bce11743e48725007e1db465e8ffb19821834a20d51719893fee01f840d09da11d42f3845d0f921c947fd8cc526f303c403c4ffb88ea00fc3b68ffb19791db607780788c1b179c229865b2a422fb40828b43198218341818289198e32fc8758f31237a0b841698cc901c6330c2d5822b0a36054c2498cb919960d8c29882730eda542a940c62b0cc5415617f93789c9b545466a80ff09ea39346669521197a01b403b9055198a54e4072902921720c346608cc919ae072ca868cb90a623c8a82acf271f6e03fc27a8e4d199a01b403b8ccb081a11d482a8ccf0122039466391d12a4232f40798cbf02ae32e40e48531250213b466b8317050e3302940d29308b541567268ccd199611d48e89521197a03cc04484e5198e055c65c81c90a6253c2726d09d01fe5102608c7111851001603c800508b901de03b8cd485eb54345f6407798222fb4a908cbd00ee33045a19055198a0bd40798e4ca0ab127c07080cd01be0cdc86e851b20be5082726cc1117da127c03b8cc12502334c79e9055010a002465d81e303ca32e4664951d06c63932940d28103d632e2940c1e7197607b4664807719820d8c8028e4d8ed6393279ec4eb1e7a3332726c077198230445f68fb7197e088c24f80df04e60a1c2f38cc521ba3934312505598222fb403b8cc100d207140638f552a1a32e482a8cd303da079c6649005197541566088bed2a4232f403b8cc12a3a464c0f28cc920aa4a02a8ecc1117da071409c90558a5e5452608c077198230446648cc721d63a9a79ec4ef09ce335ca928cce9823) (q (ReplayFast.packedGroup 6 0x41c18c83131992330c0ea8363207900360f88cc10016334c31e8ccd000a32e403b853119a206540a2800d198a038c2cf875b061a0c1c2cb8cd7198617ac614928906e9065631e8ccd000a32e42988cd10016334c0c28cbb004600a40ca81c903aa32f466491250b42033c0718f4307a606346c5419583e233042f88cc9032a09b61859440832b09b40ca838719ad09b60028cb903e233041518cc706ba17c4664863d199a14c466881851976019c06980770e6a3f1c136837f198a0fc48be83e519860e6480182c306690dfe14583f885470dfc2c38cd7032a0a8a2f8c005197207c466080d3020e0d8c1bf858719ae06543864587800a32e406981070e1a0e1e31e8ccd03e233042f5865b0016334c0c28cbb0062021c04489071986333c27d8563098a190494a437f83e233040058cd3030a32ec31e8ccd0062038c15180870112330c66783130ac6131466b86410bd64a5448342a3800a1f6465c41f18016334c31e8ccd000a32e403380d300ee07c4071830f062a0c2418b8cc31992331466b808703aa051439e87d706ea0dfc65e82a30a62165c2d08cd085470a8c0028cb903e20c246628145062a33240ea91d486ff07c40058cd3061e330c18b8cd7010e034c1848cc5028a001465c8067062a33240ea873d0fae0dd43e6875d01c601dc1bf42a38016334c0f8830f19860c5c66b808701a60c246628145000a32e403383151992075439e87d706ea1f343ae80e300ee0a8c65e837f87d2075439c859686eb061465d863d199a15442b1881f199d0a8e0f8830f1986021c0698309198a05140028cb900ce0c5466481d50e7a1f5c18b8cd701c6002c6698185197618f466682a30a6233442d082851e86333c2a8881e854707c41848cc5028a001465c8315199207541878cc3010e034c083802f0b0d0a1627d94b483e3002c669800d030a32ec31e8ccd000a32e40698107004600a40178077224a13d465e80e5039203fc5f681f10a6233442cf85970ac6333c044873683e3002c6698185197618f466680051972034c08387470e66022423b8ccf1996158c792400d804600a403b80e72031002e017800b198207c418a954f001633040f88315000a32e40eb863d199a14d40c28cbb0242047c0698107005e2d0c84087510f920a8c7e78087011200346618ccf08c60eac2f38db1050a19041bf8696854700bc1ba41f1801633040178cc903e20a8c0a28cc506120dd62fa85e704fd0a8e66482a30c7a33340838005197207c484087510f923e740058cc103ae14d40c28cbb023e019c069802f1f9e54bc0068cc308c60c3c2f382850d660e1a151c63d199a041c0028cb903e242043a887c91f3a002c66081d70a6a019c06982a31f9e54bcaa942a3830a32ec0908b43028a331418483750bce17d20f8c00b198217fc662814506ba001465c81d70c7a333429a802f0502475413e400b800a32e4005836305463322005d517198a18f466681f119ae17ac2f880051972075c29a80d3020e17d40058fce85470a8c65e9517198a18f466681f119ae17ac2f881851976001465c80d3020e0d7466383f122fa330c043860d01de300c5f6460d83ae14d43a342a3aa2e331431e8ccd03e2335c2f582a30be318f466680051972041c183830b198633241b1860d21010a8e0028cb9054617d41b1858319910a8e31e8ccd03e2335c2f59517198a001465c853501a63f4c6648cc707e23fc20f8d517198a001465c81d70c7a333429a80d3020e0c340f88747032b061465d8031005e021c0448cc3199e13f431f82c1032a13120c2c63d199a001465c80d3010a0a8c6628145030a334c27591ca830b061466485f128610fe60b78bec830b0a8c66283f91982001465c836303090a8e2f88cd7004600a403b830d0546041407242a38be213dc66b4185830a05141fc8cc1180a008c014807709c6039407f8808830b05142f88cd707f233040028cb9039e18f466681070062038c18c83131992330c1b1839b054630140c284e50aa2333c33584c48be30fe466080051972358440d8cc5028a17c469f8bed06c61dac664481b9ac2038c31e8ccd07f233042f580051972073c0838077060e0c2c6618cc90456550c1cd8363244e14c440d8cd319a21d9c3aa8b830309358631e8ccd07f233042f580051972041c011802900ee358475380e7028a17d40728cc506c613d42788cc9198e334c66783f120ea40d2753c3f9198251040028cb907f2330469f8cc706c643a46644d3f8c7a34fc6664d618c7a333427683f9198217ac0028cb9039e0214069810706ba1c342fac63d199a001465c8107004600a403b80e701ca13d42788cd31ac2333a1fcc02f07f217d40a28455198917d61fc85f5005e0bd4602477789ea167c2cb45f58c7a3334011802900ee138c27684eb19ae334c18b904301ca03fca068bec87f300bc1fc83152a3609f21fcc00502fa4e840178cd50bea05146628fe906123c8c86e834b070e2fb41fc80ef197917d62f38cc919aa17d42fd87770c7a333466b8d3f89da30160028cb9010a073c3ecc10701a61c323bbc63d199a335c27680051972073c042806701a6041c018802f06ba17fc662814504fa503c39a873b01c6330c3aa87df073606142a88c47098a4a04667476b86163a9a3adc0051972008c014807721720414664902906c6330231ec4f30062) (ReplayFast.packedGroup 6 0x9dc66282f90016335a006c3970d8e05ca002c005001a333c0698ccd28523d32006c2f509d2139c00640d385ea13b4275800d99ae034c6694005800a0dd4660951b001a0bd45f68815197e0a34aa54005801a552c00282f517da0a341458271197e08bc6604271801a033c17a8bed051609f46604005800a332203bc5a105090016006954b079a021465d800906ba09c465c81d5001a0bd45f6800500ee040c65e83e9026e3fe43a781a10f4e161a1e6c35d04e232e40ea800d01ce0bd45f680650f9a3eec3ae8f9d04e232e40ea800d01ce0bd45f68065000a01dc0818105197a331483883e9222e32eca9a950686eb510413bc105001909c6a96800500ee051c00682f517da040c082817b2a563312136c53b152507c62398f4c806f13c4306400d83e200dc00641458b4a0a1201bccd5006e40cc666403785ea2fb40a281f1006e3134aa8403785ea2fb40a2826d062e335c1878cc3062a33240f88037197a0a3465f8cc702da0f320a2c26d062e335c1878cc3010e0c5466482f101c607c413b8271199e1834665840d028909c666b8cc3010e104c0a2c5e709da051417a8bed00ca0a3465f8cc7231a332c23b8ffb08ba33443e3815b1f76075465c426d80e207c40a282f517da019403b8fb5199e02241368ccd09ca104c1468cd5001632fc6638cd723a6402c64d837305f2179c6648cb903aa3eec3e3845d102e11cc23c8cd319a254dc138426d80e201dc27980e5005a3354300848b08d907c6662807719aa07c42798375198209b403987c3198608ac245851b0016335c69c846b066a4fb416183f90ece3f1c82a951087f330a41ae8cc71efa0e5a1bac3090c02482a136ccd503e213cc0058cd700ee01cc3e18cc305fe34e4263846b0bea134c26d8ccf199613a4315840f095a1f543ef866283e311ac66a8b43199a0fe40058cd704da07c428b858306ea131c27682f517da0c1c66185f509a6136c6678ccb0c5611dc256902b08b9160e209840d199e183466541f18926332c20682f517da124c665803f08e613b422e87c90e4a07c2170c51720be146a136c5ff19aa0fe466682f517da1824667860d199611dc6668cd507f21824667860d199610340058cd709da11ac17a8bed00ca11743e3858305c20ce46648cbd060e03bc136460d89262d32170cccd0016335c2768cd507f211ac17a8bed16860a242c18335197e331c66482e10b56146c24d849302a633446658cb90a6210341b181d518011826666800b19ae13b41fc846b05ea2fb4209860901de32f4306845d0f823f1c19c8335060e0b0c661822b20a9183617a8bed08e611e428d85a919a11826044800b19ae0c0c66684ed05ea2fb4032858306720cd4663830705864a1c661873b0c5608ac7ea45ff9fda33021fccccd01c60cdc27180e305ea2fb4032800500ee0b0c2ff833905ae0b846618cbf010e08941448cc1198e3cc41f88cbd0386332407781cb006e0bf439d8c6f1fd21df4616829d07f117fe07183390beb2d0c6488cc688d717d466085e719aa11ac3a58cd70bd63334a1484511a723ca4881833488d717d466085e719aa11ac864833719ae0c2c2f58ccd2852337431241f18eda07c2235c5f519820cbc2f38cd500ee002c66b85eb199a13cc403848b005a11aa2fac5e719aa0c248ed91dd18de437419b82ed0caa1884a9c849b1f190bd617a8cd48be30be47dd45878b0e065a1fdc48f0c02460423742f585ea3c8c66242f585ea127c07f944285eb47440a2800b19ae127ca868cb92a4232f47268cd309de072466690910a6a007402992931996542c2068cc108c6179c17a955487f3065c65d4185820a40a201bccc7006e331418482fd010e54fc077835d00e201dc1b98cb9030a370ca6d9193011a414c4038cae830b0414184807709c65494814818519ad00de17e80872a7e03bc1ae807100ca001403b828d198e335465f9541045e138c1fc803700f20fec665805f0be100de2718071000a00dc01f8ccb0be3345c86d8ccf09ca33321fcc3e90e3a0fe43d18587873244721fdc47308ee3cf46668cd30c0242921fcc00500ee1c7439187a30ec641cca83953319750f3627682f9028a0f346618087001a334423c900b189a33241b98cb90a620754a7843cda3ba00321c3c5b90bc509b666181cb2a5d002e1c380ff17da09b4005438784da331466a84f700ee003418b85fb24150dfe08184f707f50a8e20c950884db335427b8b43020a0c3413682a30a2e0dd6663810521ba324432b8336854717ec6608f2317da11cc2498ccb007e331c68e8cbd01de1db43048289197d09b618681051686442486e83cd066d07c6a918cbc832b07348e4413f820a5452069cbed01a604fc66280711982331c06d80cb16860a2465f833705c235aa069c18500ee034c1869042830b00140158019005a02446678cd509ca33342fc848b247d04fe038952881a72fb4005ccc5051650346604005968600c431e8ccd030a32ec08f8121000a138c27684eb09ca335c6698ccf0ac61f4c26240058016334c00281851976008c06990531989034e0f8800daa2e3302002c00d03e2330431e8ccd000a32e4069813f032a335c2f58fd304da332209fc0e3001a07c4660800b19a618f466680051972041c05c8145198a1d6c1868307027e335c661874f0bd630420cac00d03e233040028cb901a6)))) (q (q (ReplayFast.packedGroup 6 0x14c4aab4f19802210da76ad0dd01c648f208bc1171841375637d8c25277616b26e8cc2129f6178a6e5c6d507b64b2c78c86f089931fc44019203099237726c9c69f1da9363602b82649b130334067858b0f521bd26c2c22b05f60a7a6c1cd83038e073c6c44d839b96360a2e3c6510b8e0ab43224d819b02073c0e481d51ba136066c081c703a236326c0cd851b01361e6ea8d93038e361a6eac1cf03923752949c2af1f854a2630b8c069ab313f46ac52878a52048a651c08f19454a0e297902ea50307941d494e2a40b033c0719172a26b0f3c1d74da7a40a44d497e406980ce01a46d352758af225b292bc053089d49462769110a4831bc48dd86f2a47f021c1798fbaa47b041428d502ba17e40ac9ee52278dfa495a7f3cfe7052548461579140a07702ac32b903a9fe7094c591cb231fe5482e2c58cbea3cb1acc2c58c24a3b70ab412051d587c24f1a8e8cccb0c2532360be8c8ca39b31242208624a39703b43a34f8387723e0ca2751c183ce066a3cec3b90f3a443a8dfd38521b9219e3518866a373199488c51b59e4e504a8d3c69f0d75468630b928e991b32341f6519f88820e1a8cec39702e9464e27e84bea31b077c65e518181160b9a2f2c5e50bb9455e00b802300da455a2f2d14d04ba17928b8d39525e523fe24588fea27f44fc3b051698d6e0e5a6f2cde507363a228abc13302ed44fe7ce902ea23b3d9ca7d511781d6026a887c3b928394426349834b25e5440e2f184850bbd43a618082fd1ca1436e9088566a19b1a3c344869508c1046e08d9548a067071c8194def8b7e37ba7f6d01b1fd9432e0e3939a995f00fc65750b389d642ca864c4b7298931b61468c6ca183021ca334f51805e3d4281ec691207910be2e4842e89b3172426c503581be40d285fc4e524e939360828e4ca14f1c0ca5046cf87261b3a1a6c599069938b608290ca8ba716fc7164235846a174a845c0e92845421e2789168a10314b4920507583464f62839c07127bd333637d8ccca0bf19348664ce5810633920cfc1e3033d36866d0862691c708c4471505b87ba4eda7a8c01b1ea140f6293936aa06b0f4c98c41938b2a064a113c481210d03de07b82268eb7158c3ad4f8b80b63e2a819c0eb29a140be0e7943aa0330b1ca1f4b4d89e22d32809c1e523313d2e2b18f4aa0030c4c31f913898831a346204fff9f6e323a7fdc31505053fe618e86769fdb3c4c0104f618d2a1a3496f85611ec13f56108840888071bf42014c9b862e326a7e9c27904813f3e36681469f9b1c0c8b887369f03469c35d4f3f8b624cda79ec3b9283a068c6e64f298c4a532a791c3e124613b16a2285169d4f096493c4e8b8ca612dc21f84e09c9b13dc28d4e338b2a15ac2b381e50d1a1bda6facdf501ca1654a234df58b2619a477a4def8cca4464325865119b1370e2d48f3e9ad701742264d61879e34e63328cdc9a4b39441cd8e608807100c37945399a4a34e429c89af0c3618644e089c30b6219dc40887f1192e262269fc577128d0e1e32683869a7314dc19589a324a2349657889c6925b24b433945398a7226ea68ec2591a331fc47c88d05a962173266bc5f50d2250121fcc3f90c15335629d88c699a7126c2894cd1839207e2235c5b90bea194c1c38e2f00ae0b642354ccf8bf65002666c6b10b1e19b437744038dfa101420191bb0de109c62748270999710947ac4cc9862a42fa663c0f7016533161c791e4998715043ed87dd0f7e1d8422d80c3017a07e2660c4eb0b3614b422d94a70a8132fe35886f2997b416c3794cbb8f821c7c22d80bd00f132e627884be8b03139c2cd8580995f11ec9ea8fd10ed930ee0858740986f139c8d04c35837e01540de4c2d80b6015c0e04c1185364bf2602c6511bf130062ee90cd0b7640ea5f6c11303312e0e02a910e968701540574b0d8b1a4db256ec64f250525fe341905e922f00cc15c82bf06261cba489c913122e30ec1448df4922f0a341438c36922737c461a828b1bdd206e02280eb034a46740c1481787562fe2404c651055e0bb23efc6bb06564002367c54d0d5e1b3a148c6bb1ffe0a423eac5b70c2e44fa1cfc6a1161a0d361a686a10d4619ec34e86fb0dde1bc45248913122e163c2c883b707c20f6c1e88a7f15420cac1f587ad0f3e0e7c90a897f034e06ac70b8a12869b1a843ea87d9161a0d3433787df0d42244c48b8ac310120f8c78748098d3a30942c886a11226245c78747df8d422c44239865b0d421a8c33c87df1012292453f8347102e203c35f4817904a200c3178295075d202635086a314920f6c53f47df8cda19bc35086a30d3a0e644048a491226245c1f187de901330942c88913122e1f7e8e3921515ba15e44bf47d98d421a7c58747d58d421a7c3328b0e8fa70244038831723811e0627884d509850b1604884fb237109de13b8d251a0a0b1468c476b8daa100a3adc1e71f011cee0f3879a8e730d1c9c847378e06455a399c6570a2d1c3683283548cc719542f1463d8cb64502306c64d056e375c8664609821e404a2ffc651055e19222fac4bb21a117c64be85771601161e32786570041160e9838b0088d703ec05643f98d261a2c1c243cd8cba16d43c04375863246fa17ac11327d10a1607985f084ef09dc74582c91c8109de16582c71c6509c6207919e81a703e416a91b48017193c88c4005800a) (ReplayFast.packedGroup 6 0x20ec30b83931ae223744a094711271237633a88110fe239e449e891d11b71a847c048cb91d60d8c1c98003118601cc038901510f2232c12988db11ba1ad42db86130656196c9128f8091bb23ac1b18393202a21e446586250006094c46d824b10ba195412188c300e201bc0368c6d28da4a3c349868b11ba0e3434f8e0e919723ac1b188790726405400188cb11e623748d388251f223f646bf88b091e7000c35a924d11c351c446d48cb918623ac1b1887907264054001862506561ad444b83550f2620b491286ba912f01c4037833d0cf64e321b1c8cb000623cc470800311320d8c35586f929d6225a1b1c8790006230c00b802511aa0d8c1218265241e24643c888dd0ee20cac781436391d61b1c00188c301b6032c039807100de0ce4195836304a6236c48c8db311b90d8e038806f1b3242341b18e22920319747c048cb91d645a4465931f1219232e92488ca909f15e42b8884e90cf0cfc433487b867e21ea465c8f31afa036c065807110fa243498f86190672240493688ca9bcb02ac6e4c65705dd371632a8f7c9b7f02e403c4db384de366c72b85311cb535f619588c299ab1bec98a48f3a2d223ae4618d7d1b720d7c4798cd5104a3e44350836100de01b46d98171024a21f44758845116635fc44d4db383de21f41af88f319aa20b43d9836100e201b41f7831d1b66226c83b824318a136e66dc8d918a9236426d9c07100de0e0c1db92169b2301bc0368d9102f135f66be890c9b23083c8ab48d191a214f44794d7d9e72152c44b4d798d463e026bbc65d0ce5186637c86ab0c324c8a6b8c07300e2359e2df8d5f8cca4a526a2cadd0d22455268ac211258933be02e92f498bb1944157915b07661a2434986d90dc63af2578d105255645fa4ead3af0805263e313860e903f0c44866480b824249623f1d3390fc619d22f2c5bd045e177a2e8caf1137d157e4ea898e88ab02346e2443b9dea0f9209bc051026e3f2209ec531027910ae0eb85352ab642ca11cc1130ac608e21fdc083011233ba1e2c6970523157c27d9376826f127c09b42398e720ebc3cd413b847204e209bc13702c60a4409a8f27045e4e6c6269371273904de14881351e4e08bca0e8c4d04fe4dc4067813721ea05bc9ce41378bca0a4411780511e4e507422a8c4d26e24d7c13f80d51a2a48c437d83fb085607548ee86d504be0bac13285c905e20d7423985d1026e35c46bb9087027613946bc413783aa042409b87490e9e1c4c7d087a7078a10ec75683e91d9605a470d443b8092466ca09843a8ba309fc07180cf26be3bf477b8d7d0a3210340848049098e364409b442b9d463bbc2468ee90a620cac54943fb9e4e5074626822f26e20a4409a880b07f610ac117941d189a4dc49af805104fe1acc37b826501c6037c06a904d00da317498c85e527b2174477343fb885608bca0e91dd189a4dc49af805104fe0a4409a86b30dee09948a080e301be0354826806d07f6207c0b48c5d1a8a17941ae931927b217448a68e951df238740838db2903f08bca0e8c4d26e20a4409a8f271017127c9ce43fb852210ac117941d08aa31349b881351e4e202c9ce83fb1d35202e215941d189a08bc9b8935f0d661bdc8ee805104fe09948a080d508aa0a4409a904d00da05a462e8d4510161234704480b885608bca0e845523ba31349b8935f246209fc0678f270df6038c4058f9d103d3516a3e86970b7645347a58122901708bca0e8c4d06ba1154148880b0bca357a40fc7d1091a14647438ea51d5e131c13845e5a83a3134028822f04fe033c0719371052204d4793904d1ea64f949ce442b845e507422a91dd189a4dc49af92310daa014413f80cf05221acc12f82eb1e4e1bec37b8d1504ca038c06f80d506ba01b422993192742179440f90711ace075409b81070212453401a8d450ac610aa6b3cd671bd2202c70a81b5043d207e7938291045e507422a91dd04fe4dc4626835d00a209949af86b30dee48c436a86fb04be0bac06f80e3263217942a885c908e61d243aa87cf0e2636fc7718d671d2210340848049103e10d477584c70ac62fbc6f481a1039e060a6dfc74f0f4e1d243e78f27052208bca0e845523ba09fc9b88c4d06ba0144132935f0d661bdc91886d50df6097c175806d01aa037c07193190bca4e842a882f103aa0f141e38dbf1d12379440f85631d6d36fe148941d189a1acc028822f04ca4dc409a8f2700ea0fa46df8fff273936fe028904d02d2317484c8e1e8bcb154429884ed01aa11cc09d80e3019e3edc28c9087098e40ac779413b8a6211cc03690b50f8a3d5409d8107093e17926d9c0f309d24bca6c8c7490e2610d268ac22f283a4d7c6418c4c8d9f021c04180891a290a46793822f093e0a449c8822f00a201b4626827f0282099406a914d28310a4624f941d189a1b3c117935f26e211547938051048609ac03a826520be4e740b4838f1b920a446c88dbf07d236ca148ca9b0522197455642918d3e0a429ced39d2831507624f939aa827131c0d08beea81b147c54a54078dee4c6698c8596a7db012421b53e98092103421b53df8df64f1a9ecc697274314a49d053b7841e06f29d0c52700694e6e793822f2723014413285b728314dae0e48136a6331bec378530780ce01ac6d65203839e480a09ec4ed047204f2979c1d529b548f60288264a407)) (q (ReplayFast.packedGroup 6 0x2754a0a8a6f135e28b412c8327067e423493c83b71a722af24eac6fb0d3224e4557857113aa2ada561c6f91fda3b72537c3db259618dc66e49d58b1632b497f9228928318f475e493d8b16455249ccf13203610ba497c58b2806418c2b549059e9a184a461d14b06c11fae53288ad120a2aec3f588c3135e4fec55f829b13ea0d0412c8d410f0a37823f5cabb120a22b4532892f0fd524d62bb896c925f2a1c37c86991e2626bc193892f157e27d412c8788925f3c4c4d784bb0c9e46e455e89f50b6209642e687f112432044784491d8d56152c2994919a1ee15aa486c003027e005a482c8ad0fd63b7437c854b11c1240632b8f5a91e70fac477c295063a3762474c6a1156915ee1a2910f077247ac7c283ed021e069c0c187530af523862c585331d8a2376346858891b7000c3588ccd288d235612985b1067e49f473b48d18582514418886f090b316fc9d547eb90b222b43f58a65157627d455b88c3135e23449978ab891a323442b9896c91a309641a08f7d27f62afc14d8d410f0a1e849c59093063a3282465d32f1589231e32794829187195c6fc47eb915a1be434c885914ca2aec54389f506823c4c4d782591fb21e4412c9279157a49dc55f864f0cca1faa459c64f237122c634c88af8df23c4a456c8ab15751fae3c387eb1e0a173414a85af0c8922ae560947113e922a632b80ab05d9222e38b888b0ce9226e001840307aa27549e58fd491334efc77d487da8ea174c7978dee90f31a349bb8291219d192e2df86650c9521d693a8aae90bb03ec28b4859955e15c455b48578ab62b0a427c2af257217fa423c84707565012423c64f09761bb43234841a2aa51a4348883d897617d4a19856a8fff1894710473780064e849fc80348c77162c348868b0ace18ec1b0463d8006419a299c0030b162d146ea836086c7199475943618b1646221afc3dd0cd61bc21abc2950c790cce49a92de8203199490340dd8c9e3c7c8aa40db87a2115a06cc58b2785032e32886d880e31ac465f86ef076e196c1ce867f0c5d01be2df86650c8a1b54903406d86de503a013c1011b81009613c88ee8007000c19983951b720ccc9338002804716d46f640178e063f12001c017202a008c00b88d10666086c00188d5118e20947c8802517aa495409288790e6e3f7c45883c906ae0cfc44c4025918e20947c8800306661c0c1c7887911324b2442e88a711c1008e923801780460d7c4238333041a243419980230dfa005c0138361004a059c0e1806f06661bf400b807100da032c1f8849b18b5032e19986fd175501be06e80cb21c5009619981a108e6037406d80cb0a6601bc1db8407066e3c4c28c4017802e009406c825e80df0ccc1f3807100de0d8c3ff8e2b1b4637f401e892e86c70ccc0368c9d18b20fc41b18c808fff0a241458e4707e238fa299c07100da005c012911b167a2e9c1448b96804f0ccc37e802700e201bc0368017004a05e422b92eb0a6e0edc48685330db2446c5c88b3305122e82299c3330812490c17181bf02fa226c78588250f3e21f449888b283ff194432240278a660cca011c33300460e3c01340d9802e009488d9260804f008c92283328047009c4578023108207fc45488af10ea036412991fe83ff0ccc38180db0196005c012869b0db21954329864d066e216405888ad05760c949cc88830ffe22ac30b8276804706840118017026603661998549241901ce6a88e811819009e19980d90196008c2a4821b1196142c2c588c3079e1e6c013869b1e5a19548f38073109e15cc474407390ae222441e40278a92232c46186ed06660f3c6c883f101ba009c2c5821b0a1612fc2cc847307ce036c065807300e201b400b802504ca316c489861f0bce35c494a82c10d0a3cb432c82e7015e068446d81fb0ec21f1ca128c571c5239641468c6883f707fc05c81fa91b701cc038806d1002389c63e828718a9230e2a488cb0b160ccc10d80dd01b2236c479924311ba4c643418f2d05c6484c46148f386661c0c475c21b080d237618e88dc91b70ccc381821b080e0c7492188db0de2237632d8d791219236e199868f0d0644d416b906e91970ccc85388c38666008c00b81332419225e1448d9a912705f488748918cba4b8a437c551030520ee1dc8a6f1e0d0d8e038806d051a0a1c6354333804a005c47583630666099441d839301b6032c038806d0672187c62d433386c61acc475836307262434465833310760d8c461807100de01b444988910656225c46d8825105a1ecc92783eb03de0edc1c686931f220d5c4378125092e05ca437c35525ae090c331886e91b71aec35089209127230c34f93c491071a7c480433391d60d8c1c9890d06c601c40378883076e0e3419e869310fa0ccc12183550f2620b48d38892866701c40368c5b28da0cca449c83b1209220e461883b110622448d3882d0f6635f41f5488391860cac46183eb0f5a3e44461836301b6032c038806d0672321472e889705120d5241dc8cb06c61ad441d8617249920ee475836310760e4c4618883127a0cac38a86a11239220e461832b11d60d8c41d83931186220c449825307d634643d64883918620eca3891e1110520ee461832b00e20d8c35a807300de0edca4686930c26196c47583931076224c46d8882907701c41b186b500e601bc1db948d0d26184c32d88eb1196) (q (ReplayFast.packedGroup 6 0x44dc2d986a3067e21141248f1b06d61044086870f0e161df429285530aaa2184898910f05fe400a8a8c4771925435656c857115ed3f86a3c89969ea74d4c2d994c1048610b47f048ef9b2623bc441419181d24352014c02903210e26184838887b30f647a94f4b8df63d2a77bc3cf1ded40660749018993b207c64e50f58d1e4542012c5c300493d460188f5087c71bec1f1481f8b7643d21fdc08507f50de61d3881e82370de408d52a18dfe53aa82dc0df20b5435602290d4a50f074c9fe4c018ca63002306c08f0c1916060e68580a50303cca98458589d6161293ed4e5289149d604493eaa4db19349b25261a4c2271a6ebd2f71bad008e35280229fc322a47f093cea4cf1bec9225261935e14fc4df5121a24225d292cc6530bbd49563468a2ca2a31a548a89402a43f107c90f525397aa06f2926c43114d5492e4b8857315c9492651e857312c5491e35d9245905a1ecc4158717064e51ec971524394e615bc53a4afba6762bea634c3df07ba31a2920d40d152546368c68c24a46f0f3c7855229842a4e6408981be90171a5c08a880aa44b29144ee8997291628828abc6fb199a1ac42c59229125e062465e4dcd9b9a0edc8ab52158d623a22831c0cd20c54836358920c86770b7c19d4ced99da1a5a906c66f0c1528fe3588532947728fc29d8a3aa0a7414c2bc857315a125e657e857712f1482e4aa857913f147fe4bd857915b1414e829896ea3ef086c0bd51eba782101a8f0c5090a2236e446d859127be27528e8c4f509ee10ea526c6a10d462932650c17b022205e20c8c0310036375c65082a70322039256acad50ae22bca8e3d33115f546ee850941f094541c683889769ef33de44bc51aba5c228228ccca3f0aea28c28c5ca3f0aee258a8c4ca310af2258a8b8d4bf15f5436e34590daa2d326b42b889b0a2a3162c8a851578df6482a8a8d2811849337e0f38cde946715e42b98a32a29b1a6c329906ea28f28f42b88a30a28714f457448fb853623ea892c4db088d44660b081670809436e348858b21b60d82884c571137943d621f94caa1e345048518669097d09fe8ee827e843b370410e8406a1c7015c02d81c2a19f35e40e150cd8b6e492c20c92d4a17325542bb8a089f6704bc7d94ad795ae2bf272ec6551cb942de067912884ff09fc18482e886f70c24878436d86da0dec0bb414382860f641c150b394e214ec53a426d84da2a5a1f1c6b307c616443795099826e128a843c56f15e92b5e2ba8ad6a02b405477242638066007c13150718af22b52833c01b0161418e101818923cd411e01982b89f9305d40bc804f1f910e168238384a0b30f8407243d787ae0f64072437d86de0df40bb4d8d85d2363417550538ae225ca826c4f31995410e0f680e4a07f3b147e65015a286496a809d1f50a06320a06dc38f01b53ffe10c83749fb70f2420243f98b5a16344ea43898d6a0c2c18683f886970d2c1c44dd58df637527eac59113a93f3637d85491e9627527e2c3db1dc93ed613c93969f6706349434f8b8a06295a787c66f0cda0392566c3d11e1d2ace5668575156529a605581be94c729a42ba8a62834f069c8a44f858e063f6a494c7031251389e10a88431c4e429a4b6cf8512d92abe2b88aae9f0b15cc55b46678cce48dc27c9118920b241488c4f65847a0afa7a9c34703ce0ec27a5c59129cd3d2614d8a0e9e1f1acc1c784029e17514c3784dd59baa1bba693c6b112961a5a644cc89200e349a781c6b10cca1bda77ec1a910193be60c38dc09b971acc6e54e778dfa0fd473b4ef787a2534c6dc4ef38de20c342034eef8b2219c437a4eeb8f3606fa774c58f0b220f4c69c4ee781ca2f546744ee3a41e211412181251d653b7614d865d25fa3d949714ecba65a112a762c3e127bd3ade3558dd5244122ce25d88b29d6745d49508de49d5f0c746f24ead9e3a09a437b4ea38f1a3a562ac8a0e9c8f02ac9a34d61862e1bda55fd05905d12af61a88cca945b1a4434a91d0915b2f5481f80e49157196c1958f808fd722b445587eb079e4bdc7238391157627d45168253067e49e49a18abd1ac22afa748c68f2269337e6768199069e337a651d0a70b2229ba199c58b0665000e0018ca288ab000c22a4e8980064f62743c003274137560018dd49d03000c7c54e778006490272ec00322e1396600191089c8f000c99a4e2b80064eea714c0032025389e0018fcc9beb000c6fa44038006100a306c0030c190b1600182c49297000c4a54e218006544a70ec0031f69386e001918a827f000c09f4e15800654721bac00306e9295e0018a569c1f000c9294e09800645326fec003288d37b600194609bd3000ca2c4dd780064c226e0c003279536e600193ae9b67000c9da4da380064ee26c8c0031f6535fe00191ba9afb000c9c74d7980063d226aac0031aa9345e0018d168797000c1e54d718006471a6a0c00326c534e600192148a0b000c2824d3580064bba650c00325f132760019150990b000c6eb4c81800647da3e1c0030f8531b6001919898d3000c8d54c57800634d25eac003228d2eae0019124958b000c85b4ac3800642e255cc00320a529be001904281cb000c07249d580063c3a01ac003006924d640187fa915722ac55c89350fd622b434c8ac291572aec4ea896d11561aac2a585730a662ada4eaca87115a1fac7be8abb13ea) (ReplayFast.packedGroup 6 0x25142b989b692cf0f8c35989670b160d8448c84fd098224bc4bdc031032d25d64aa8573140d259e1ed91e492c31acc1b0494b92d615cc54a48ef95e615cc4bb481d87c63b146b847ed868e43246a04745a30e095e4a58e0e802b005451580150fda1d1412b914d23111fb63a28257229a005412b8745144e451c4d28997064e220c8ab8a42877728cc4b0857112c9095e3a287ed002a1adc12b918b26ea289c7548a4311de220c1938996873b259c2b98a5284af1d143f680150d7e20947c8918b103a008412b89dd1fb2288212bc0150fda1d148c5881d00424ab42a881a10d7e20943cf8f91132e289c4ee8a21244a095c1a08fdf05360e7408583ba903b4ab48c580ab01ae3a2c40e825d04b64e4c01a481da3161afc41587171ff10eee09583bb13d51d1600a87448fdb00548cc453ba5d228d200ac0150a76283c35186bb104a3e4496489c48a771fb440e914d002a14ec2bb8afe8a77005429d897a903b005450786a30d7620947c893148fdb14ec00a91fe8f7b33d4177453b802a1a8c3f686bb104a20b47c887b30a763b8c507453b802a2b6429d80150fda1a8c35d88251f221ef49db86a30d7620943cf817d221e00542b88a7b031e2bda29dc7ed002a2bfc576853b262d1fb600a8a9c8e1f33d4630452584860fca158c12504864bd20f9ca8b0aea2a5a03dc039185d018603d8060821b16dc90a4015802a149408681f3056213664fa853d14090ac6754897483e7043429284d9241504362928015021a0ac4387914d03e51556532853d14e107ce35186bb104a3e44422882d0f66448419581f30aa91c3e15885250a6e1c3c35186bb10561c5c40e90528e1f44842bc8523a23e2b4a158c6a3021a1aec4128f91108a0494292882d0f661adc1588ee30a4648043874523a5921742158c6a3021a1aec4128f91108a049429280150d6e0ac4291470f8e1e4862291c6a30d7620943cf85230042174460a90b28a470fcc12186a30d7620ac3f686b70caa148c71e49758d461aec41587ed2672283247dc65b19a9224e922898891171adc312481d947e35dc7bc470f8d461aec2bdc82b0e2e3c22158d201041e0ac22aad2ff12e9149698b810c8a47468499c8ad68a43220c56b41278aea29aa00ac10d024e00541de8a050a7a27d426c850b24151366502853d13ea0ef429b820f0df616b428584c98b164dba1deca050a76282200ac6a30d7620947c886b7002a21147b5812506d6480435186bb104a3e44422882d0f664bfc4bb436ba2862aea093c10d0a4a13240938a0b24161a8c35d882b0e2e25542b98a070df6162c1b58989112249143588a0c86d7195c36c888b0d064b4a093c6a30b32049c35d88251f22211483884c70b321a8c35d882d0f6620943cf89770ae606bc579857b242e43d46e68a77076e0ebc58182951b4d049e35186bb104a3e4442283f3008e208c3ca833f06d620b43d988030f3e16cca6091370a464d041248f1b0af2049c2b981af0aaa14842bd92170e120ef43bc87d120064d145b0913089932074505881d0a4a043426c86a30d7620ac38b882510063d4c4fc84c90ae2283444c8a0689b3136438742b185624eda40ec5250d46043435d88251f22211409281a10a4620b43d9881d1dc61a8c35d882b0e2e3c244e0481d841e1a8c08686bb104a1e7c56a925b276e224c53b42b1838645fc15845258a4a42e429291710d46384a292c81d1416043440e86a30d7620b43d988251f22471c77180210a4920760d0810d0a461a8c35d8825100646ac7a9842f0e1f278447d89888a471a8c9a994c100961aec4128803226e16cc41187950f3e3e4419f884504923c6c1b5870f0a42148c83c46b99e12250a292c525132223ec4f345258d461aec4118795104a3e441f9852507724be2292d2c9130910461dc910f03464522086c10d08221a8c35d88251f22269429289a2877f1a6c837410d877e2a6408689e911be4b5228ec58b1df5043623986a30d76209435c89e90d4646b435d88250fe247c40258803226e16cc4118795067e09241b5881d1526448c0868521098e147235ccc0f13d110461df94c285630e5c15843bf877e104435c89e911be26944d1824b20ed269634d865520dd1ae635186b7196e4802208c3bf22121a8c35b9201134a104435c853d0fd51ae635191090d6e48044d286b9104a1fc47c892c4934b083c8ba88df256e269454c5201841e15248ce917f037944263518cb7824a32dc4f44aa38ca64a34a2e43bf952e09b435186b9104a20ac38b879f1f224e244f481a1241e211412180471ff2008490d8a5f212644ec1df810b025615bc4f5d09b0e7d26965459201150d1ef695a8a0e8e8b2904a3889dc8e1744244da4525a59227a2208c9eb134a4d0455140158d461aec4128f91108a0fcc02388230f2a0cfc1b588030b6644dc8d682490e8a207409385790ae6104438580150a4a1ef429e84328e8b011c35d8825100616cc89b91ad0492207408684110e8a466a98acb052613094c90752ff835e493a97cc6a3241e1c541438dbaa5eb45d4979cde5004e22a2977c6251db54bae24d86269133162c44c4ff785da3fdc17752e18d1a309296ac6a30d7220943f88e78a58b4b144d492c913e14b168f892b984a6093c4c34ff99ff23792955cad90aea2bfa90dca5f0536268a3bec7c90efd1c3e90d85558096)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1786200886b04761adc2f08655065e26d431282ed29ea51b476686930d160f248d18af107191dae3598c83061a514a2f0c86b080208ec8138a091905107635a922f0892107420c90ad1b62514430944018802036c11d4401847624a42db886b0d36100432a82e905de198c02c922f08923cc420e90ac880308ec43589290b6e355c35a85e10dfa0f4464191f504d210043b58cc7251e178c2fd8f6728120e0c999941b02aa340c4a24a2d86923f4a15ec6b512460af478e8f6501c628b26abc6b5068e0f248bb91a312462bc4a464c0fa55635dc56b49b58c4a402402c939e9253178435b89290a9e4bba4aac21524523baa494c23b071e24a244ac21b071e10022f4c2b7128d08a6326822888070f4435984028bc30e3c11dc23b233208ec8a388950bd2005438186b7114e17824a3c443087a35f2470c5b9216e357a2f4c23b077e46621fec4930c4908ee1fe823b0d3619547ad8014899319542f4423b8d6e31246ab91dd04750ff61fe91a9112a238400a84c90d461aec428882510460c747c887951f0a0edc6dd8287241d0ff626486a307fa45e435b889511c200542f0c5e10b1641ea07ccf2b12aa03e2470c6b711c2132435186bb104a3e4496489b50d461aec4128f91259215d44df48e19892355c1c3864d0d363cac1cb83351e4e3142264c947002a1324a6c91aa899346ac4a38015112a2384264907a92ab210c10a92271f9a47ec1838e9091c3225435b936f0bc3210c381906311c2436c52980171f0a059c1e99399115a3fbc66685e081f3085438183cf244e303c88c939901a603e489a83370d1e47ea4a3d1ab077f19341df4895a312255490586a3067e1aec4128f9122d61c0c44a857925ae229c4da489592aa45ac38186a30d7620947c8869b112a251a7c9cccd0cca1ac48dc836124653a7630b92a69c873e4c8d346039c86323c1468e9c847708ec312411f89762b742fa82ad006a3a1c2b69155023e180a8eecc4909260e1a445c88b1891258e0f380e492ab00548ee8c491aae08ea4a3c955128e4b244b151dd802a31241c384930d6e47fc00a4275a3ba09d455f50b78bf23cbc67e50878656220a798d3ad216e0b022f0c6250bc125a62bc89689e07194c8ab43a18742297a73ecf5d013e33a43778f31299d22ae2cf9086847f0bbc17386d5047e234241acc490c9a0cd456b88350d3e47740f988ab0c8937be95885b115a9090670482411d1121f67048e8881ab032406a833929b90f162df8def078a3c0a15fc2b9057d119e6d0865b1cf90ace047808b01920354a66406f8d22199443e806f0c4e336415c8467252a0acc36a8f2f27ad3efe2518fbe80df01bc148864aa4e719948a0525ba97619a218dc3e106353efe3f5846d14e1319e27b84f50de926ae400929918cd257619589aa847716e432686b10cca08ec4824255859a09544ae4f718a9e189475d4e7d9cfa4d12780c2b501c93a5e21f8aa298173dc407246e79d2e068434686eb0dce15b47768f01181606cc0db83051c3e34f40758fbe8cd319ac33480e4a2f326fc2ba89b493434c2c4d0507b9086085437e91e10a2214246d38ef71f0a1bd433583368677015c19d44678d62199408086f108ce41ea623c58f0d161bac7c280d322f2007c623423d847a2342912c6fd07a64f1a38cc6a3068a1c624d5c3251355486e87c80148477450467e8617281e08ea233c6650b7e119c27d8def2529384e2328e12a42f0cbc4ea5215897650142b586910dc22b728e6d1cd070d480628f9348a0c303648308532a3ff18946244835870e20d424c8c58a3e30c947c051eb87aa065a777c6fd01be03841ea8eeea1f31bec33294890202335415490f8a3d314346b55195a41213828abd0c90bc5450e6cf867095df2bbc584845915812a965528ac0a24313f4377511f8c92190c33591b0a21343c420d90a2a1f316441f242699e3a09a43784f6d8d161b6c32147378d1a4e94345906f0b16159c39b863904810ae615c8f6d01be038c33594069fd318dc7f450f38c8a191c2e284bea1a316549b650c9883e213284cc4fd1231421e2518a710fd52c4e350869f162541e64a385731379418634690f92805335e8878cd71e0d3fa6a1786f08eb3071c08781830eb2361241ec58b0c7624f441e92e095fb421c57e4cd7852a05f466b4f79961a03927a9cb270b3e134c2b34e01a6b6380278dd06109c13bfe0c78527097a15b2515cb0b145629f248bc5c5122e39d277dd4b905d12a965528b069cf72be42b9897c954b10c456d491191ee2442430c861154a18b273ac4b921a13926232841f2132183a709c4670b7e311a230c2e705de19442304dcd886226d2607c5ad020a13d428b4c0b9dfe303c74b4a7194e24e8a604cc09050e302a280c5011de9369e6dc91ea9aaf503c667914098cb319c23a8c6499e73d342fc8cfc996f191432380910c7931ae7f49195080d3166939927b18b20a2c71f4c2781d203bc67942c99c4a34241648e5096c32d846354c1599562c2a607c62b1e012d8673a84771cf52bfe5938aed9ae21962169c2d325a12b4e01d803900092aee07781fc94e3355c6134a658a6e11ec23c910d051a3922529c10521e528d685291b7244128ce170833694570a6c4e34a09861a19c24f5c15d23d1279e3598532930b4a1435d4949928e15e44da4945928a15e42b88948928b) (ReplayFast.packedGroup 6 0x1bc4258669092e46a4868868d1be9125e7e6942080df194437e8e0b0de100761e2806f003a125c1ea83cf0b1246a224bc6fd04fe0bb68ef8269a03a04fa00ec06f004e0f1437e9063003a196436c8687109609a41e986ed0ace13f407282b904e9007601383c500de1adc332866b04d2187c00e83f105d90ae6a22890d02ce22b2134d0630dfa09fc8ef813e80df09a48d48027078a09a403786590ba203e637e827f0de24074813868320de2492037c6b7004e0f1413480f90bd21bac2e883cf07aa1bf42cb902709f60ae4037849685731bf410684090c3e3fec15c45e9878a09a407c85d10dfa04042f442ed9ff6187c1768f99289117a67fd86b7004e187c01383c5238e08344fd82531c8a0fc415c45d1879e0f542c4c95501f6458c200801b270103e637e827f0de21bd480e90270d06165c07c8955188e41ba134c0270dfa09a432c86d90d060d8413a4497a372192c36b8fe885db187c1764269804e0f142c485d104d20f3c1db8497149a1aec4128f910f3e2894092820d038606f44fe817d22fe05cc4988537134117461e285890dfa09fc81391ce8b13418c37e88430b160d8408086f5254a1a3434786831ff60f4c2c48737026222b22ded16d1de9087610e80e48a431bf437a858f0b2237044754499855e373c64f43c5878a482a24bc9911112277a224c66519a9107642185891ef10f6659e8bbf051a2e5a1e2c02728e241c21d0c2af109e0ecc76884fd1df10df633d88111f224b5a1b6c32505a10d2ea38920a85db3feca7642bb849e094c4c4401d841a0074a2482b998b627f40b181c284ff0834203401da81e0a04a008ffb003a00bc20386d5196d09d68e38269a8e246aa120c319080d08ee1a89208804f009c2db80610cc60f6432a91a104761a6c35b824104d219548d085b70cc648bc7b3869b1f2646e420d8d17277a014c33286b50a9e241435a836d06fa0f12134d22f0d6a3fdc02c841d08923bec1748419013e0ce43a5827b0c25090601385b700c2198c32a91a11ece08ec35a869b068e439c02c880904820d1c35a85b70d36455a120cfc512510186120823b004e1ad42db806104ea0ae474e87d523421b5413f8269145a21ac8f188f6857309d401383d904761adc71e85370d6a1bec51f88df2432203c92286bb0d420a962b88ace84eb018411d802704821ad42db82751d3a185c3ea91a10daa09fc1348a2d10d60234045883f037e4b640af8eda84ff0d1c01094d723ae3f3213ac02700c208ec1ec82410d6a16dc13a85e30daa1afc415871704fe0ae444c82a485731afc4128f91057109fe1a38fc52596475c47e82ba84eb009c1ec823b04821ad42db869b1ece1afc4128f9104ea09fc15cd1ab262e268c9b38a5e84ff1afc35a86fb04fe0a9671892450e1509fe35f882b0e2e226213ac3471f8a4322120c061125208ea030c0270c9a4684624823b0d6a16dc679866510b20d1c1ed89b52309009e4a382b90caa222c13f83d90476125c03083d90482009c13f826d0656148495542419116110c21e83d904fe251c15c8655047652ec2dc8d4104ea476c64281411f6646a2013c94705721954445827f07b208ec24b802700c309d433185bd0d261a4432a838705661acc0308e09181e229c097814106960e341f0937b0dc60ba473e8338804f222c221843d04760f6424b82b90caa251c13f86bf0ba20acc6a086b304ea009c2de8e0902820e341f0937b05da0ba404f8338804f09fc8d4823b0d661a6c4458443087a0f6424b82b90caa251c13f86bf0ba20acc6a08499128a09d441687b3104a1e7c7a8887d04820a9414a8c5926ba0c7419c802705aa33a40df814d02fa0e341db83eb07411746221843d0d6620943cf86550d3652ec2dc8d410d2e09d48ed8e87190a44244fd8a6d02820a549379092892f251c15c888b0476535c1ed92cb0ed6110c03042b987b209fc15c8387092e24b215cc27f0572279c2e88497a5562b5c1928882857308ec359888b088610f413f89470d3652ec2dc8d410d2e125c30191090bd24b6c15c45e9a9760f6c2f446039f8a174485991ab15ae390c9b34497911616e41ec83351892125c326849904fe20d43014c0f8d363d449d2887c9117222c13f86b71c7a279e35f882b0e2e303a496d2ab15ae421c4d1427f995608ec13f853713ce1bec496865b24620f844738fcc925b4ac434f892c84ff0ff411d86bf10561c5c13f8cc69a071bec88386ee99571bec453823b07fa0f6413f8cab0d7e20ac38b8cc7a1aa35dc9584cab9956237c90c832711064ac213fc96123ca0f848834061814a04c4030427584ea09fa091c347031604bc0a08f1102450ff61c38c490d6e0ff2578c6b3068e294e1ed92311e160c4c1d74929925245aa4a3d16b0476251c49449b58c860a4437b4947a2d60e1c624823b1116125c359853320a5225640089ab18a921ae21e869b1a82202c642476b855635f44a385bb0cc50f6611d80db07b245aa24cc5e30932177a1ecc23b07a20f64435823b0ed6259c47391e08ed71c0c435823b0ed622524a2c663092e51b2494c96720a5225644a823a87b30f6435b8e3d0d3649a411d83d114a622521ecc23b01b60f622f0d06712a9100610a91e687b31004435823b0bc216dc494865506620cbc331912905da023c91782c1190647d41ec8e149253100411d91df1599)) (q (ReplayFast.packedGroup 6 0x172407c80a704c2101c18e81c3037e049488c923b025e20bc0109387203a1e6c30886bf10561c5c33a865b0dea1bc42b186b10c3e1b9c72748359c161bcc37881e7061a29ba417c6fd0c9e18f4705938515721bca35cc5891d01184670383bc87430e84949407ba2ea02ac16183e7034201ec313849f08e6126c30886b90cae32443bdcdd91bca08c489346b9991e20346964611967a20345a7407b80f63b6c7088ec11a5e05940e58c2f0072324a03dc16302ce387c7768d3d196a072c03d43d98812059c1ec40a78262029a2ffc0a1038647a471745e1897644022e5c4bb031215aa07cc0a3046603e4208c97f0692167c20840f98146210c2e5842f0ab2162c2c7859112aa028477b80e51f0a0c3426f80f88b97210c381864f20363c7c341893d0822163c2c8850f1dee19a407c455990860854381850f11b6141c6d344119086143c2838dfc84670074121823308221e341de44118d7e20947c8801d048610443f88d04882346ac119c0a30b9202a41a48537003a08548718265046608c489a85588693104419783488ab3090c2e486bf0ab220943f88f910b9618447ec81252732173c16f924d082215243f545cb941e45bc3289485141916260198e0c8823085442190a71f0a03649138ee8880319a4768434b8b1235f210ec4010bc21e6a0d3c23111a102a6130801c81470d2c10e80150bfe02a40d384110d461aeca3c83f30486028c417882b0e2e20943f8864f107a12ec35c91b9085a172c2bb89d688231a8c35d947907e6209441582430fe21c5c051882f0c9e12ec35c91b9085a172c4a641a7834e02a42ff86a3043a00541a586bb10ce20943cf877b106a1044a5e477b8d461aec412879f10ce20f4a618411298d069e2ff821d002a0d2c0d392a301520874a3c80150c5217fc1a581a7106a1664a5e86a30d76208c3ca88250f3e0ee41b38f070e32452438a8d8501e61dec3b18cd0906b08744a541a78d461aec412879f107a530c66b94c8815317fc351821d0d760d2c00a80a9034e25d44158717104a1fc4327883d097646e435c842d0b9615dc50e46b98976193c71793a701f619cc32d8d451c66191c2c98f00834f02a42ff86a3043a1aec4158717069600544a9897506061ae2054c21d0bfe00541a580a90d461aec412879f106a15cc4f189ed0772069c88748358d461aec412879f107a15dc4f28cd713dd02a62ff86a3043a00541a5895312a21aec1dc88251db21e7c4a18cd712b6486c41f40a38c9e0abc40480a90146115c0458d351bae53a46348669096a191a2ffd249043a0d2c00a883d2315162615b8dd6843b20d410e85890b66462c35190508b1342e410ec5ff06961c0c1e7833325ee08742ff83330b12211a10ec97f25be416c2c8858f0439211e2ff833312e917fe41a8847268617fc8c54847a17217fea3885fe8c5b0d0412992768bff1c0c1a5884b106a16cc31485ff0d7e25d4412858b1006143c46d8eef12321294259862d1b722d5241ad471141e20d485c48418dfa195c25d901b1c5e47cc3418685014619241548df4906b20d41a5483f92a2253c4ac895f12ae0d149004835907a25d22ffc50b09b10c0e25d85ff109e1a44181439d873a15dc2b78964905f16244ba481b84861e321b4cfa306d11b8e1a386e28e6f1bec39b476b8df63f34067873787c61acc33486ef2462163c82c46e3a27a3e3c23f460386c643e22f4c0ff0a2d1626a3c90788a43170c51644978b7e231a233c6d51ed9115e2e28e74882b20fc86743499086328a181c847108108e60f3823885731bec6c4423f869239620bfc1c7103501be6e6841480d325ec86f401d8dfa00741e88cc5078900761e2806f003a01a40bf83f107aa212c48691a882ff1bb41ea8cdb027d007603780690dda1ba41e783d307aa0edc00e8027078a1bf4447817f0cca19b46dc889b0422027c0e182e7047e06fc15c816702c60a54a07817d18b2316c35b8f6b216628ec233882f141d05fe03780690dda0f14374801d111e0f3c0bf845709ee37f20bfc3d302fe441a034c3c5003a01bc1e78069092e46bc2c484570a420c0a2c4c027078a007403783cf00d2125c1f883d50d6e187c5e791a912aa0b8c7954497878a0074447806f079e01a422b8db9092e148666691a8892f01bc7fd86b7004e187c1e2801d00d2223c1e784571b7246a42c7927d214d115e108809f037e070c089938080d301bc1e783d307aa007401383c50dfa1adc0bf8f51028e115c19891af00d2481c2c983039b7202348954069a35e0fc416181a10c3e3fec42580691c222f3c7228e6d1dc236f46e086d90606072427182d705c63a3c6978087008603ac8104457878a01bc1e783d3003a1bf444784570d62481c2c98db91bf6345404f86d717f2118222bc06f0d6e009c30f83c5003a223c1e9817f08ae36e42c98ef50d1a2c5222bc3cf0dfa0344108809f19d21024173937b02ce058c098803308e2113c7df417f8ca237ec7ad91f30d0637d2037c3c5003a1bf413f8331065e01bc290817f092e46a20bfc6fd0b12174465f866d0b2a295c0bf84568ba319c4a2984fd0a06452a2c4c6fd1ec2063c8a9819300060eca24bc6fd04fe0cbc4218497027d148637e83c504fe007419785890a4246a22c4c6fd0de21a3437a85950b264e9452b452190861482037c01d078a1bf413f832f0662) (q (ReplayFast.packedGroup 6 0x62c81d84411d063b540718ecd1bb105de10585bb041e035c0558959025e07040c68119207605dc220854e8b7723cc10780d704164bcc1a8c0ab0bb22d549c9903a8417082c100820f11e602ac0d084c70caa0b0c34d802d103e10fc2dd8e8b279e198c7af8e1d09e23edc83588d1191a11cc7548351054e376496590290e960e5c00a8b09070622944068d2b0bd634221c1cc95101a34c21a8c20f094a00c49a3814902be3d0c1a886b30dbe00546448b0912ca00545568a5d07722a121a8d20906a20f846b08382991b186c74148f38d362402427c2a70ce1191e32381251fbe1e2c7c88fcb0f5a23cc8494647815645d40e081ef191908e635992310dee1b540e18647047206fa3fec84f1b9e369228fc51f0ff90db6964824b0f221e1c1b64d5f89a2111a6abc0ef20fd35162ec84469a7f17ec18b91d29003200462c4d3d8a8e3ada696c58b0df61a1c341856906c21bcc0f283191ae1345e3138bce986f158c9ff48a1881e132c61b88a10131345627a90429a0b021c8624cf38ab64a1a66dc261132a2e6a50fd0e304bd27661a38d211599034e06981c2932b276450f82531329276650f89d899931adc74b8026998f1a6c37e906a998b11141c38ece87931abc380839107923e32365c6ad0d9532de13792c906464ec265ac243003932ae192826f27624b22651c3231859326600a92cd1b251ec63d8871725c5324634f8850991f17243f5437da3e20df49874c55864a30b23f9c2531bc21e143c787f325ae19fc64b4c47a4b2009a2cec59d206d30be8b2879092ff25fc92a4c2d8496306e9c5906526cd26a61958325135130666278e3b08f238fa607cccd07c63b140724b5584ba096c01a4ad395a601e258ec06b011213947dd49f1a57227c412589a8943b333c50e4b159382092c5054ad780f60052567cb1d04de296224cc05700b6006c8718c2d268e4fc46c843a18dfa0f3c1d08498957b162c2ac494d8bc212ec9e7894c9573452c29944578ca6374a181c69b060616e490882af1b8e115c6eb8d3522b653a4786928a94e31c0c8a74a6f957a3d62172d45f05ca3cb2536c5f9236d28ce07080cd01be437424d8a3294af03b491f49ab84a21efc29a84eb29de0f0244bd2db1e9d200644b880114ae0a1c4d585311835295e62a853118312006400828d05163652529c1df03c2405a526c32b13bf0c944d1489793be14c46cc8897183928ee2d093ef0ad128b68268a7084ab0c8c12a4a258c963d346b34a1d99ba332491049fb94ca277c23a8c7a93df038c81149eda412437a4f3d209097d279618583ae93c70c2c66e49df935638ea4ebcffb280233724adc4f712b5268607494950ecd263685291b70ddd25fe281904892f739942758e6a8d97185436549658cba16d49fb495f806202ac7458e4692b7450c9104959a72a00d412e8c9c92a712ec9364951a14a502c23684230acd253e3268f2a929b194c2dc83870976447a4a3c9350c5d09e613c8e86928b196c4a1c5b915b924f64458327255124b621f84451a8124a671e8f70922f187c720490d866a189c7204905885a38ba47bcd3f137d23ae129824f1319234678d8512897312e49e748c78a164af21e4c347079252dc7ed489b868e226452944699e9a11a4270463d8d6618f244cc34707b644f241ac08f01160baa3bdc6891e2518f61ed8c988563023c8c040d580f6005432780a30d6e1724158883501560354308850b0c4e53cc2d59175037e438c089863d237e1dea41ac07b0562142c2e486b70c4e20d419a83971d420cac46f488981d642ba41ac07b002a193c15888351af641ba41ac0a311120ac403d80150c9e1adc2e48847106a2f3c593488980f6222415886b70b92142c313935891130ac4051820f00f60cd42cc84c703421adc2e485490c4e167c1cb82611c223a8476f8e4501e607340fc875f0e520a346ae8c9319ea34ba435c2ad115120fe77f89168c2322a46f282a921b90ac6051861100f60ac444c88890d750ac6051861101561adc03d8397002a172441a8edb056238bc248854e906b02ac16184c70c4e126c239849f1a5a401c64742b18146184403d92ad260641dc1588d4e8c2321ac308807b0d7e20943cf80150146178441f8835131122663518a3a91173e9454a4889905a1ecc4128f9104da0ef47718a3a908f05b40b39174906b20ac38b8f0913d1178632788351e3e178241fd47900f6268c03d8015133a335c7f04835831e4852308d2a928f24c0a1ecc18b24c508ce2c993b281f30b14890407b814608cc07c86fd07b2195c48091f31c161a24202807b041a102632b91f30dfa382c4808689080a3dbc78a80ab22ea06fc0898409106a101a204d38115ba1bb48aa44058dfa0f3c95f91d725be3e2c378407b8dfa195c70591f307e239dc03d43f19bb2069c6f2407b8dfa195c70591f3120202ac35b85c922ea06fc09281130c2201ec9c083f1179e226c43e861e87e30fc43bd43d981460834051823301f210141e983d5079e172413088470dfa20fc36c8e0b10d60f640e180a123a23bda1ecc40902c60f6241fc0f90466193c435883e90fb164c336920690d728ec1de82bb07e5211e20286e7820a43fa202c6fd01f2028c1198407080a0284373883f28e20ef241fc82f28f2093c74a482fa8e22622373c6fd0c9e3dbc9d44405814608cc35b86fd080a) (ReplayFast.packedGroup 6 0xa547d442759f223e248d58fd90486009c13a42bd86a246a42a881f3031a3e2415e820b034200548cc86290d461aec41288230f3e1e541c4812707721c64783910f06ce1d648a44389831e31721a8c18d057a082c20b83510b062a7c1f68a4714220e2453e85e1031e457c3578b0a87db06341a882bd153e105c50883ed14fa0d0454f8583082e082c129832b24ee119c5854351887e063415e8417041602ac1a885e504861e341de86bf1e2e173a2f2c4170bca51c44f445e58416379418e859c86a3082c44593030f1a0d442ce443f831a0af420b85e501aa082c54f8a47087e291c54f8583082e082c2f0818f22be284459086af94d2049443b81ef108a090c7c88de50f5a3dca2f2c18d1602063415e86af0bca2a5a357c41704163f142f8d471260517960c682bd082e1794a3889e08bcb063415e8417041602ac2f893030f1a090c2f245f1831a0af420b9471041602ac1de86bf104a20ac3f887170b9e090c7fc45cf8b9e241475144178416047c5838a9915f6105c00a8a410bc229dc1c48a0a882f082c08f8b0715322bec2f88de5063a1abc35f8417105a0edc3d98ee51d6629dc0928c2b14151abe7b58b068be3082c08f85f1141516762ce8c448be3090c105811f160e2bec7e28a7706823dac73f45e59152110414a81251d6607047d887ac88833f7c3c58fcb068222a46f28295063a0e8c70b817d03de29a21f6cf890b06082c0c7915f1dca29a409283b703de0fb43d68f9104a60d6a21fca7d14220e261dc8646857b45e40c689a30712270432989c71312082c95485bb133a0af42208cff13861a7c35d88251f223f64121843e857b06349549179041616ec4e389a3071227044c4899d0682498473f8243057a10fe4e189c722f24734195888313890af634d86b1116616dc00a80d715460af4222892d0a423a221c4c82f138d063621f820b071245e42dd899d13460cac0c6899707723e0c7c389c30f5a3e444c49309241e270412186532821063621f833513460e244c4832b031a090c15d89c122f2194ca0889c329aa186c4a889bf0a7226ec4d784591d361b1c758418d8d5e0cac10591790b7626747ec87911f221c5c3d686f9031916ee2f08020887f22c421f446b8d5e4b1a233c0ab0c2238bc121842d28d510fe34c86f90196229c95591c70b6607cc195934f192e46aa1c8d3432355049e0938a74871346a445892a886a3090c757420ba172082c8c5916b25460cfc1a8917122664d0c4bc88b325850d468b5869b0ca61b64105918b22d64a8c37e86f9298617c419586a3002a25147c0420b872217c41c489790d3e1aec4158717104a119c8b590b9041623dc68e917101ae0d4420194c284170e4485c85f1041651c48b8420b872217c41c489790d3e45ac951869b1202530c195888304163e021c4c46708d6530c195843f1d420e2486e446b872217c423585bb22e111ae233916b01ae100a233c38f29860cac2f2843fa9860e442f892a322d61b048b8869b01ae1b1435986c91d5211ac21f84450bb224b47448e0f0a4208dc2338e3d0d42105c7c083b70cb625fc37b446b872242e4359916b01ae194c34d85f1254611ac2f192c30db623dc1be8c550cb653241a392cf19da3bc236dc69b04b6371c3f6810c8d9317c48b592a312f21894441844108d64b0a2f2d4c3072217c4951916b0d8245c434d865301ae1acc19586c50bbe532c222892d08823a2412d85e5219a0cd449446c58b7216dc961888312f11b061c885f10b7751c485c4391a2d61a642dd91710722350ca61832b0df21b6432b82bb04c20cd472043918b7645c434c916b0d821b141c8901b2172530c9618e7906564d3a360c6c11e722e3420188f7064a16ec8b8824f066a098471a46c18d3222bc8b545bb8d3245ac3298c228973194c357869916be3aa42db8445125a1a5c74485e52079119e4b8857715cd0e0e1258323102220641a1c7831f221ecc16892d706b63ff41a188cc86a345ac951889125c6082e4a292c2831b3e1c6788674830b1ab4364417798da000c98c412fa4b619c208fc69b1e26047c8ba8a690226063404688f30156068426382c30b9204bc0bb88a91bb209745aa8e091fea27bc205881f087e3a2c86e8185027e1e6c7db93cf232e184c959801504163b54239861b072e2c241c188a5184e49ac4068d28841723cc0bb8dd9115227bc08f8a69011a3fd412e9175022606140978e0916aa10fc9e780ab1d1604fc8cb8613103e142c6e2862482ef04bc08f917514d2044c0c6808d01561a6c0bb8b55087e3a2c9e79209075a3ae48c741779bca0c1c47990dc825f047c8ba8a690226023434d868d0d1e1a2c6e3812f193a198c360844102ed04be097811f22ea29a4089818d011a02ac5aa843f1d164f3c1058eb90f35082e08f917514d2044c0468b55103e1b04097868b1b8e1a3c346869b054e061c28281779a4e1892097c68f023e45d45348113011a23cc05588a91bb22d547fa8e8b21ba27943cd411f82ee047c097818d831a16e46e394bb16aa21ac01a418d887e12e208fc1771952257c05581c103b605dca5d85b91b8e1a6c80d8ca9023e4d1c8c781210d2e1b6c2338d11096a35e20bbc8b10416083c055835102ee05740e080d711e602ac32a92f3236a3c9c5aa818d18010d4610780d711e602ac32a815f03824bcc5aa8351031a)))) (q (q (ReplayFast.packedGroup 6 0xe404181031bee039c5d094271cca13b40c68e6908f21db438e92810f9a39840e681c7039239ac6ef8d9d18a2046407f8103019a032461c811b0702386c7a7856125b50636a138e6509da041472982f901fe318403280fb1a12020c0818df701ce12440c687350e52314406ec05f00724d2c2ec80dd04c60b0c04d84c71a8906360818df7020a03fc0668ba1039a072c0e381c91cd639846ef8d9d0eee45fc2b090a9029e0f6c8828ce9046a314206ec44b1ad6131c5fe8d5281af2d9436c4061841606341618061004203744f0818d01ae0cfc96b80d7031a084410582c300c2008406e8a5f064e0d7400a8a7d0f223e4438b87ad26990376030825501ba0a6c0f9425583e6063406b83b9150107ce12a80d700c206341938f492895018606b8061031a0b0c10582b70b7609b40f982bd13c107ce0c68061056e09d44a1826d0cb6131c0f9426d80c20adc0c688b301ae09b4655825484eb018415b88b301ae08440c68275068a0af41368a991d4e095213ac061056e22cc0c682c3041616ec06b835d04ea29dc06a8a7d0576278215bc0d70422063444582b724860ee45409302856f035c1ae806104160c8c2c180d515f60d0c15b9140868708440c682c30416035c03083230b0624f4351865b1f010ade15b93f1229e16e4a5d869b0c9e1cbc32184b5068634d41a580350dbe31a408a80a108290d0e24c8cc486471a6437c8fec857b0c9c1dc8fdd19ad035e06b89dd01ae082c030818d05864ab42dd8a2106820c8c651824b25ae29143c884bb0f0e22cc6f082bd052a3a9c8518a408647035c1088a26857b035c521426d84222a6a11ccf9b225a14aa0f9c323070619d206ec2111539035e030818d0586082c0f980dd0d3608e450886f91fda4c0c12a89e101ae0c9c1368a0d1dba283c2dc83428473037434d8061098e08440c6820b04721be47f682bd14be490c1c180d704da4c3c13a865b0cba250c1e44343929a250c2fa892d0cb633643d883eb076e11aa15ec18d07da4d9a14dcc55031909b630a84b884730184108818d153e160c21f8239161222cc6518b0a847306341258583087e084454f818d04163f643c88f910f0e1fd438b87ad064e3c1460892e31ffa0fac168829504722c2a06ec18d04da0a6c06e8583160e10fc12c8b2281bb1a6410580610df23fb415d8a7701ba06341088a99064e082c7ec83cd0f223e4458287870e2e1eb478282d125c63ff41f582950473024c32d81ef076e08e215dc6990416018437c8fed0422063412c916f0fee1e4c7ec948114bd0a6e508826d141609540c680dd290245ba136c26d141a28445058061031a0b0c10586990df224e49818255057627844598a4b141d09b61f8826c84eb082c030818d05862bf42dd8a7884db0184108818d0586082c54c8afb160616ec4598a7719462c120f9c18d03e609542bd83bd0d7d095610889e883e701842638211031a0b0c10581a1049607cc44585bb14be3f643c9882d04da1afa0f9c24b0646049c35d91a70cf64b5c3c887710f0e4da414982cd05a230a401c89a0824f0c8c1258825068620b2030c18d024e3e248d5824b04ea01848cc4127831a049c12591aa824f46ac0c6821103e646a41058275233209540938a811fb20edc3c88cdd0e2e196c9874255868e063c77283b5076e0a5412a4275831a08440f983232352082c964925d211a1e4409383b70f0e063c9ab83b280c308440f991a9031a0b0c10586b728f20e248e38825105a01847c887b304860d6c7ec8125202a049a108c071057a0634161839100f646648e3827500c103760c682c305762c52038c40904160d440c682c30b760af466380dd01b6212c03d8a7714822c1435183450536215437e887d244a1e7c4018071074616540be8c0a81bb1bf4663883f0c9e12ec10880dd1ede3c7c3218649264e000a204ccc704160d440c682c30b760af40c6841708ce2904a2b88251f22102450544679906196c58991f0882f0634a38824f24fe2832204c18d28e24d9c53b42bd8812284420491ab1bf2194c9fd84170812063450782bd1415105e20483510416063416191ab0b762782204c3510416063416184090d36105c21f87011bf241ac3268021024d10fe0c682c304163e242dd8a7c882f102434d818d198e1bf436c864d18aa4aaa204c3f1160e082c8e393fb160a0d440c682c30b76315453b4211842217fa1f8c18d1a3a2044192867687db0c9461743c984160634161802114f50d461a883c91bf2160a1e4d1a90be2331c57d4351a3520634105864f0ca6161c9608afb24860af6192824f0f1106361e482bd07da082c0c6835107e2195c204890123e6084410186850cd22b721a8c18d057a0fb447983510b0601ec57d43f1857a0fb432b818d0416240437e91f30d0e1a24341823321a210146e083f087db0d4415e818d138e0f2403d8cc713810f260c6839181b6082a1a8c351057a06343808699041641ac4e08fed133a4fec4e2898906820aec93b435191620af60c6917906a2466415e8701114e471c602839125550d4615e8701114e471c60292ab0792049c31691aa857b3e241c488251f220af409391ab196a3f6215ed1a90416528c03d9199238e009c13ac24307e646aa0c6c20b06a246a415e8fc506a2049c0c68351071209d441243899f121aec35f86a10a4615d457343678382) (ReplayFast.packedGroup 6 0x1d7c3908729211602646cb8e6d098e13cc7f242578236053c734411b8792367408d8257056b377c030859908f6422c3918763206605246fb411b8792367408881a10136078c0d98df70236399423a8365098e132c7338e1d029631846578e6b0ac61e6c98682b5256642c21b2c045076a095e0a58c60823706cc6fb808d079236740888045034201842cc809b17420d9426380990e5a1d8c0fc81cd039639ac73084ff22fe046c1c083d702624c942128bf904ad0d960d98df7011a01140d080610b32026c1b280990e4e1cb43da876303f2030c0e681cb1cd6398427f92231c522b147338d492a8d0d9626583651ccd0f2602281a100c216641e485310a5e399473583cd036637dc668875f0e52026426384cb2446399a1e6c045034201842cc83cd098e0264396876319a20fb62d28df6879b377c08781cf008a068426780990e4e1d4c0c185511e5e155c73343c980c214dc713804503420f343e2872d0792026473284c70996399c797855106ca377c0e7860886cb13cc0d0809b244606cc7358df7195e0d9428b43cd834201842cc8f550ec640bc6688ddf036637da1e4c40d08ea01142cc908108be116c9ee8e6b0bce030c2768e670b4a39bc6fb8d75058638b472982c7186239421dad08b01d2434a1d1c11129f90e4617880e48713140c07241398f7e094422d801102710e0e26e8d0909a2399c73684e508260e0c8418462870731840748039098e01743e08729013206840d28d8f1bbd05e6a6f817886cb1234630435189ea14621a5d4a70a850d1623c832c868711e4298832da072422a191c53115690af6a138e64857705746fb42b78cbe39ba151d1ed0d710a6e8658dde84eb043c0a58d9c84db06942a88bed1bbd098e6478434836305246ce40dd8e42422a064c1591b39026e0738ba1020a03ec08180ff1ca634246fb8c61010600e403280c91cde026c14680791c4a11cc13181f326960cb40d88e651b2e03742ec88e30e5239446af82f31cce139439a41b1819239bc0828e5301fe318407d8d0901364d2c01c80e700f211cc536409b819239bc07f81031bee03ec68481051ca6039c06880cf0e3a1c7c39087b50e5206c4239826304da354c13a8e6b0136509c7318e6d0bf224dc22886710816399c31484cb09ce12b204dc47318c2019401c80831b2e25ec02e928114ae39b47308e51013638946ae905d098e06840d28f672386377a04dcd450bb2131c5c282c3013509d663081f31cd200e42cf82551b2e01747368cd3098e357404d8e2505860b1c2ec8b851ca10956239823594da39b20f9c47b08f2398c73682a31cc906c60648e6f020637dc13187230ec61c7c394871d0ea603fc63081031bee03ec68481051ca6039c06781b11aa606b41b28d3303ee406471282c307d239448d882311cc20e648bd90691bbd06c60f98e690e3e1ca438e87bf019239bc07f8c6101f6342401c81031bee041472980e7019a08d412a8e650536131c0d882b70926398c8408e6b0576025c82e9019058609d215dc1a1034a377c0898838856f1c7c394872118c2019425191bb1e4a18fc728923f203225ec0d285631bbd06c60828e5301f6342407f8c61019239bc38f8729046a0a6c3918763020637dc26385130b3206c46b4429ba00e357416182c704eb38948008e5084ab07cc7a684210e3e1ca438e8775019239bc07f8c61020637dc07d8d09020a394c066848b0a1a46ec6ac86291ca20bcc80c82c7034206941508ddf073232840cb42359cce095411a8e6484ab07cc734871d0f7e032473780ff18c2019407d8d090106040c6fb81051ca613949ee92810a5a095211ace670e3e1ca40648e6f01fe318407d8d09020a394c9a582a3046a398a0f9c0c91cde03fc0818df701f6342408280e704c609b46a981f3091229b49aa426d8e461d8c38f8729035a42545fe4263839a072c12ace6b04231bb473041f39cca1c8c3b180c91cde03fc6308065020637dc07d8d09020a394c07381f309ca25ec733859f0dda1d6c7308ddf07d243620f9c71d01064a0473086ed1cd606364d5814f1b39032607f8c6101f6342401c80e7031a07cc6cb807903e6399427682111cd6041472982f901fe318403280fb1a12020c0818df701ce1c7406487cd038e377a0f9c1f31cd20844735818d1cc6041472980fb1a12034406684891eb21ddc7a6840b0aa2399c27484cb09561f5c3988235864a4452108c1031bee073407d8d0901fe318427781051ca60be40f98e69031a398c0328d6d0e4239b424d82111b2e3144aa28f4d1cce444c1618f9a8423422c63041f3831a398c0828e5305f203fc630806501f6342401c8083020637dc073847b0eda1c740f98e6b09de07343e641f381ce041407f80fb1a12040c6fb818d1cc6318401c847b0eda314439187630e3e1ca439080651ca603440678ba10192377c0d281c70322406404c809703ee30ec6b68e671ca2131c16183e91aa613b414891b12272398402d8e65074e190431c8b85084223fc41085dc81931c7c394871d031a398c0828e5305f203fc630806501f6342401c8083020637dc07380c925021f3473081c91b3a04640f984cb1cce158c9e9819f03424064105c3ab1ca107ce04d8099058e06848e18e508193033406780c909da13a47328e672446158c6b88f5c831b041472982f901fe318403280fb1a12)) (q (ReplayFast.packedGroup 6 0xb6438e87230ec60b940d081ad1a1202bc8d294991866007c2b18d97098239ac4d58d9d03c644148bf8e1d055e4aca172c4f1013614642cc859f03f2073473542d981de01746a9803b09e2026c03c84730a2d0b1e73281ef00ba354c6ef810b0346071c1638c61007603bc16c87610ebe1c843aa8079030609b46cb42d983de39941638c6101de01746a98ddf038e068c278809b03f2166428a84730ade432a163cddf09e2017404d849d24ca1454735818d1a1201340de80ae84eb01746a981a3021639a413a919b18c20aee0298e62856b01746a984c709aa2ff4684428581363874278805d1aa61d5c83482851ca61f0c1858d24850b01746a9810b038e1d5c0c185510136387414b8e6f01e606740fc8e6106220ad473482851cca10842448f5f232e16fc2364285838e021403584ed05090ad62cc84f10b36165c7354297861a0c64729819d1cc1014e20d8053092a2dda13ac05d1aa603bc9ea8c3b1cd6398c9ed8f251cca154423c90ca84db154479241b983de017429b8174834b549c732419d81e641020c8c4eb09e21664048805d1aa6026c0498041032237dc2d481db08aa39a4178852d033a02e40ec81d71cc23674188837518ae04647288e53058e069404b81a1032e0e640a88c6108f22b4c38e87750f7e42ac80141a59ca239a439587270f8e1dd48408e630836507c26886292282460ca7f8e24833b39a404184f10122026c0ce80e901da3184729813f0f861614731841b283e13448a09256833b14b4275806b1f764d443e3855121023c947314191810613ac035805d1aa6026c0e680eb035a41fc0fc82f10ec238747ce81e31b3a14d49be418d80ba354c020808309d601ac2cc810b03a606a40ae8e690b5237dc07590331aea41fc3af82c305e21d540c190690aa20e6414b8cb9208e39420aec05d1aa6042c275852d250e15447928e6302974204982919a819314b429a80c91cd105260b58c60821f45641e2405d80ba399427981491eb2043c419414980ba39940a1c48b1cd9046e2d28060822300fc3b6405d821e0444684805d0746367202ec14300c2046c734805d1cc611d4298850b156904460a1811b1cd20174731847500c2142c088814300c2142c02e8093023639a47318475031a138432987ea8287046c734805d1cc611d4087809b168634240ae8e670996050c6ce814b18c2064484583450e3a14b43da81491cd642fc6fb81eb04d9050e0ae8e6709ca026c0878b431a12017473184cb008a103408d8e6908ea01842cc8531216a40ac3e087c50aa21c4c7aa87b9086a40bc2a28ddf0146044c5f681430339057604d810f16863424229811b1cd201842cc818d1b3a14c40ae897b0b4a37dc0d28d231bbd069689f9032831b046c734805d1cc611d4087814b18c2422c38e87bf210239ac9e982b482bb043c08d8e6900ba398c23a80610b3214c485a87c51eaa1ee481785451bbe0f140898c2082230c8c6ce405da84e399408d8e691e4e318423c811b1e4e318408794991a12509c732805d1cd2422c38e8251026604440898d9d1bbe14c4817411b82ba063408d81a51cc6017420c8fd7277a194c23441a58372026c030816518c20634684803901d2020c032815d0b322e842d4859f09e637dc73581cd04ea399c273840f099606946ef808d05b22aec17287d70e620aec39e42e587ce399c08784ab0aa22fb40f28e6107d23e9c72942d981d200e40d28ddf011a132c0e6806501362e843af875d0e52472415dd11705e20c7c73680e51466394a0d2c1a5114109d691c815c8373026c030815d1742169c27984890e661b620c6c0610136043c5a192bb0cae2e84593415d82363994030810f02ca16a42cf8df71cd60574731814f0a96367429a83832239057603085a91bee167c735816518c203bc7328477007e01e40c6871c82371524030410f82ba398c08d8d09037237dc0db8ddf038e01840d0859901362e840878c61007e03bc0fc87610e4201e4239847b1b2e39a4279851709be2c9a087c11b1a1206dc6ef81a100c2026c0b28e6904ea13cc246814b1b3a145c08785991742135426f8e671e5a39ac2ad852f09ce4a1a13ac1651cd20574731811b1a1206dc6ef80611742399423a827509aa142c26f8e671e5a39ac2b5852d10ad09d60ae8e63081a0594734806b023634240dc8df7036e377c0e3808500aa0684030809b174202c415d8d0b05be47147968e251ca239ac025822521021f0413a87068577166404d8ba11ca603cc0fc87610f8e420473582e509ea145c24f944882bb046c68481b91bee06dc6ef81c700aa0684030942702ba05f67938c6082bb39942cc8ba101de07e43b087630e4205747128f97051a11e47298e6902f3342c593415d9fde13745d085f705b20b947298e5112f6430208dc17d1bbe05e46fb815d18c2046c731806117420aec7348491164e136c22385d50bb653b215dc08d01d206842cc809b284e399423c908b0e3e1c8c394876303f24f540e58e6b1cc213d47148ac30363394480c8e5282fb05e4049817d037d05e608d8e63034201840d98ddf0362073c2d285a91cd639a494187490eaa50dc2a8855b1e4a399a0aec11b1cc6026c0b28495029605740bc4257841e37da08dc11b01d203ac15d8c608237018408d8e6904ae36740b28045085a06842cc809b18c216a46fb8cd10ec2) (q (ReplayFast.packedGroup 6 0x40c4138417f82fa01dc734817f08f20af20bfc0ef00ba354c01d8e6b03da026c27a8c6d1ca21db438f872902fe34240d6809720320b0c3738e5282ff1c7c7d0871d0eea1c84077805d1aa600ec03281ed013613d46368e51076e00dc733808b1fde52645628d1515860b0c0d08e6f1a920bc472990551a0a0a848c1800f038e3eaa0aed09f1cc9052667a8d0880ef01dc73540b381d603bc3878d0880ef026c27a907d00a7126c7364037806e48e40598d0900ee37dc02e8d53035a014c7318049006e0b1c263817f18c2365c1da40b389aa01dc6fb803724720b1a03bc037013601dc68484f109aa074203bc053006e05ac03b84731e9a365a03bc05d006e014c6a980771bbe06a40b58c611cc601241da84c7063d01de041803700ba354c0aa8d9d021201dc73581d71b220bc41e48e6512f614d43a380e90291024e1e085350ea21f2485a4053806e0d942788491064500de0298d09006e01340ae80931cc6135c2439160812706440d0815d084213e40498ddf016639ac0e9805d1aa6042c0298d0923361cfc3a981830aa24a720c8c0531a1200dc026809b183d05760298d09006e013404d8c1f016639ac7348e65006e01746a980931bbe042c0d0814b057500de0598e6b0126377c0298d091cd2129404d8c61006e03c472984f109aa0f2419d8e6508f206440d0949b02b906462969499078a398c1a590808167014c68484d509f601746a980931bbe042c0298d091cd2026c1368e63032202cc05889fd0342007c630919b187612fc39f80b90aa2426a0c8c05d1aa609b4731804909f6024c6ef810b010a014c6848e6901360b0c0c8801f009a015c25f8d6318c238942a8862900ca11ec8658df7058a0bc41548e51044a0a7c3bc8709081a0f320c8c26d1cc613ec02e8d530126377c08580531a1239a404d80af0342466c39f8753032237dc13a84c30aa2060c05c81cf0e8206c20c8c05d1aa639a40498ddf0216466c3a1819103d606e213ac6290342377c02e809b174206f406582c50552394485e86e51cc109b604980531a12024402e809b23b2016420d9409225206f422782c503c219a468841f18b4a14620d8cd9d02a231820a2c6691281024e0298d09094a026c5d084f109aa024c735814503422fbc0578c3318c200dc00f80f101de13047298df70ca20ffc2d58d8a828b05142b2809b00a634240498e6b09aa39a40d8936d03b62fbca4c8df718c232bc73141b18136014c68480931cd6135427884a51c3a06c45f780af186645646308037003e0f1407884c112fa394c3288f7d239d06c60a2809b00a634240498e6b09aa13c47348091094a06d49528df7039a06c426081f118c203bc01b41f18c520bc402689fd006a0b0c15482210b8e394414f9291052d06c62cd840b083610847318e6508ea14b466141458136014c68480931cd613542788e69234a48d479784bf036a398c732840b1bee11d4660409389aa02442b181e7186e1e04018801f0b8a1e6c05886691d79014e02e8d53012601040a28df701d606b40298e6b0362377c0f88d9d1f4616643ad41f183864f4a0d8c1451bee014c735805d1aa606b4734810b038e06e40f581910e86466c13a8e630ebe3c943aa886e83231d8414241459cd2024402e8d5307ae318407481f11cca11e484581451bbe06a461d81b104da398a0a2c3d7094a06440a28e6a83e312941eb81911cd631840f881451bbd07c6210805d1aa606a40f8838087af549c15d8e651cd20f5c0a88d9d00ba354c0d283f19e6e39aa1ebc49f1cd90a6e0a88d9c834b4f8c7ab908080a712940c8805d1aa639a407581cd035a166c0fc80530ec2398c3e390810349064663080e9006f00dc733418d80ba354c0ee81e3053637da01bce6918c2026c27880370a3213c402e8d530076026c5d084c709aa13442698d091cc611ec03c83b50e3a06840d681a90f4609446fb8ddf27c611546c58d9d05e20f9c9e891051cc20e640ec83c2806f39a402e8d5318c200ec01b84c70a1613542688d091cc611ec1da9007035a47dc5438327206d00de630809b07ae00dc5a6935529da120419d8e651a1206440c68dde87af39a402e8d530076398c23d80790e3a1efc84083cd9cca0f2621095451cd90e8e02e8d53007613c42798e671cca11e42968383a07201e2164c2c31c4a0b2c729809305920c1c04d83368703024402e8d530082422c1da84c71e5e30dc2a881b11bbd0d962418f4c864713441638dc31bed06c602e8d530352042c38e871f0ea61ca40d88182863f01746a98ddf03523184074809b1cc630ec73484f103a316a428c41b180ba354c0d4809b03a607447358e6109f6320462b81b0844f01746a98d9d0392089c2638bfd03021c9c2cc87b50ade42fc7908e64844f36741138743056a01746a98109035a07bc16c919b1cc50b666ce805d284e05d473292651191089e15a805d1aa606b4075809b0e561d845fe8cd1098e132c2cc8e63092a089c9b088d8856b01746a993cd0e921ca42668bfc82ff131c26884d5056a398c684872b0e5a1ca404180eb1f3a1d8c0bf8ddf2a4e0b620bfc05d1aa6042c819856f02fd0b6616c81e70ac61dda172d3cd1b390b66732806b00ba354c04d8e6b12f60734064873526fa0bc46ce81e31c390b1e278809b058e318424e8516858f0b1c73284f100ba354c04d807501de) (ReplayFast.packedGroup 6 0x39841bc8e50817701dc03a82f100ba398c00381ef013602ec73284f3211e00b407280c702e102ee02e8d53009202ec03c871d05e200dc73384e7013644444d585e71b3a031c15b84f7025e1faa063c0371cce078c9fa818c818302ec02e8d5300ee398c02480371cce031c6ce80c118c2034c08c8e651b2e0e0a08cc2f1013613cc847846f005a435c7368e610bf20c1473740d380ba354c03b8e63009200dc733800709ce11cc03c871d0e461efc3dc90b51cca1224734859b0a81030601b8e6700ee398c2078007018211cc246849d1cca330473440c1818e36740698e5305e201dc731805d1aa603040858ddf011a078c4038e65156a11d40be40c1818e36740698e531e6a389406080bb00ee398c00381cd006e399c02e8d530136046472890e905fe08947308e6f24ea41b47268763011a022c2cc945503f104660638d9d01a6394c17880771cc6001c02e8d53011e046473783051cc207a44038e6502ea052c0bec1591cd105d602e8d53034206b47de8d08823300dc733800709ce01746a9813f1c9a078c2cc8ddf034633ca069c09b05ee0bcc17c8e611ca239bc047906c818f00dc73380771cc601746a98007279a031c63082b51a1233d402e8d53021200dc73384e708e612340498e64818f3d543918f9d0ec202ec178805d1aa601dc7318049000e073404d807500f2365c23984f30a3616640be81fc80ef001c0e6805d1aa601dc0638d9d01a64f347ce876102320bc405d817e8233001c0638d9d01a601746a9810902ea11cc01b8e6709ce07340448747188603bc72994e118c1034e29a82bc818f05d42398077006e399c00384e7039a02245d08f2718c2019407780c71bbe02340f18e6d023239a4a1380d31cca15442098e8d033e06446ab8b1d0b3215fc3e384630bce18943618fed0a250646046809b05e2039427b8e6f060a0bfc1058e60823303bc03280371cce001c27381cd0112026c2cd83a30722355a069d4271cca3c9c0638ddf03de034c01b8e6702ea3c9c63080ef00ca11cc03b800709ce07340448d570e6a16643e790bf098e144a069c11903c6023402e809b05e2039427b8e6f05f20c1417f8e531cc2394406991c2818f3184077805d1aa6019403b80371cce001c27381cd0112156c83a874d0ea6031c3ae82f102ff07dc0bec3e706424374729417580ee05d4734817d1bbe02340bf81e3032205646304191806e399c00384e7039a01746a9809b00ca00ec07780790e3a1c8c3df87b5032a1d8c17881f901ca13dc2798e6f1cca104c9ee94250afe1984257417f800e01746a98d9d02fe318401d80ef00f21c744d582bc82ff05d4734849103de00dc73382271a12137416c8ab482fb05d47348007006e399c02e8d530216156c865907518c21d5c7ce81591b3a0f0415e417580ee001c0e6805d1aa6166c0be815d8076030e3b68fd11ad101de02e8d53034206b4a4c8d08800f00dc7338e6b000e1394732807727b6398a03bce6b006e399c00384e51cca13a4737825500ba354c03b8c6100761db439187630e3e1c4c38e87750186138c04d840f0866131c26584a9094e3424865808b1bbe079c00180e5027e394414b8e530342460c8ac8e2480ef00dc733800709ca39942748e6f091a08d2007c05d03de05d2003c0071cde01dc734800f03e631840ae8f271cc505760038e6f00ee39a4007847308ea08d4732400f800e39bc0bf8e61039601dc7348e6b006e399c044805d1aa6026c0ae8c61007603bc3b681a90e3e1c8c17b90e90e521d8c7298003001e079c6848ddf05aa068c61d8fef1cc505760038e6f02fe398403b8e6b03de017404d819d037205748748191000506e603581b91cc90676735807703de017407580f31a12394c045813f032307ac0ba415d800e39bc0bf8e61039600dc73380890e6a1ca43e6875d0322003e0e5805d1aa606b4699819d03ee0b0c72983e71c59001e0bf8e61039600dc733808900ba354c18280071cc6003c684804101d605740be81a980ca071a0aec0071cc601dc7348e6b08e606a4630847902b906a60078d0900ba354c07580071cc605fc7308305039639ac01b8e6701124f6c732806b0e6a39b43948fb7059234ca007c0071cc639ac04d8ba1035211cc27a8fef09ba003a0d4c17f1cc20c140e580371cce022402e8d5303523184032803b01de071e7cf876c8353001c7318e6b01362e8427a8fef09ba1254007c7331e5a1452003c17f1cc20c140e580771cd200dc733808900ba354c0c18c61001e001c0358e65036234240d481b9891a233a0d8c4cb1199003e01b8e67011201dc734817f1cc2072c182818318c201746a9800f0352342407584cb293e1cd20d4c47319e9003e01b8e67011201dc734817f1cc2072c182818318c2003c07581919a122fc4736400f806e399c04481cb060a060c630840f00ba354c0248fbb0e6a44bc3a187bb1f8e1d7421984c7099634240268bef13fa0684161819d2336394c00791c520aa39420c1c06508f603bc7cf811082ff01dc0f7805d02f601746a9817f1cc639ac01b8e670136060c7378bf3158a342404684cb119a042c6ef418380ba354c0bf8e63009239ac0f6809b09ea31b472881ef006e399c17f8183158602340458ddf0376227c6848837099620a20c1c0371cce39443158e630136394c736849f1f6e38948c1877f0fae))))) (q (q (q (ReplayFast.packedGroup 6 0xc0aa8e65000e37dc00181dd006e002c90e917f0ada39a42968e6b000e3d146fb400b800e37dc0058e651cd214b4735800f18c211e40209333008e342404583e11755011e0038df7006e399c732841309ca026c84584f51e8a1c7464085510dda1ed46a484ae80833994734852d1cd6002c630847900ba354c01d81a10136010468483b509ea40b2020c0071bee3994734852d1cd600dc0da856d1e89003e00382568017001c6fb8151000739940038df71b3a003c001853102d639a2001c00f001601746a98d9d021200dc7338e650826139403580071bee022402687490f9e1ca485f84ad0aa218a40018e6b0ab6377c02381a1036a3424020809901da02743838e530586088414c92e71ca1011e0038df703b6075c02e8d53021200dc73384e50112066c0b58e69034a398c7368f332932064472991cb1a11000e73280371cce3674005804d0e921f3c85f85510e9e1e9c3948755000e37dc04d81e1008e000c728805300ee1bb4730808d1bbe06648e0801b0062375a046c2fd07ce073c1cd83c280a7068404680531bbd02360d080071bee01746a9808d036a35fc6848e53008203b404c4053800e37dc0f0809b0006394402e8d53021242ec10840479cca00dc733841309ca3674005805308c601343a487cf095a42fc3a787a727ba11cc007809b1cde3524330904b1c4a011c2ab8dde80ef001c6878df6808f01ac01b8e67011201746a981090826011c3838221000e37dc0f084e50f9e12b431490bf0aa201dc73081d50126343c02e8d53008e3e8439480071bee06840da81291a12091c04e409387ce0f0c1cc820d033501de1d5937a809b00dc7338e651b3a002c02993dd08e6104c272800f00ba354c084806b000e37dc044809b174252cc1e0902f29260d747358ddf1cc2412c7128047009a12b43e8870904420894728881722fa0c441d5917b07ea0fdc375846105ba1b62026c09b011a2b140038df7006e2e84314804c80a701746a98109006e399c20984e5000e37dc04d8ba10f821f143e78f55095a52cc1e0902f292618a41ae8e6b1bbe39840468ac5009b352440b917d07560fdc375823c801f367473280371cce01746a98c610076003c029804d27b9014e007805d1aa6318401d800b1b3a042401b8e671cca104c272806b000e37dc044847308f239a4736837f1cde014c73581d7078242243a4875104421f3c3e484ad08c618a46a486610e8e03c40748e531a120b549734053800e3cdc6fb400f80a631840058d9d1cca001c6fb85350a6239ac734800f08e63cda007ce65000e37dc01b8e671e8a003c2a884dd217e342406e87d080a701746a98c610076002c6ce8109006e399c732841309ca001c6fb8e631b2e024c0298e6b0a6239a47a28551217e1f443dd84350b9239b424d87ea801f001c6fb85a101360d42005c05d1aa6367408480371cce399427280071bee026c263800b1cc6132c684800f1b2e024c73584f503e1014e02490b5009b1f143e48f550e4a36fc9be400f80ba354c08480371cce13940038df7009a2fbc07b816b0342377c73481cf08ea14c48cd81390e7d002e6ce84c71cca001c6fb809b001634240078c61092a01dc73581d700a501de2d2936080a7001c6fb800f18c205ac7348531092a01746a980371cce1394035809b26fa3e747368f331ca6145c6b684f71cdd003e01b8e67001e0d0c734400f800e014c6fb400b9b3a131c01b8e671cca13940038df700ba354c5d09499036a377c0e7800b1ca63c9c630803b01e2003c7348053892243b2007c4790a6201e409c871c8017526402c8d0b21c9001e00381cd006e399c02e8d5300ee398c024800b001e014c239849d0912318473280ef00f21c8458e40ad89be1ccc8b1405380ba354c03b8e630092001c01b8e6700a6377c08581a30ab602ec0954053801e01dc7318007039a00dc733805d1aa62e8402985990182342405680ef01e63184729804d02f102b6029800f015a36740ac80b28183132c0c040b38b32002c02e8d5300ee398c02480371cce001c27381cd0afa022463080651aae3eec0d087211d1a01e42b38d970a4e423a056c00f00a6169c2cc800b00ba354c03b8e63009200dc733800709ce0734044809b174204247d181b10e8e068468485351cca423c00f80af1e2602b2029c00f001600dc73380771cc6103c02e8d530092001c27381cd0112026c289851b098e13cc732806b01663eec7ce87bb0866365c0ac80c905c9003e73480771cc600dc733805d1aa6001c0608ddf0112139c0e6800b0306318400780530aa23a3473681ef17e2070a029c0371cce022403b8e63000e139c0e6800b1cd2060c630859b018e1f6c069847300a61502069ce69018e1f6c02e8d53006e399c00380771cc603046ef84e70b36103c04d800f01a616042a087e708ea1f3c73284ab023313cc81840d383c615f401b8ba10a5a45fc73284f3211e11bc21191870ace1ce2063c0371cce022403b8e63000e139c0e6800b03063184207809b0f7e1ed43f290810956160473284c700a646ca060c10b0346156c8cd80bb97ae41d2005c007013603040058c6100a602eca218e64817703240034053891a1274732852d1cd1002e06080070016050c732852d00a639a2005c07500ee00dc04d8ba10176365c73684f308de17e47f285fd1cde002c665830505fe) (ReplayFast.packedGroup 6 0xf5477b83d3115a041400b409b81ce162c8fa83330df6038c06880e109e2141c63384f701362462073c58b06661bec07480e701e6159c278858b0df60ccc07480e701e6159c5a2810b01ee032c341804906c237d431f833101f63f0a073c0e90b1647d41998b450692062407383d3021e22b46e0801782ce005a087c8dd23a1042e696890081ef162c37d833301d203cc2b384c10062065c9f780cd11b6369a079c68d0a5247ac37940e98b161beca01856b0b7a1a1c2938f1509fa032c26040e78df63e146338dc081bb094c58d40d389fe1402064c6150309031e2a38060818b503c40a82e88183256c910406980d243da05ec02b0032223c12f40bba706177a05cc5b5128e17b2059cf9b201a312a058c3cb075d02b636c8689075d029e32686d8813b06fc61a80fb0159026e21d821d01331a3420e40538dfa1a6c332922502021ac40294093a33e009a046c6530d36047c2dd8f2b002a0d1c5478ee480ef19347c9905e80ab09bc00140538b6e1934939885924be3364a1a91b122064952026c0ab06ce22a2023c69f130a17ba009c65d06561f8a008c013009a011c008832510a219e499085cc809b004c00880470f1a2622009c9f10656013400882530025013602386a110a1004e127898a8023011c13083351352014c30f86270bce0044009839706ba2c546f8815f02a605a46a68d99189e013435086bb105a1ecc1f78a98809b042401d847329663d543918079017202f409d848b1c75004e4d4833501250046029862708e6187c2f3804d1352011c130833500ee0234049839700aa313c04d876d0e3a1c7c3b28713002236641b9814d06e2388c6a68e37060209cc00993ed01310046239876d0e3e1c4c38e825126d6540c0088e3b090a10dc71c409b807e02662498e3880ab27c41268473012607bc2f3853700aa05cc1b9837101321db4144871f1aa21c4c249848b1caa4fa472b4099981a317c63c8223060209cc3b3871308e6124c2458c7b27d231f202ac09901ce03ac07781f517ee157c02a850b016102662398093029a179c04c809b013a30746438c7d0bf6540c2988c5f0e9e1d4411187110f920314139409d8eda0a2438e8251013a17ec75a95031b6902766cd95031cad026e2fc8601190e0a2472f409988e6024c0a685e7013230740e4813d091631f204cc14d08e6179c3b6871d04a2124c04d848b0131026e2769503222236aa04cc76d0e3e1c4c38e82511d4a36b478c936a8127098458a8e34811b07bc29b826106ba1a8c1cb86bb1c6a05ec41589f1024a1c5c4338f09132101de029849f0c4d014e4d4833504c22c54720404d93523114023c33504c225744ca890d122e0184023895d066a38d41cb804d10e640fa026c95d009a27cc68e88110ced01365088d1d1241011e4ae8261132a0cd44868e3500c20e5c48b893f207d001e02984e1000e158c0df400780a606fc95284e1096e001c02993a7008e0684263818f0312159407282f100ee01240268ead11a21b4c0e18e81011a00541f086f7062e3c3c05380351a824bb41c293730c3e4112046c33512ba02341f086f7062e3c3c05380351a824bb44ca8916811b0e5c71a89951d5232749f3849f18a101de19a86b10d6611c400a8397028e257474c8d1b1b52381474f8e9b260e020c0758045039213ac7e0400780a64e9c023811f01564f3c4588a691c5e12dc0c781890ac637fc07290e304ca08c41178dd9061a0c2c37b86b10d6611c430f8015072e39b40038b0880a74e9c029868d00c201c60248bd480a7014c70586fb00c1014e86893a701ca0124030404d997a0f8437940498b160d8418c8c24808f083437e804d274e011c0248f1f04661b646fc8cc700a6101c77b850d01fe019e3138b4100bb2e6c02bc28d1785014e9d386fd1c16041437e83371b7237aa026c64f157a01c2024c6fd1152379432b93cf1bf63c5418390d11c39011e66386fd04c202ac32b93cf10823c543bd8e0b096643442028dc1034e0baa020c6fd191500de707922a801f022c04791df04ee21ca005c00b000f4fcc7704003800e050c0014007806e01040078e63001631840038df7013611ec80f8e68806f01040058c61000e37dc5d0803721160e2c6844037806e399c023800f1cc6103c02e8d530016318401d871f0e26098a023c00301360462020c4f30005003ea1380028017001c6fb816b1e4e001c6fb829b1cd2398c001848d0136412c712814900ba354c0848067006e399c2078049000e37dc044800f0e0e1d24005400f806e399c20784cb00ba354c0248041087204240038df7049204b4007873e808301746a980071bee1edc007c25100174f8c1f84003800e37dc0018151000e37dc0018e6518c2002c23c81551cd1002e02e8d530076003c0d0800b006e399c732841300d6001c6fb808917420cb49ee8cbb1a121f247d081b50e4a377c63b810b01e21c1c0948e53048a439471280571a15003e00580071bee000c01b8e671cca104c02e8d53013605446308155007639a41a284791a124f7465d94990f8a1c4c73187b925e2131c08785428017001c6fb800303ba399401b809b0016003c734852d1cd6010410f84f51e8a3ce44888db9008e050431e93332835011e0038df703ba00dc90e917f0ad90106732800f1cd214b4735800707d9003e0038df702aa000a005c0071bee)) (q (ReplayFast.packedGroup 6 0x226a038c6bb104a20ac3c1871700a73c141ab92e280831994358804100a501a621e8cfe80930a1c02340318b7217d4118895304ce403c717402f93de431a011c32504963f9c96b40178862094c94b930880173e449844007800e002c28e866f0b161bec65f8b45002e500c0f28d70802f1a1c003800b0a3a19bc2c586fb197e2d146b881e50f5615aa003c023000e24742c586fb001632fc51f851d0cde040466686b1002e2d14497896703ca039465e90fb2a9216a407b4023800e002c3588b45199a01c4011802f09aa070a017c00b000e1474337858b0df6040465f8ccd168a24bc0f288ac8047002c2c5851d0cde2d1437d8cbf0ad607940038ccd1159001e005851d0cde162c37d8cbf147e33343588017168a516c01780070ad6159c0f280e5020a00c46568cbd02ce053c0988022806304cca7d8c21009e059c95385fb18a1001e005802f0b6e1a6c2c5945b0df60404358800721ea374426989ec800f162c37d800b020228fca0f8549285a00bc34d891d199a1ac401889ed0ca6143c00340318016147400b8a3f005e1bec4538e2d0b1615247a6816702ca16dc34d8cbf0d621a5401883770db2183c2eb8c50805f00bc2c5945b0016147433786fb020232fc51f8ccd0d62005c5a280490ad6159c0f2917d0d0e039465e813f01f6063c61082e715fd0126005858b0df6040401786b100621a1c34a87ab13d900c6005851d0cde162c37d8101197e1ac400b8b452806079465e8d710fde03ca017c91d00161474337858b0df6040465f8a3f0d62005c5a283e32186303c6b880fb13aa436c4b38167029e04c401185671e9a437c01982c1131e437c0198377002235bc4f6402384f23102005c0230016152c06c402381f2002c03480d90b16152401180df284219c42e580e880472d1407c800b01b200c403480170b16043c017868d0d661ba42b3940322fe15243128022805f2d14005803100d2005c2c586fb0de6012407280ff005e0f9487d8147212d00be5a280690092039407d80e70b161bec08580f9027e430c48c8c310c6a3f0c37d8017005e1b62087c069021d042e034810b021f1a2c31d80e6821703e42c58b450062002c95280d90a9201a400b810b23ca30940a3868d0ace18942a48023872e129432d86fb02e203fc33487d322e62d3400a94cb0fd6521c011410b81f22d140188069063222b207cc00b0b161bec37a801706c21a34a0181e501f21ea42c5868d0d06036437d8f53240903e62c592210062002c37d86f512c2005c1b0868d280607948bf856707ba387407bc0ff212d01a62c584f109ee230a018c00b01b2152c01880f900d2002c07b883d0b16516c06c86fb0a9244746109421070e0f1448c861d154a18d45ec86d8806303dc07c866b00d2002c41e8b83002e43d406c8b450df6064c09f89d52526042c343868d2792152c08b8030821703dc31d806921ea042c34c86ab0d2d042e37d80f901ee162c2b3863500d220f45c18b45032604fc94980170c76516c6e8801081f3162c00b80f70c761bec910896106c21bd4346940322fa45040ff801081ef002c06c80f70a0e039c34686831ea503de03480f706c213dc07340f78b161a342b380f39066437a073c0490ce20d82034c00b01b2005c2c586fb00d21a3434186ab1d0a159c2788f531c16039c2a480f30572145a079c58b0d1a159c27886fb0dd250f42e840e7802e1bec32680cb002101a600580d902ca162c5a2804906c201a42b38b0d13aa35c46818451097a18d48378f7d0d3618749de87eb01372d0404ccbdf08ee2f62034c3610092162c37d86f3002e2d14343806903ca06dc0c786d9027e32f4681864d0c6e3f0c366801080d31a1c1b080490b1615ac681863520dd00c61c3801080172d142c586fb001600c410981b3280615ac346804901f201c2018c58b0016516c00b86fb006201a48c690610d1a28ea034c58b0df601a43468567280636441ee86f51862327a034c00b02c214ca005c00b006347944b0858b0df6430c1f18b45041e42647ff402f8d360042005c02f002e2d142c586fb0016405c61286f50d1a196c2b39403094a45fc0ed82190cd21f4c0188015161201a430f948680d3291452d93f68063405c1cb4023961229145288023126a2182005c219168a38ac0ef801706c21a34a01917d00d2038c18a83dd06c21a34a01917f0b16159ca05868b244200bc00b820f27de00c404c8169002207fc00a84c11612142c30e800a80d3162c1b0868d1c3a159a017c58b005e16a455c402f802e162c37d802f24420d8437a868d0d16500c8bf917d228201a404cc397182501a610781df1b22507c1ee93ef00d2006c84894ca805f13f401786710432082492d402f89fa012434694030b16367c335868b063230c437d802f098200c464f820f27dd00be285941f1e51005e10d809b01ce162c8fa83330df6036400b80990a3a16f437a83d51dee0f4c0cb850f0a22041407f802f00d245ec8a080f68133005c04d83330b161bec07980cd0a1e02640808069125d026607985110b16143c86d80170666033448c80cf01b2026c33886350132152c3ff40998b1603cc067851101fe026406c80e723ea03de2a5861d0506098462d40f38132026c37d8ef7080d03a641e86708133039c17640178b161bec00b8f85184a1bd418681050131005e06c809b168a) (q (ReplayFast.packedGroup 6 0x8b418083c70ed209ca061c17d247902fe05e8c5a8173296465589d2816f115c01340ad8dfa489443e80e481132bcc044947115f1022657982530112039c51e833f00c24bec93c8af4811302240738a3c8113018455b869915e61bfc19f825324ee005c57b901b15a1021e27a896281070f3c37a813f244d02061e786fd07420abc64f8ed1013e0ecc0f38668800300040448083015a1eb441286bb0d3e241c04083eb076e02162248060810302241938001015a209435d86a1010221a400080ad104a02e435d86a10106021404388991172247c0618884810302dc041864d0d360004056882501721aec34f89070b7e1a74040927323720ab405f8617047e3aa405d86670216279a05fc001015a209435d88e901060004056882501121aec34f89070cca1eb405f8cd5076e3e1a05fc001015a209435f853f0d761a8448d40b7800202b441280b70d7502e6056882501bd02b605c8083017e226405680df8002060c35d40b78d4221a2056c79f0106020405b80b911ca02b445a815d01be240a0aec0b711ca02e441687b310fe000440d80830002022405f86e301a902e60ae8862816f0184003857111f1020e4848083000244dc4028827016d020e0c8869b0312241c05c88250f0600040448083010e45146c9887110da41bc49985770aea214c08f88ec832306244838001010e364c49d418d8b6e1a6c35980e30cde09ec90692950c2e332a0c4c0b9104a0624000808907ce00541ed80be831302e44128909100618c40c2c65b19aa01820c1c1850001022600081830112061635186a11145022600080890d75060e0008089118a02dca3786bb0d3e241a061c2531be502b6652887e811320943cf88c50002030c03d81830112132437e82c310da24ec4468ca5117e0f3c15780ac8113200c04480870c664bf4318867d0cfe241c32d87e10f3e021404480870dfa1ac490386f10afa0edc1e7855d074a04cc45d418390c620940aec7830106021c19282ce818723144ec8825017f21fc3cf8ca5116902e600080b782521afa000c133000221242b988f88003243c00080608013456c157834f07660f7c0a240018d32068405b8009017e021404480870b321bfc0008f131efa030c16e81831bc606dc0da8d5b1c06062405c847302ba07e463a8761092a1d0c8cd8e928307505434c86ff1e26044a061c6990dfe505478980c319ca1b3c0c1930d0d9d044e003930081871bfc08980811d6e020c04480c31efa0b6c68082d71a3e1bfc1fd81e7010602241438d0d041e293c839828d01fe2ffa061d4151efa0b6c16b80850106030c67381bf19c206146d8828719c5062637f8112830b084c10282a71c39030ea0a86990dfe3c4c061818f2619030ea0a80c30307158c69d41138a8e060a061ceb91fd61e6a000c185000102e637f81b5149e2172000cf7d017206240c685110a8e4bec37f8599034216b48f38191036e000424f81631e75000623980010ac630dc21480330522044c04180870e764c4432686391ef64abc5fa8cfb05020a246834001800202fc044808319ee030c5ff41918a8e14448f381c313fa458c00d86ff0b5a079c7e78172831b02042d28d3c8313142c05cc87f0a961bfc34c8189017206344728939120506360428083098e15c422388631206234c47c82590862063c6ed8cb319d502e67be86ff229e19340648907031a001c05c418d8106021c42f88c111da45148ae92fc8173021c2b888d7122a249c22c86a50cba02e20c4c599034202dc00080850d9a22d465283410f421e3c3cc889d118a23d435483b90f3a0da4422418581e6243a0c1d4150d32371478988d31212240c4729137086240920c0c6b7002105fe2e4801082fb4044177417b806a34d4a3b41798c8a464c3244175987e2dca0b8c203080d05965ae86d882ab07841c44151a81e31bc17440f3872a03ca02cc447089a01646e4414f96c2319423d84791ce503ce3808061043603ca0a4cac5080d04a60308007024701840a7814902a20d344078af70d76083c412882b1f221c5c0aa850b101e14dc4738ad5004e4dbc34d82431fb20d5419e8a731aee048c95890e30e8a1ad430b81290a5505562858ad5004e451c292936e82a305240aa857100c2059456a802702a21a6c12186a113f20fcc35d8a31104a3e444018fd906aa29ac33f8dcb20dd05960a4806102c245341b541618a1601820aac57100c21adc0aa8c148293018435b8149182a2bdc2b881558a162b620a4c14928e24dba0a8c2a515c905262e480610292054429e850b0fd5054650294791375052656b86b300c20f8c37d814f0a6e3c4c0a4842d235a1a84a5541498df61dec055865720764f3c9d3850f096237540bb81490b4a484a0a7c133249604cc030853d029e15e42b9896d0a162b420a7c9730ae225b4285896e80e701cc6a58c0882970c344f1414998d20eba0a1c28718a504f63569166827731c46a3930e82731e3c41391fd06a904ce003806082631a1c92a408d8bc20232058cd21016103e607080f8822311ec088412d8b863ed2095c69b1e0504a62e08e488233337c8e041178d1a26d2087d3a70a0904360b189ea82171a6c086410191c2174a07cc0e323a103de32b8653002103ce368854b0d9a16b4700849f21223f2400d8d7281d30e542a58e2681cf1b3403040df823e0c0a06cc6f90d56) (ReplayFast.packedGroup 6 0x1a44538f87130d02ee05e810b199a1afc09486650fd20f8c76280e50a1e042c35f8129017a112466680070d7602ec350869d15d2199434d8cfd02020ddc4f3410b8d761a7c3508aea817b1aec34f86a115d602ec35f8f6b0d7e04a433286b70c9a38f4944942719fd02ee2e486bf02521aec34f86a10d6e51c450a80bb0d761a8435f8129110e0ef439b83e3000e0d34059857312ad02eea378363002102d612e8dc7004d01e61f783eb05a2072c444407584860df409c865b0f0a01e2034c6b300c21bec03486bf248a27a2034c061000e048c26c88810ed500060008c42806f000438240258a220182007c6171d5216dc34d86b5021600dc096939700d2009403a8e9d0faa51b421e8923001e32146a0880b016a4dfc4e3402580d2185c2db8037272e3b4c012810b1d5211cc2f38137192613dc05d92dd1dae50943e48725017a022c8458d2e817b185c01b8ed308e6179c01284f700d23aa408580bb25ba3b5ca1287c51eaa110c21e85b7025a1a6c64281151c1d02ee2db9397282e0dec7b48ea1017a100c4ae4069806e185c0348c48806f16dc01b864d11fd00de30b810b004a3aa48508ed70c0e185c75485b7091212342408f41254e505c764945f1a5e132c9aa88f104d1009608586171d5216dc35a860b180e009413d8037214212242408f41254e505c1bd945f1246344c60b89da806f11942db86170c163aa434d864d297633f405d80371d0e3cba085c1510216196c0ae8dae822b0d74083811d024236f47d68de680d3185c2db9397026e324c13d812d1d5211cc34d86b50c9a52ec82f8667017601a411f8037190a3a240908115097e05e46f38d6524da403c1618efd1a5d057630b85b7272e02dc09b827b1da604b475484730d361ad41ae85370252128c32694bb087a110c11f8037190a3a24083811d024232e46de8de724063b5a085c6170215054630b8c07021712242408edb20be04a203cc0792281037e2d38b27210a464206ecec922a23b4a05cc58f02ed0226626815080eb1b2c36a9410804707940f390168027022407986f90d5600ec239854b0d9a4a840648a3513ae02e400980dd0216037c01d9271139e286419f824b004601d488685d91831037e3668a3c81bb1be445340138076284c5508a49161e32dc195826f002627247c18e5b1cae2c4453f847508fe176472a40b981e63fd48f7813f1bd902260448a0680830f3c37e88a7017100ee01d8041018f2694030404180820574a388af28167033c0688d38812b15241a44081879e02043fe4041818e0102026c04d0e363aca038c0c70076057458f807116360254555832b17f64d0c73c865d0fee1ecc3b98793249e3e1c0e580de812b031c0ae80dd00e3195434d8e7b20de047c50b403b818e00ec020c0411595014e3868f048083231c030403b808200ec0ae8053018e042c038824b02720fcc3c28a2f259a0b32038c011021601c40138f9b012a0d341cf859d1519025601382430d7620943c182cd052a43c4965801480e3092c75484c707e61f6435d8071104a28a43c192cb00f30a5475f4071824e1aea01dc04100a60e640ae89b1134e01c44e6810b012a3aa44e7869f234e220c38a8825105620b44e88f910ee21ecc049924f0486072c1f987df06b60a4c180803b01de0f1c3d28078812b26dc013857504860e7c4e583f30e2a3e0437d8c73133101c602080c702fd014e063815d012a00440298071004e024c0858ea90166274444189ce8167092c0c1818880e3014c4e98a8315560c9c1258c1b163e16e422b92bc80a7090c03889d315062aac7ec83270f22306c3c3871700a62c7a038c24300e2267c7ec8793105a269c08580b30d7501c6121818514c2062403886a114fd06265308327002a1acc2ce839f00c2499c35d418584860c940c1cc2f1fb102564d88a89012a299a059c59d073d02560ae80c715960c9c1a08c91158e1ebc1be83b7030901060ae80c700822b2c04a8a6706821fac6638ab1004e090c1aa87930aea20b41cf86ba812b1fac34d80c715961bf41e786d90ca61934013887501720082020c183008202540598189198e007412183f30a7506261a686bb104a331c7c8801d04863f641f98a228167010404a83cf0166453400e824301720fcc1dd40b984523e1410a82d328ca287a059c3cf0082025437e80b9198e008413f801d0c9a16e418e901d204e2494059865b01760df44e58539188902e64de824b07e60e7204ac9d91906196c020809506fa267a04ac061069a1aec4128f911fb2090c2858026808324ac56689d3064a24ac52c80b906da2c2402092251d522c7c5708c2d012a2a0c4c08fcd0041060e0c189d316360c943f982951a3a1dbc9b4826b031229645679343163e19947098d6683131fcc14a917715060d0462a9133163e51bc5844183830623ac3c64183939a092c1be83f30cb6320c52a415d82ba27da0b0c0610c0600520aec16126dd031e503815d03061be4063813d1e724c741c9869903122c5c52a801319562c6406589cc8313031c98e832b0df204f4129934f0b9a01842858dee830703cc0ae86f90a9a4c7c79c813d154e0e4c55482530b6221ec514415d81ce05743f586ab145e060c5638615254201820c1c9f706563e0c0098cab14ce2b244d88ca912d905763558a891eea232a085c3250656269a06fc28f1fb2)))) (q (q (ReplayFast.packedGroup 6 0x4cc1e792f7042e083410d90ef0dfa00d43479135206a319c0724035879e4bdc37e92df0de2416c0aa400f806a132401a8cc7010a00d434d81330dfa009c020800f010619342dc911f10f208ec7a782bf21e1020e03081330082020c06880e1043a414a041c84b006a018401380850d3604cc0418db3112e287c8294083806a0184020800f004e021434d81330dfa1bc404985b70119003e01a80610266404c1e88c83001e020c049ca091f0a414a041c0410266021401a869b004e225c15f8082811b44b444b823916e9010637e8085006a009c020808d00420d7c1e792df026609fc7ae8336811b00d404286fd079e1bc496f869b026604640538f768083021437e83cf0de24b7c01a869b0266010408c894f1eed021604980850119024e0498035010a009c03086b1026608a402090e31dde458c909409380c2021410a808d8266414a042ccc70069020e7cd90f080f71bcc28186f0806b00d4030405585be007201ac03500f601540428349042a210c09986fd0b3e020c059808d0de603e46fe408d806a210c02a83490b3e021409986fd042a020c90980a501561a0c06f801c810b210c37e80cd01c20f540b88095005e1a0c1704055806a210c054808d00aa0f4c6b84055806a02a4046805502661bf437886f51f0a1a3c705858f010a033c18380b109be2552046c6fd07aa40740b840558dfa085402a8085908635c203dc0db0069016694d805880ab0c341204047883e465201ac035017620ac38b93bf190500d6099807b11dd00be6e08331005d00c666692250d62143c6b8802f8b2237f200bcdb90de1002e0058017018e2a6200bc9e9006251c454f400b805e005c54c89a300160cd4192824f04c20e4c71a402f802e2a644d18a9f28f227a200bc0171536002c017800f153d00be00580171536185419a89a3064a0e4c7504017805e005c54c865d153a193405a402f80622a7c34f8031153e00bc33f85b5153a002c05d88251f2227a400b8a990bce43f41fe403181ce002a017c0471f02277c00580bb104a3e444f482871fb2297c44c8c991539005e0058017153e02ec41587170ce627a40058017153e51e44d180bb10461a7c2d8865d153a226452f88bd00c2001c920401793d2002c00b865b19ba0f6c01840178016179c09d803501b2268a005c049153e00bc54c80171536289c00589e8805f024c543808500922a7c00b8a9b144e1aac4f489d704de32ac02a89a3016e1b1c030802f28422a4c51a8459011a163c2f488951a8a053a046c6ab0df248840608cbd011a496a05bd2a10a2502163298049153e01de34c80768093289c4f4833f0126005c54d86b70091005e00b8a9f144e1a8c04986bb10461e54412879f1f2200544f4833f010a0edc6dd826b144a0a548498a5f06c64b5c4d1401780c2024c54380b71532289c4f4833f017a268c99f87f3002e2a7414a8497151502f605b8a990c062a744f49343144d02de03086150d5a4a82049c093153e4c7c05b4093816e00540498243144e0fcc4f440b7816e2a7c54c8a270d461aec4118061000e27a4920833f28f21a044d185b102c22a6a05bc0b70c322a6a05bca99144e4ca44f4408d81f64a4a024d1331532179c54f8625234e20947c883550486311c62485af153a19740248882806b27a4018cff314bd002e2d886a700161e5c3fd8f7f26264cda007c03500d20b0c00780b7004d003e35a803500d20b0c007869b0b6e0d1c34b818d259600c466481330a5604849674069818e01a4030808d000e41e2046c6b5006a1a6c2db83470d2e023447e820f1e22287c0954069818e01a401a89d9017620b43d988251f22009c12189a306b604944a490150e1502de1a380bd031a44e496540319f3644b40189138816b1a6c03bd06f00c100d60078069017620947c886b7006a01dc09485551c7a08a47ec8243004e1844125921880ef01a405d88251f2202d47ec824b00ee00d408f806114e202dc98b885a816f02dc03b40b580d200d403b811f0176267403084c7024e29c452f40318b6e1a6c018884c80ef01dc03480bb104a3e4401382431fb229aa03bc069017620947c8802704863f642db869b0d6a15c41aa88b714e60cf434b85270a522d54985899c806b01a405d88251f2200d401382431fb225a45354035801e01a405d882d0f661adc03b8035025238f4125921929b2237c7c383b7089100d60348077001e194c12181011992194c2db82430bc624b4222869b017620b43d9882b0e2e018405a80351e5625ac7c3832b076e23ec33a40358ae6018435a80bb104a1e7c7c88fdf035e06ac498913b076e0a5429080351d120d3473881411fc62a52080c2430d36092c43280611e560aca05bc81d00c102d609994bc80ef04cc03480bb104a3e447ec94bc801f02d403b85b7016e003c30b8ea900d21ad40808347230a0e3c7cd912d0a56042c7b1818f2245042e34d926d0c1a48b2080c0bb104a3e44121838f1fb2297a05ac0b500d101de0348077016b018405d88251f2216dc05b824306b604941aa833d1fb202d4a6b88b6816b185c35a91850b6e02dc12d80b51d521a6c72e8e8902424edc829407782020184754861700ed040609483e70c2e0cd40308549149a3aea05ec6650c9a16dc1a383db022e4612034c061017620ac38b8069277e3352034c3d1076e1bec05d882d0f66) (ReplayFast.packedGroup 6 0xe341cb82071e1d0136a808be280931a6c631826123da005434286830d121b4c34c86d728c6449c610815f0c2605f41188dd909ee03ec28c9173158a0e34a57403f8d36005c00a803f28c605345b4828b16d500fe34c869b002e098400a86d30dae00fc5a98b5b00920e5c0a98407051603145ac4049802a2d6c1b9828b16b100fe34c869b002e187c2f38025093600c45b78b6d02e652ac08d8b7080631a6c631801502a600c41b9803f174a0a2c5dd403f802a0dcc01f8ba705162efa01fc37306ba054c34d8261058600540178b7f173e044438e871f0eca1ca46148d33175a403c5a44031802a1b4c34c83972a92101a017c153071e0dcc1b8828b00162e8c1f48b7c8057009400b80150d362cc459c8b410936318c59e9501165252ac2968b3f03d6051c0a9838f06e22caca82800a804b0084a56809b0d3613cc2c48f58802f005c5e3801f80be005434d86d704c2162488d844f09ba05f200bc0150d361a645dc8b33179e189c30f848b0bce2f2400b828b0005005e00a8bb901e234fc9288bd0802b007c00b80150d0604fc27b8e4d1fea00bc80e401f80560054010869b0d3200943118b4101fa538403f8bd9003e11b45ef847517ca05bc5e74025804a00c2019c0a9132900c6015801519622d0407e9442805700cc00a810509e6145c0198015295a1a64010942700562f942a7944d020a005c018805480670054010869b0da61a6436b94ad0132111c26e84c716a22f7c5e7847917ca153c2cf85a90b32059c5f48b89293a035a015c47b17b1009e01f803d17250096a568015802a005e00c808f0056022c6b791de802b020c00a869b0d0a1a0c34c8309061a368200ac025002e01bc00a8071004e012402686850dae4e146e081c507ce1a0c3698db928ea1bcc5e9828303ce07ac03a401780de005403884730d0a1a0c369804d17be009c16180631b82005c10385e70c1e31aca07803304422ed46dc86f30b2a2f4c0f384c516f22f8414e877d2849018e00a804d065e009c0388063050619b46584063802a0134197802700e21a1434186d30c1e01ec91b80f880ab1a0c36980690671005623986d30dae009400a835d004e2f3c02a806302de05b40b3815b16822e240ba80d680ab1a1436b8084802b009434286d700c2015400a8085a70a0ce202ac69b0da6142c10d850922e602a490b858d03ce01540df905281073f34030407783462de2038c00f00e21b4c34c8105009a0cbc03b80e500c2081c2a483f9118d01de34180d280eb2dcc5bc8ba9200a0c04a4740178d061b4c504801680e30094037c9ef1fea1a0c36980e500d30c2c6f5404981c2034407186850dae04fc024406382522f9200ec10f0039013634d869919b5012670e8642808304940264021804201dc020402193ea018c02087eb0ca61b54453864d00921adc43a8021000e2abc03840219566008462a8a6280c71fac32986d5114e26b48b48575000e26ca024c0f30083003c5604027871e2f3a004c08b013e0294004818b030e0512007c06100de478c0078027017620ac38b86fb1f9a4efc791402780de009c8f1800f009204a41f186fb114e001c35b803b0fd6083c031862700823c4c837844700d247546668c0f1a7233a41a3816702c628b2034c6fb00920f8c0038af101661ccc071858f1a0501068f1820f0df6229c3f5803b17ca211c0b3816f088e33a45a08bd9181e11dc4c68bde801f003c037802723c61bec02080cb0c06229c35b80690c3a53ca034c0410ca2001c7e6850b01c619ac15490f280c7478c23986fb114e00ec0318bcf1db63c4c22380690b3e430a034c6fb041e0f8c23980070166484c607898d19ea0372031c6fb114e189a024c89907c6001c0598736804f009c02083bf004e1bec007803b0092018c3508069248e2702034c027000e035435d80831049018e4dd8a0528f22ba2013c03b004e1bec1ed86f10cb602ec4158717001e19d4195800a804f024c05d8007001e01d404289bd001e02ec0468093004e01d40428341138a018c03489c280c702ec412880300c6154c6ee4085904a3e449b340758df600ec4ce92450015009e049808d017620947c88085004e090c03a8fd913390216a5d8084812702ec37d800f0076224c005408d801e0602041d36f15aa3474385406f8df6020c8a7800711de01bc04680bb104a001c4ba8d1d20f10236051800711de4534041c00720a501be0039053010601bc48580858a1e1cda041c129001e001c98b894a80df01bc051800711dd01be0039249001e010430183fd0486001c1f989748083003c00a403b8d561acc358804100762c245088a471956271a01dc06100761acc341800f002a1934837404180c21bec453803b80c2001c35586b30d6200ec584929f1422291c46a8b0680770184003804115aa1acc007869d01061af44128041002a018437d80070d621a0c01d80cb0fd601bc68e936e80df01bc4e140838d66003c00a80610df61a0c04180cb00764864a3c84d88077010403086fb0d66003c00a86830196001c34e847300761aec4128f910ae24dbc995914681070104030800715a90106359806101aa0104285836a80831acc00780d5002a282c52080490d3a1af483b8d4f104a20b43cf87b3010629dc0208b1481073cf41dc883b12ee191c4e04035806a489a020c68b0d1e44f43748ebc806b)) (q (ReplayFast.packedGroup 6 0x17ac6c3406393ae33e4310847301e61adc6c0805598b222544008913001615143ed87dd0f7e1d849ee81f91ad20ca463f402980ba0ac400386ab1d6e16442c7805f019e05dc67c8f3901e63c9c02a92b307ba00a41d98fcf041e06dc00640558dfe017405288a70562001c3558eb70b22163c02f80cf02ee22a467c80630d564bec607805480c7124c310405d8562001c3558eb70b22163c02f80cf0dfe416c02e80210d9a142c5c1859119f23ce4079800717de02bc00d8fcf1e8a003202fc0fb01c90176a4c86cd05621aac2398eb70b1e013467c80f3143a33d402bc14f18b222544fd8a6508ea050a023c00700250006000804680ab000476540518002032a027c001209901360008a6e8097000415140498002487a020c0010be500fe000901a807b00047404037800241ba019c001287100c60009472805f0004789402b80023caa013c001210900960008f4e803f0004796401d80021b6200bc0010d2d00560008f4d213a108c2f983a70c95004e0308013001e2be2008c041088100161298d188003005400280010022127c2468bdf2a022dca00ac0050022127c0088157179d000634d8699002a189c00a8001002212840ab8bca802b0004008815917c900060008be5295a004424f8be50003000400880ff0b3e4382000c01d002e0054369801102de05a40128be7177e2dbc5f18b870b5a042417c84ef1e42000429a8bda803b2f3c00880ff093e3edc00880150d361b5c67a807f05de013c00f816f02d200945cb8b4f003a2e1a00fc6d7002a0bbc008869b0da62f2c5c88165169605ac5c0801d8386168a00bc011000a127c00b8011003e05bc0ab8be516e62f745f440178022007c36b80170d360984028911b02c600540be815701ea47b40b48137000a1a0c3448ac5071a009a00bc01f002205bc002800f00221a6c34c8017091e2e6c50d8a10802f007401594ab001e52440928005003e004400a869b0da61a6436b816902ae01f45b38995294a0bbc174850b0b5a0c4c00b8bee80570014008849f17c90096008816f004900760028011093e007c00886d30dae058c06b40058022005436b801d0f7a001200ed4a9002100160088cf50022007c0b1802b001e1a640e1802f000a00745bd8b47035a25f2002c01516ae2d6c1658004805f1a644e3402b803e05a40084027802201f400f815702de00543698699233a212c0a4402582c62d8a00fc011003e127c5e7401f8d361a6468b401d8d361a640078994802f13d404392530a310046015801109362d0400b802e80230044015850900c1004600b801100962e5a008c031002e0054008801d002a01345c7401d851a0a245cf4011802e00ac0138031004a00cc0178493003e11cc00882371f5e007401b871d0f7e2e040778bc9178e444484084ed179a1bb45e84037802a1db45bf828d16f500760818c8080230c542498473002a1b5c17480370e3a0124239876d002a1a6c34c86d7051a2dfc0ef8995003a004201bc49308e61efc01e8037175e2ec4840840d1766117427686ed176d00f62398b9517261034840845d173213b43768b9c806f1efc0328473002a08941468bbd1776103461e80370a62041caa68b6a806700c40158017002a00ca012c0310056005c00a80250067122c02e40258056009425180171736179c01380150d0653e4285904f26e202fc5f586ed1ba900962f380248063005c5968015166200c41438b2e806300ac00b8b2d004e005434d86990dae00c42858b3300da0dbc1748033072d00c600b8b2d29f22cf2015c017002a1a6c34c8066804f009c0158b41093652b2015c027002a00c4015849b00ad00ae01894ad005500c601380170d361a649758b9a804f009c2f38017002a00c401f8473007a2e3c5968b9b172a124c00f8b93081a012438e87bf08ba13b45ce85fb009b0a2c5c54049802a4de45c7403d804e005434186d3007a2cc45a08287009a2cba01ec031002a012401f8015007a124c02b403d804e00c401f804b002a128c01e828d177500f601e84730bce0054206828d05122e7c2fd8bc509da11743e487250eda2dfca7c94ab0b4a14b45e0404d8bf61bc2025c015167a0a345df403f8062005c34d8699004200fc025862717c9012e01080150d36012c5988b3516720bdc0358475166e111c26884dd098e2cec59284e5008603b41658831039607645958f37167d012e010801508f201261468bbc807f2cb45ca8479172d00c600b80310d361a64245862680632d04017cb9b0057005402b4027802a00945e18b41002e0a345cd40258d361a6430f401f804e2cdc0258b2c802f007c01280150d361b4c36b802b09162d045e1801701ae518c1458ba8802f1a6c13080250056122c24480170d3600bc2c49044805f005436b8835091612245f294ab292e04945a08bc301e2179c0188741034200bc5b981730a5e040c5f48d0f03c202b47a2402f802a2f0c017815322fe01dc5c44031821200c45b9402b804a11cc00b86d30dae00ac01f84a302ce035c024815b16e50126024835d187e05b45c44049809201346268ba8809b00541458bc280931a143418cb11936183a01fc02508e61a6c34c849b0c3e00fc09a85e70d3609848f68017002a1b5c024817300aa08bc6c6940f061e0d745d58bdb0856013202ac13502e6040c34286830d121a6430984f706ea) (q (ReplayFast.packedGroup 6 0x1e443e587870682000426381a100c2166437d850b001600bc01e832700a60b4403c829500ba011401c948500be0082006c2430016004403840018002006a004c6fb005e331c01f8843005601ca001c06100ae011a000c6d50002193c01640018002000c00c92cf001a0072001c01900024b3c03386b3068e01941ed8013001e000c2d986d51b961bc4401865b102215c4972804a80030064030800100121bac1ef83dd0026163c00a91e301ca027c67481bf0752012437589d5009e4f8431388aa802b163c0238bd50ae20162004c0610df600ec37791e31baa004c01b804700020f740018629041e3f341ec8017088e13dcaa4809d00520ea40b38571009e3b0c7638db70a6a0132000c0010dfa00bc01a8331002a319c28c40018012000416b801a8003002400f82a725ee00045d5802280033794055865705564bdc53490e3075a35f401d800080470a9c97b8023030e37a401d86f680470ec434786f70402368a00fc009054e0a5497b800300a2004c007801f0046019c1d88695067a1a3c012806d0de201a403584a50daa0394898809f100a0bbc0e0878f06a5008e03a86fb0085007e00482950026003c00185b300a2196c3178805003e019c2b880550a3e013200fc01f0026003c00185b300120a5432d862f100a1e3c02883b1067a007416e8f94803f1bec370800d07621a540218024801b1bec021806680130ecc03380091bb2015a004c3b300ce004c007800300a2002432b857126860152004c037075e1a3c34a83b300ce061c009800920ae2afc7f8803303850026071830d0c0a1bda001c01305860684013865106c6003444c82af0012022430f91ed252602047fa839700063a3c69782fb04563ee4649801f180601f41ee805a8027004c32a8037023e010a009c0511952009c08f8067259e229c009806900d61b9437086dd25ee0ecc1d88295054e1a5419e869301ca01b404f84a5214250240e0947f0cc60494031824306b216d4885401380ce004c011802501221a44213865502f62d5467785e28027019c00940578ae2015a03ac03b0de101ce381803b0b1e36e477980e480df0384066859100dd01c6020824b0079010e2b78571008501be6dc803b1849008623e8020802715ac009406d8ada004a035c595002501a62c9801280cf063c00940659a42101202dd2f708010146028801980320182028c0510ae204cc009400780c2001c02d400f801e2c1a031c00f1611017e0078aee80bb003c515405b801e39ea02cc00f11e1015e0078ada80ab003c51c4051801e280a026c00f15bd012e0078a908087003c5714041801e284201ec00f138d00c60078a7c805b003c217914f160d00ae00380372426028432c40298df600a41ef83dd1dcd00a664f86f5197e213a013c00f161500962b4801280474a94009401f99ea3cd4061401b806e018200cc657006d0056074809529b2104400a8017801e2a9200ad4d9012a1044223870301d208542cc82c303420f9c3138e1903f600ac3af8729002a4e6469b80eb012e010c01c8e4b021a329a00accf5004e0b8c6538e4b051a3aaa006c009101100162a58cf9000a124c7be85d52249001636686ff002a04f40068cf90c36001c28580050cb633741db931b01e6002a002c013000a4c3c4088f91002e092c68e920f0ae228da00bd30f10221fc400b857113fd005e127916f0ae22802002c6731022204c7c887f9002e260c002899a802f005c98485711371005e4c88f3f132500563668019002e33e4079800d0042005466e8e2d199e29b402b401580361b3437f8023002a1bb42d6401589e633e400686ab0dfe48844c6908f009a16440648015005a0f74576801e8047008479c90eb002e006436680070d56008c02b827d25b600c2011c02100323ce48758017062a015a00dc0210d9a006400b8cf91e7200343558a53020646f42d28c252442333c710805680333ce40b48f3919f2127c848816301fe33d400c801b004606ec7a5800d01e633e400386ff149e145c072914d0c424f1c1db9079267a002a011c0070046070c0cc401799f23edc0068f9b225a47e400386ab1d6e16447a28fcf02e63d1c01e400d8dfe005c01380170a963ce467c8dc518c601049108cdd03da001c7a291ed0d5600a480590eb0b1e3f3c0128fd507ba484c0798311063630840064025804a016c0b9402584ca0094098862080831bfc453801718c6162400386ab00823d1c0254041802e152c028859118c63f3c020802902e50146020854b0dfe16b2020c54b09ee005c37f8a530b4a040c6cf8eb723da03240974029802e152c7db8cf8802f005c0828017029603cc19c40178d560ac401482e7002e01042a58dd48083001c2c880b8802f03fc2a58cf9005203cc06882e70d561bfc287851100421b34a0780510192180c02a8cdd02620de402080170b82016402b40558bf2111c173940f00ae0082028c5110a9633e437f88a70c4100a62a582b1000e1aac37f8cf91d6e16442c7805f019e05dc02e88a9114e0144310849f0051014697d851680531bfc1588eb70b1e164402f80cf00ba001c3558177115200a40288113014a229c0d08cf91e7203cc2cc86211e8a122c366806300aa04940de819f001901564eb8f3900e6053417a805480c735548eb405593ae33e4310847301e61adc0318319112a200402a8aeb1b06) (ReplayFast.packedGroup 1 0x800500c10006003800b0006000403086fd1096083401f855900de0022005c0070006000401880f7008200347ec8f910f5a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35752 : (runProg 6 (evenMask 217) (s35752,get4 s35752 0) p35752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h42 h46 h52 h56 h64 h76 h84 h90 h94 h104 h106 h107 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35752 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3801,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z785 76),(R Z5368 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1653 u94 94),Z6727,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2649,Z7427,Z2649,Z2649⟩⟩,⟨⟨Z194,(R (R (R Z4276 u42 42) u90 90) u106 106),Z194,Z194⟩,⟨(R Z967 u84 84),Z5559,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1845 104),Z6835,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7628 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4566 u42 42) u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),(R (R Z5772 u42 42) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),Z6953,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3303 126),(R Z7851 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z620,Z5034,Z620,Z620⟩,⟨Z1386,(R Z6310 u28 28),Z1386,Z1386⟩,⟨Z2423,Z7173,Z2423,Z2423⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z811,(R (R Z5421 u42 42) u106 106),Z811,Z811⟩,⟨(R u65 Z1698 65),Z6756,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7489,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z288,(R Z4334 u107 107),Z288,Z288⟩,⟨Z1047,(R Z5617 u107 107),Z1047,Z1047⟩,⟨Z1864,Z6857,Z1864,Z1864⟩,⟨(R u57 Z3021 57),(R (R Z7695 u28 28) u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4602 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u20 Z1187 20),Z5848,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u57 Z2097 57),Z6988,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3353⟩,⟨⟨Z652,Z5229,Z652,Z652⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6410 u28 28),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2487,Z7220,Z2487,Z2487⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4062,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z859,(R (R Z5467 u42 42) u106 106),Z859,Z859⟩,⟨Z1750,Z6785,Z1750,Z1750⟩,⟨Z2764,(R Z7520 u52 52),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z312 7),Z4427,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1075,(R (R Z5670 u42 42) u106 106),Z1075,Z1075⟩,⟨Z1920,Z6888,Z1920,Z1920⟩,⟨Z3102,(R (R Z7739 u28 28) u52 52),Z3102,Z3102⟩⟩,⟨⟨(R u76 Z522 76),Z4714,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u57 Z1242 57),(R Z6022 u52 52),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2264 u12 12) u42 42),Z7056,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,Z3413⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5271 u42 42) u106 106),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1574,Z6522,Z1574,Z1574⟩,⟨(R u121 Z2547 121),Z7268,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3644⟩⟩,⟨⟨⟨Z87,(R (R Z4214 u42 42) u106 106),Z87,Z87⟩,⟨(R (R Z912 u84 84) u90 90),Z5513,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1790,(R Z6808 u28 28),Z1790,Z1790⟩,⟨Z2838,(R Z7588 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z331 71),Z4506,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1115,Z5730,Z1115,Z1115⟩,⟨(R Z1975 u110 110),Z6918,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u127 Z3245 127),(R (R Z7768 u28 28) u52 52),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u76 Z585 76),Z4955,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1355,Z6142,Z1355,Z1355⟩,⟨Z2334,(R Z7130 u28 28),Z2334,Z2334⟩,Z3471⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5330 u42 42) u90 90) u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u127 Z1597 127),(R Z6666 u52 52),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2610,Z7332,Z2610,Z2610⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3822,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z791 76),(R (R (R Z5375 u42 42) u90 90) u106 106),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1658 u94 94),Z6734,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2660,Z7437,Z2660,Z2660⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4284 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z973 20),Z5590,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 Z1849 104),(R Z6839 u28 28),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u121 Z2953 121),Z7639,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4575 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),(R (R Z5781 u42 42) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2061 104),(R Z6961 u28 28),(R u104 Z2061 104),(R u104 Z2061 104)⟩,Z3321⟩,⟨⟨Z629,(R (R (R Z5198 u42 42) u90 90) u106 106),Z629,Z629⟩,⟨Z1391,(R Z6342 u52 52),Z1391,Z1391⟩,⟨Z2429,Z7189,Z2429,Z2429⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z821 1),Z5435,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1704 65),(R Z6762 u52 52),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2719,Z7495,Z2719,Z2719⟩⟩,⟨⟨Z292,Z4346,Z292,Z292⟩,⟨Z1053,Z5627,Z1053,Z1053⟩,⟨Z1874,Z6863,Z1874,Z1874⟩,⟨(R u57 Z3034 57),Z7709,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4636,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u20 Z1199 20),Z5962,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u121 Z2128 121),(R Z6993 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3373⟩,⟨⟨Z657,Z5241,Z657,Z657⟩,⟨Z1485,(R Z6442 u52 52),Z1485,Z1485⟩,⟨(R u104 Z2498 104),(R Z7238 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4083 u42 42) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z873,(R Z5473 u107 107),Z873,Z873⟩,⟨(R Z1760 u106 106),Z6790,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2770 u125 125),Z7539,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4442,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1082,Z5683,Z1082,Z1082⟩,⟨(R u46 Z1929 46),Z6892,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z3118,(R (R Z7746 u28 28) u52 52),Z3118,Z3118⟩⟩,⟨⟨(R u76 Z573 76),Z4929,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u121 Z1276 121),Z6058,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2286 76),(R Z7072 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3424⟩,⟨⟨(R u7 Z710 7),(R Z5277 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1580,(R Z6542 u28 28),Z1580,Z1580⟩,⟨Z2560,(R Z7292 u52 52),Z2560,Z2560⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4219 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),Z5525,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1813 u107 107),Z6812,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u127 Z2865 127),(R Z7593 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4522,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1124 u94 94),(R (R (R Z5755 u42 42) u106 106) u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1993 7),(R Z6922 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z3255 127),Z7781,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4969 u42 42) u106 106),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1364 u28 28),Z6182,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7145,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3501⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5342 u42 42) u90 90) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,(R Z6702 u52 52),Z1614,Z1614⟩,⟨Z2625,Z7366,Z2625,Z2625⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3827,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z798,(R (R (R Z5380 u42 42) u90 90) u106 106),Z798,Z798⟩,⟨(R u1 Z1668 1),Z6740,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2664,(R (R Z7451 u28 28) u52 52),Z2664,Z2664⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4294 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5606,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u104 Z1855 104),(R Z6845 u28 28),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z2961 121),Z7656,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4584 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),(R Z5792 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z2074 104),(R Z6969 u52 52),(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z3326⟩,⟨⟨Z637,(R Z5202 u90 90),Z637,Z637⟩,⟨Z1427,(R Z6362 u28 28),Z1427,Z1427⟩,⟨(R u127 Z2437 127),(R Z7200 u52 52),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R (R Z5454 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,Z6773,Z1724,Z1724⟩,⟨(R (R Z2743 u54 54) u61 61),Z7508,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z296,Z4374,Z296,Z296⟩,⟨Z1060,Z5655,Z1060,Z1060⟩,⟨Z1898,Z6870,Z1898,Z1898⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7714,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u76 Z477 76),Z4658,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1222,Z5986,Z1222,Z1222⟩,⟨Z2198,(R Z7000 u28 28),Z2198,Z2198⟩,Z3380⟩,⟨⟨(R u46 Z667 46),Z5250,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6466,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2509 57),Z7245,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4092,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z878 20),(R Z5479 u107 107),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R Z1764 u106 106),(R Z6796 u28 28),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u126 Z2807 126),(R Z7568 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4474 u42 42) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5709 u42 42) u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 Z1951 104),Z6897,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3123,(R Z7751 u28 28),Z3123,Z3123⟩⟩,⟨⟨(R u76 Z577 76),(R Z4938 u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1282 u90 90),(R Z6094 u52 52),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2295,Z7096,Z2295,Z2295⟩,Z3430⟩,⟨⟨(R u7 Z719 7),Z5288,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1586 127),(R Z6566 u28 28),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2590,Z7298,Z2590,Z2590⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4239,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z928,(R (R (R Z5542 u42 42) u106 106) u107 107),Z928,Z928⟩,⟨(R Z1817 u107 107),(R Z6819 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2874 u120 120),(R Z7603 u52 52),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4548,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,(R (R Z5761 u42 42) u106 106),Z1129,Z1129⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6934,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7801 u52 52),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5012 u42 42) u106 106) u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1373,Z6222,Z1373,Z1373⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7151,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3512⟩,⟨⟨Z773,(R Z5346 u90 90),Z773,Z773⟩,⟨Z1637,Z6716,Z1637,Z1637⟩,⟨Z2640,Z7400,Z2640,Z2640⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3832,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z802 76),(R Z5392 u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1689 65),Z6750,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2700,(R Z7466 u52 52),Z2700,Z2700⟩⟩,⟨⟨Z269,Z4322,Z269,Z269⟩,⟨Z1030,(R (R Z5611 u42 42) u106 106),Z1030,Z1030⟩,⟨Z1860,Z6849,Z1860,Z1860⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7689 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4594 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),Z5824,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u104 Z2080 104) u120 120),(R Z6980 u52 52),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,Z3339⟩,⟨⟨Z647,Z5214,Z647,Z647⟩,⟨Z1447,Z6390,Z1447,Z1447⟩,⟨Z2454,Z7204,Z2454,Z2454⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3935 u42 42) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),Z5462,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1737 u42 42),Z6781,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2755,Z7514,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z304 7),(R Z4387 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1070,(R (R Z5665 u42 42) u106 106),Z1070,Z1070⟩,⟨Z1903,Z6884,Z1903,Z1903⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7727,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),Z4678,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6002,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2247,Z7018,Z2247,Z2247⟩,Z3386⟩,⟨⟨Z689,Z5262,Z689,Z689⟩,⟨Z1554,(R Z6494 u28 28),Z1554,Z1554⟩,⟨(R u121 Z2538 121),(R Z7250 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4194,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z882,Z5486,Z882,Z882⟩,⟨Z1773,Z6802,Z1773,Z1773⟩,⟨(R Z2821 u120 120),Z7582,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4486,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1108,(R (R Z5713 u42 42) u106 106),Z1108,Z1108⟩,⟨Z1960,Z6904,Z1960,Z1960⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z7763 u28 28),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4944 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6118,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2306,Z7104,Z2306,Z2306⟩,Z3446⟩,⟨⟨(R u7 Z725 7),Z5301,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1591,(R Z6622 u52 52),Z1591,Z1591⟩,⟨Z2602,Z7309,Z2602,Z2602⟩,Z3703⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4266 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z958,(R (R Z5546 u42 42) u106 106),Z958,Z958⟩,⟨Z1827,Z6830,Z1827,Z1827⟩,⟨(R u57 Z2939 57),(R Z7610 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4559 u42 42) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),(R (R Z5766 u42 42) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),Z6946,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7821 u52 52),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z5016 u42 42) u106 106),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1379,(R Z6286 u52 52),Z1379,Z1379⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7162,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3521⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5363 u42 42) u90 90) u106 106),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1649,(R Z6721 u28 28),Z1649,Z1649⟩,⟨Z2645,Z7415,Z2645,Z2645⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z787,(R Z5371 u90 90),Z787,Z787⟩,⟨(R Z1654 u94 94),Z6728,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2651,Z7428,Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4278 u90 90) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z968 u84 84),Z5564,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1846,Z6836,Z1846,Z1846⟩,⟨(R u121 Z2949 121),(R Z7630 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4567 u42 42) u106 106),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u7 Z1148 7),(R (R Z5774 u42 42) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),Z6955,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3306 126)⟩,⟨⟨Z621,(R Z5193 u90 90),Z621,Z621⟩,⟨Z1388,Z6318,Z1388,Z1388⟩,⟨(R Z2425 u63 63),Z7175,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),Z5423,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z6757,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2716 u84 84),Z7490,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z289,(R Z4335 u107 107),Z289,Z289⟩,⟨Z1049,(R Z5619 u107 107),Z1049,Z1049⟩,⟨Z1868,Z6859,Z1868,Z1868⟩,⟨(R u57 Z3022 57),Z7704,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z436,(R Z4614 u107 107),Z436,Z436⟩,⟨(R u20 Z1193 20),Z5855,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2099 57),Z6989,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3355⟩,⟨⟨Z653,(R (R Z5237 u42 42) u106 106),Z653,Z653⟩,⟨(R (R Z1472 u30 30) u61 61),Z6414,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u104 Z2488 104),Z7223,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3606⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4064,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,(R (R Z5468 u42 42) u106 106),Z864,Z864⟩,⟨Z1754,Z6786,Z1754,Z1754⟩,⟨(R Z2766 u125 125),(R Z7527 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4430 u42 42) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1076,(R Z5672 u107 107),Z1076,Z1076⟩,⟨Z1921,Z6889,Z1921,Z1921⟩,⟨Z3114,(R Z7741 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z525 76),(R Z4921 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u57 Z1245 57),Z6030,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z7058 u28 28),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,Z3415⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5272 u42 42) u106 106),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1577 u63 63),(R Z6526 u52 52),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2548 121),(R Z7270 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3645⟩⟩,⟨⟨⟨Z88,(R (R Z4215 u42 42) u106 106),Z88,Z88⟩,⟨(R Z913 u84 84),Z5521,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1791,Z6809,Z1791,Z1791⟩,⟨(R Z2851 u63 63),(R Z7589 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4514 u42 42) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1118,Z5736,Z1118,Z1118⟩,⟨Z1977,Z6919,Z1977,Z1977⟩,⟨(R u127 Z3246 127),Z7772,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4956 u42 42) u106 106),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1358,Z6154,Z1358,Z1358⟩,⟨Z2336,(R Z7133 u28 28),Z2336,Z2336⟩,Z3472⟩,⟨⟨(R u71 Z742 71),(R Z5332 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1598 127),Z6690,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2611,Z7337,Z2611,Z2611⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z795 76),(R (R (R Z5376 u42 42) u90 90) u106 106),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1659,Z6735,Z1659,Z1659⟩,⟨Z2661,(R Z7442 u52 52),Z2661,Z2661⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4286 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z976 20),(R (R Z5598 u42 42) u106 106),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u104 Z1850 104),(R Z6840 u28 28),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u121 Z2955 121),(R Z7641 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4576 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1163 71),(R (R Z5784 u42 42) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z2067 104),Z6963,(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3323⟩,⟨⟨Z631,(R (R Z5199 u90 90) u107 107),Z631,Z631⟩,⟨Z1392,Z6350,Z1392,Z1392⟩,⟨(R u127 Z2430 127),Z7191,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),Z5439,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,Z6764,Z1706,Z1706⟩,⟨Z2735,Z7497,Z2735,Z2735⟩⟩,⟨⟨Z293,Z4350,Z293,Z293⟩,⟨Z1054,Z5630,Z1054,Z1054⟩,⟨Z1893,Z6865,Z1893,Z1893⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7710 u52 52),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4644,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5970,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6994 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3375⟩,⟨⟨(R u46 Z659 46),Z5245,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1487,Z6446,Z1487,Z1487⟩,⟨(R u104 Z2500 104),Z7240,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4084 u42 42) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z875 20),(R Z5474 u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1761,(R Z6791 u52 52),Z1761,Z1761⟩,⟨(R Z2771 u125 125),(R Z7544 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4450,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,Z5685,Z1088,Z1088⟩,⟨Z1931,Z6893,Z1931,Z1931⟩,⟨Z3119,(R Z7747 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u76 Z574 76),Z4931,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 Z1277 121),(R Z6062 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2287 76),Z7082,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3425⟩,⟨⟨(R u7 Z713 7),Z5285,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1581,(R Z6554 u28 28),Z1581,Z1581⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7294,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4226,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,(R (R Z5532 u42 42) u106 106),Z917,Z917⟩,⟨Z1814,Z6814,Z1814,Z1814⟩,⟨(R u127 Z2866 127),(R Z7594 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4524,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1126 u94 94),(R (R (R Z5756 u42 42) u106 106) u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1995 7),Z6924,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z3256 127),Z7783,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4981 u42 42) u106 106),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1365 u28 28),Z6190,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7148,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3503⟩,⟨⟨(R u71 Z749 71),(R (R Z5343 u90 90) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6710 u52 52),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z7370,Z2632,Z2632⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3828,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z799,(R (R Z5382 u90 90) u107 107),Z799,Z799⟩,⟨(R u1 Z1672 1),Z6741,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2665,Z7454,Z2665,Z2665⟩⟩,⟨⟨Z247,(R Z4306 u90 90),Z247,Z247⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R Z5608 u42 42) u106 106) u107 107),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u104 Z1856 104),(R (R Z6846 u28 28) u52 52),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u121 Z2962 121),Z7661,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4590 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),(R Z5802 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u104 Z2077 104) u120 120),Z6973,(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,Z3327⟩,⟨⟨Z641,(R Z5203 u90 90),Z641,Z641⟩,⟨(R u76 Z1430 76),Z6370,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u127 Z2441 127),Z7201,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),Z5456,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1734 u42 42),Z6775,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7510 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z297,(R (R Z4382 u42 42) u106 106),Z297,Z297⟩,⟨Z1062,Z5659,Z1062,Z1062⟩,⟨Z1899,Z6878,Z1899,Z1899⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7716 u52 52),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4659,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1229 u84 84),(R Z5990 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2204,Z7006,Z2204,Z2204⟩,Z3382⟩,⟨⟨Z679,Z5251,Z679,Z679⟩,⟨(R (R Z1497 u94 94) u125 125),Z6482,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2512 57),(R Z7246 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4107,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z879 20),Z5481,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1765,Z6798,Z1765,Z1765⟩,⟨(R u126 Z2815 126),(R Z7578 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4475 u42 42) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1103,(R (R Z5710 u42 42) u106 106),Z1103,Z1103⟩,⟨(R u104 Z1953 104),Z6898,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 Z3200 126),(R (R Z7752 u28 28) u52 52),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4939 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1309 u28 28) u30 30),Z6102,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u46 Z2300 46),(R Z7097 u28 28),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3441⟩,⟨⟨(R u7 Z720 7),Z5290,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1588 127),(R Z6594 u52 52),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2596,Z7300,Z2596,Z2596⟩,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4248,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,(R (R Z5543 u42 42) u106 106),Z943,Z943⟩,⟨Z1818,Z6822,Z1818,Z1818⟩,⟨(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),Z7605,(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4554 u42 42) u106 106) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),(R (R Z5762 u42 42) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6936 u28 28),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7806 u52 52),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5013 u42 42) u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1375,(R Z6226 u52 52),Z1375,Z1375⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7155,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3515⟩,⟨⟨Z774,(R Z5350 u90 90),Z774,Z774⟩,⟨Z1638,Z6718,Z1638,Z1638⟩,⟨Z2642,Z7404,Z2642,Z2642⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z803 76),(R Z5397 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1692 65),Z6751,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2706,Z7467,Z2706,Z2706⟩⟩,⟨⟨Z270,(R (R Z4330 u42 42) u106 106),Z270,Z270⟩,⟨Z1032,(R (R Z5612 u42 42) u106 106),Z1032,Z1032⟩,⟨(R u104 Z1861 104),Z6850,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7690 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4595 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1177,Z5826,Z1177,Z1177⟩,⟨(R (R u104 Z2081 104) u120 120),(R Z6982 u28 28),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,Z3341⟩,⟨⟨Z649,Z5216,Z649,Z649⟩,⟨Z1461,(R Z6394 u52 52),Z1461,Z1461⟩,⟨Z2461,Z7216,Z2461,Z2461⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3939 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5464 u42 42) u106 106) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1738 u42 42),Z6782,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2757,Z7515,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z305 7),Z4391,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1072,(R (R Z5666 u42 42) u106 106),Z1072,Z1072⟩,⟨Z1905,Z6885,Z1905,Z1905⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7728 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),Z4679,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6006,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2248,(R Z7020 u52 52),Z2248,Z2248⟩,Z3388⟩,⟨⟨(R Z700 u110 110),(R (R (R Z5268 u42 42) u106 106) u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1556,Z6502,Z1556,Z1556⟩,⟨(R u121 Z2541 121),(R Z7253 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4204,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z897,Z5495,Z897,Z897⟩,⟨Z1787,(R Z6804 u52 52),Z1787,Z1787⟩,⟨Z2825,Z7584,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),Z4490,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1109,(R (R Z5715 u42 42) u106 106),Z1109,Z1109⟩,⟨(R u104 Z1962 104),Z6905,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u127 Z3242 127),(R (R Z7764 u28 28) u52 52),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4945 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6126,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2310,Z7112,Z2310,Z2310⟩,Z3447⟩,⟨⟨(R u71 Z733 71),Z5308,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1592 127),Z6638,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2605,Z7312,Z2605,Z2605⟩,Z3725⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4272 u90 90),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z961,(R (R Z5547 u42 42) u106 106),Z961,Z961⟩,⟨Z1833,Z6831,Z1833,Z1833⟩,⟨(R u57 Z2941 57),Z7614,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4560 u42 42) u106 106),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1141 7),(R (R Z5768 u42 42) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),Z6947,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7828 u52 52),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5017 u42 42) u106 106),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1381,Z6294,Z1381,Z1381⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z7168 u52 52),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,Z3522⟩,⟨⟨(R Z781 u12 12),(R Z5365 u90 90),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1650,Z6723,Z1650,Z1650⟩,⟨Z2646,Z7416,Z2646,Z2646⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3805,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z788,(R (R (R (R Z5373 u42 42) u90 90) u106 106) u107 107),Z788,Z788⟩,⟨(R Z1655 u94 94),Z6731,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2656,(R Z7434 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4279 u90 90) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z969,Z5582,Z969,Z969⟩,⟨Z1847,(R Z6837 u52 52),Z1847,Z1847⟩,⟨(R u121 Z2951 121),(R Z7632 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4570 u42 42) u106 106),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u7 Z1149 7),(R (R Z5775 u42 42) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2057 104),(R Z6957 u52 52),(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z3317⟩,⟨⟨Z625,(R Z5194 u90 90),Z625,Z625⟩,⟨Z1389,Z6322,Z1389,Z1389⟩,⟨(R Z2426 u63 63),Z7179,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),Z5425,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),Z6760,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7491 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z290,Z4342,Z290,Z290⟩,⟨Z1050,Z5625,Z1050,Z1050⟩,⟨Z1871,Z6860,Z1871,Z1871⟩,⟨(R u57 Z3032 57),Z7705,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z440,Z4628,Z440,Z440⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5954,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2105 u42 42),(R Z6990 u52 52),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3359⟩,⟨⟨Z654,(R Z5238 u107 107),Z654,Z654⟩,⟨(R Z1473 u61 61),Z6418,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u104 Z2489 104),Z7224,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4080,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z866 20),(R (R Z5469 u42 42) u106 106),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1757,Z6787,Z1757,Z1757⟩,⟨(R Z2767 u125 125),(R (R Z7529 u28 28) u52 52),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4431 u42 42) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1077,Z5680,Z1077,Z1077⟩,⟨Z1923,Z6890,Z1923,Z1923⟩,⟨Z3115,(R Z7744 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z531,Z4926,Z531,Z531⟩,⟨(R u57 Z1248 57),Z6038,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2267 u12 12),Z7064,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3417⟩,⟨⟨Z705,(R (R Z5273 u42 42) u106 106),Z705,Z705⟩,⟨(R Z1578 u63 63),Z6530,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2550 121),Z7275,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4216 u42 42) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5522 u42 42) u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1794,Z6810,Z1794,Z1794⟩,⟨(R u127 Z2862 127),(R Z7590 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4515 u42 42) u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1121,(R (R (R Z5753 u42 42) u106 106) u107 107),Z1121,Z1121⟩,⟨(R u7 Z1990 7),Z6920,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z3247 127),Z7773,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u76 Z587 76),Z4958,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1361,(R Z6162 u52 52),Z1361,Z1361⟩,⟨Z2339,(R (R Z7135 u28 28) u52 52),Z2339,Z2339⟩,Z3498⟩,⟨⟨(R u71 Z745 71),(R Z5333 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1600,(R Z6694 u52 52),Z1600,Z1600⟩,⟨Z2612,Z7349,Z2612,Z2612⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z796 76),(R (R (R Z5377 u42 42) u90 90) u106 106),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u1 Z1663 1),Z6737,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,(R Z7445 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4291 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z982 20),Z5600,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u104 Z1851 104),(R Z6841 u28 28),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2956 121),(R Z7645 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4582 u42 42) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1165 71),(R Z5789 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2069 104),Z6965,(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z3324⟩,⟨⟨Z632,(R Z5200 u90 90),Z632,Z632⟩,⟨Z1393,Z6354,Z1393,Z1393⟩,⟨Z2431,Z7193,Z2431,Z2431⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z825 1),(R (R Z5444 u42 42) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1712,Z6767,Z1712,Z1712⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7499 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z294,Z4354,Z294,Z294⟩,⟨Z1056,Z5648,Z1056,Z1056⟩,⟨Z1894,Z6866,Z1894,Z1894⟩,⟨(R u121 Z3046 121),Z7711,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),Z4650,(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨(R u56 Z1202 56),Z5974,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2194,(R Z6997 u28 28),Z2194,Z2194⟩,Z3376⟩,⟨⟨Z663,Z5247,Z663,Z663⟩,⟨Z1490,Z6450,Z1490,Z1490⟩,⟨(R Z2503 u110 110),Z7241,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4086 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z876 20),(R Z5475 u107 107),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R Z1762 u106 106),Z6794,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 Z2803 126),Z7548,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4462,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5689,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u46 Z1933 46),Z6894,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z3120,(R Z7748 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u76 Z575 76),Z4932,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u121 Z1279 121),Z6074,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2288 76),Z7084,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3427⟩,⟨⟨(R u7 Z714 7),Z5286,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1582,(R Z6558 u28 28),Z1582,Z1582⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7295,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4231,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z919 20),Z5534,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1815 u107 107),(R Z6816 u52 52),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u127 Z2868 127),(R (R Z7595 u28 28) u52 52),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4539,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1127 u94 94),(R (R (R Z5757 u42 42) u106 106) u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1996 7),Z6925,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z3257 127),(R Z7792 u52 52),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4992 u42 42) u106 106),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1369,Z6206,Z1369,Z1369⟩,⟨(R (R Z2346 u110 110) u125 125),Z7149,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3505⟩,⟨⟨(R u71 Z751 71),(R Z5344 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6713,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),Z7379,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z800,(R (R Z5385 u90 90) u107 107),Z800,Z800⟩,⟨(R u1 Z1674 1),Z6744,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2694,Z7457,Z2694,Z2694⟩⟩,⟨⟨Z267,Z4316,Z267,Z267⟩,⟨Z1023,(R (R Z5609 u42 42) u106 106),Z1023,Z1023⟩,⟨(R u104 Z1857 104),(R Z6847 u28 28),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2963 121),(R Z7671 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4591 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),Z5821,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z2078 104),Z6976,(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z3333⟩,⟨⟨Z644,(R Z5206 u90 90),Z644,Z644⟩,⟨(R u76 Z1439 76),Z6374,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u127 Z2443 127),Z7202,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z847 65),Z5457,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1735,Z6779,Z1735,Z1735⟩,⟨Z2748,(R Z7512 u28 28),Z2748,Z2748⟩⟩,⟨⟨Z298,(R (R Z4383 u42 42) u106 106),Z298,Z298⟩,⟨Z1064,(R (R (R Z5663 u42 42) u106 106) u107 107),Z1064,Z1064⟩,⟨Z1900,(R Z6879 u52 52),Z1900,Z1900⟩,⟨(R u121 Z3059 121),Z7717,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z493,Z4666,Z493,Z493⟩,⟨(R (R Z1230 u84 84) u120 120),Z5994,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2207,Z7009,Z2207,Z2207⟩,Z3384⟩,⟨⟨Z680,(R (R Z5258 u42 42) u106 106),Z680,Z680⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6486 u52 52),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2518 57),Z7247,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4108,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z880 20),Z5482,(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1767,Z6799,Z1767,Z1767⟩,⟨(R u126 Z2816 126),Z7580,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4478 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1105,(R (R Z5711 u42 42) u106 106),Z1105,Z1105⟩,⟨(R u104 Z1954 104),(R Z6899 u52 52),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 Z3201 126),(R Z7755 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z4942 u42 42) u90 90) u106 106),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6106,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2302 46),Z7099,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3443⟩,⟨⟨(R u7 Z722 7),Z5292,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1589 127),Z6602,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2598,Z7306,Z2598,Z2598⟩,Z3668⟩⟩,⟨⟨⟨Z141,(R Z4254 u90 90),Z141,Z141⟩,⟨Z954,(R (R Z5544 u42 42) u106 106),Z954,Z954⟩,⟨Z1820,Z6823,Z1820,Z1820⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7608,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4555 u42 42) u106 106) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),(R (R Z5763 u42 42) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6939,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7813 u52 52),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5014 u42 42) u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1376,Z6234,Z1376,Z1376⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z7156 u52 52),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3517⟩,⟨⟨Z778,(R (R (R Z5353 u42 42) u90 90) u106 106),Z778,Z778⟩,⟨Z1640,Z6719,Z1640,Z1640⟩,⟨Z2643,Z7412,Z2643,Z2643⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z804,(R Z5398 u90 90),Z804,Z804⟩,⟨(R u65 Z1694 65),Z6753,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2713 u120 120),(R Z7472 u52 52),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z272,(R (R Z4331 u42 42) u106 106),Z272,Z272⟩,⟨Z1044,(R (R Z5613 u42 42) u106 106),Z1044,Z1044⟩,⟨(R u104 Z1862 104),Z6852,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z3018,(R Z7693 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z428 65),(R Z4598 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,Z5830,Z1182,Z1182⟩,⟨(R (R u104 Z2082 104) u120 120),Z6984,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,Z3351⟩,⟨⟨Z650,(R (R Z5225 u42 42) u106 106),Z650,Z650⟩,⟨(R (R Z1469 u30 30) u61 61),Z6398,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2467 46),(R Z7217 u28 28),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4054,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),(R (R Z5465 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1741,(R Z6783 u28 28),Z1741,Z1741⟩,⟨Z2758,Z7516,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z306 7),Z4394,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1073,(R (R Z5667 u42 42) u106 106),Z1073,Z1073⟩,⟨Z1914,Z6886,Z1914,Z1914⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7732 u52 52),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),Z4686,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1235,Z6014,Z1235,Z1235⟩,⟨Z2250,(R Z7032 u52 52),Z2250,Z2250⟩,Z3390⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5269 u42 42) u106 106),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1558,Z6506,Z1558,Z1558⟩,⟨(R u121 Z2542 121),(R (R Z7255 u28 28) u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4206,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z909,Z5504,Z909,Z909⟩,⟨Z1788,Z6806,Z1788,Z1788⟩,⟨(R u56 Z2826 56),(R Z7586 u52 52),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z329 71),Z4494,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1112,(R Z5717 u107 107),Z1112,Z1112⟩,⟨(R u104 Z1963 104),Z6906,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u127 Z3243 127),(R Z7765 u28 28),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4946 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1341,(R Z6130 u28 28),Z1341,Z1341⟩,⟨(R Z2321 u61 61),Z7120,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3469⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5317 u42 42) u90 90) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1594 127),Z6642,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2607,Z7320,Z2607,Z2607⟩,Z3727⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R (R Z4274 u42 42) u90 90) u106 106),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z964 u84 84),(R (R Z5549 u42 42) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1841 u40 40) u52 52),Z6832,(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨(R u57 Z2945 57),(R Z7616 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4562 u42 42) u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),(R (R Z5769 u42 42) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),Z6948,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7829,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z599,(R (R Z5019 u42 42) u106 106),Z599,Z599⟩,⟨Z1384,Z6298,Z1384,Z1384⟩,⟨Z2401,Z7169,Z2401,Z2401⟩,Z3524⟩,⟨⟨(R Z783 u12 12),(R Z5366 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1651,Z6724,Z1651,Z1651⟩,⟨Z2647,Z7419,Z2647,Z2647⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3806,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u76 Z790 76),(R (R (R Z5374 u42 42) u90 90) u106 106),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1656 u94 94),Z6733,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2658,Z7436,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4280 u90 90) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z971 20),(R (R Z5588 u42 42) u106 106),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1848,Z6838,Z1848,Z1848⟩,⟨(R u121 Z2952 121),Z7636,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z387,(R (R Z4571 u42 42) u106 106),Z387,Z387⟩,⟨(R u71 Z1158 71),(R (R Z5777 u42 42) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2058 104),Z6959,(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3319⟩,⟨⟨Z628,(R Z5195 u90 90),Z628,Z628⟩,⟨Z1390,Z6334,Z1390,Z1390⟩,⟨(R Z2427 u63 63),Z7187,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z819 1),(R (R Z5433 u42 42) u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1703 65),Z6761,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7494,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z291,Z4344,Z291,Z291⟩,⟨Z1051,Z5626,Z1051,Z1051⟩,⟨Z1873,(R Z6861 u52 52),Z1873,Z1873⟩,⟨(R u57 Z3033 57),Z7708,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z446,Z4635,Z446,Z446⟩,⟨(R u56 Z1197 56),Z5958,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2126 121),(R Z6992 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3372⟩,⟨⟨(R u46 Z656 46),Z5239,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1484,Z6434,Z1484,Z1484⟩,⟨(R u104 Z2497 104),(R Z7225 u52 52),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4082 u42 42) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z869,(R (R Z5471 u42 42) u106 106),Z869,Z869⟩,⟨(R Z1759 u106 106),Z6789,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2769 u125 125),Z7535,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4434 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,Z5682,Z1079,Z1079⟩,⟨Z1924,(R Z6891 u28 28),Z1924,Z1924⟩,⟨Z3117,(R Z7745 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4927 u42 42) u106 106),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u121 Z1274 121),Z6046,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2285,Z7070,Z2285,Z2285⟩,Z3422⟩,⟨⟨(R u7 Z707 7),(R (R Z5275 u42 42) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1579 u63 63),(R Z6538 u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2551 121),(R Z7290 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4218 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z915 u90 90),Z5524,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1797,Z6811,Z1797,Z1797⟩,⟨Z2863,(R Z7591 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z334,(R (R Z4516 u42 42) u106 106),Z334,Z334⟩,⟨(R Z1123 u94 94),(R (R (R Z5754 u42 42) u106 106) u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1992 7),Z6921,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z3254 127),(R Z7780 u52 52),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z588 76),Z4959,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1363 u28 28),Z6178,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7141,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3500⟩,⟨⟨(R u71 Z746 71),(R Z5334 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1606,Z6698,Z1606,Z1606⟩,⟨Z2613,(R (R Z7360 u28 28) u52 52),Z2613,Z2613⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z797 76),(R (R (R Z5378 u42 42) u90 90) u106 106),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u1 Z1666 1),(R Z6738 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2663,(R Z7446 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4292 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5601,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1854,(R Z6844 u28 28),Z1854,Z1854⟩,⟨(R u121 Z2957 121),(R (R Z7650 u28 28) u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4583 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),(R Z5791 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z2071 104),Z6968,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3325⟩,⟨⟨Z635,(R Z5201 u90 90),Z635,Z635⟩,⟨(R u76 Z1426 76),Z6358,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u127 Z2435 127),Z7195,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),Z5446,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1713,(R Z6769 u28 28),Z1713,Z1713⟩,⟨(R (R Z2741 u54 54) u61 61),Z7503,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z295,Z4362,Z295,Z295⟩,⟨Z1058,(R (R Z5653 u42 42) u106 106),Z1058,Z1058⟩,⟨Z1897,(R Z6867 u52 52),Z1897,Z1897⟩,⟨(R u121 Z3048 121),Z7712,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4654,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1210,Z5978,Z1210,Z1210⟩,⟨Z2196,(R (R Z6999 u28 28) u52 52),Z2196,Z2196⟩,Z3378⟩,⟨⟨(R u46 Z665 46),(R (R Z5248 u42 42) u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6462,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2507,Z7244,Z2507,Z2507⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4090,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z877 20),(R Z5477 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1763 u106 106),Z6795,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u126 Z2806 126),(R Z7562 u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4473 u42 42) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5708 u42 42) u106 106) u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u46 Z1942 46),Z6895,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z3121,(R Z7750 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u76 Z576 76),(R Z4937 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u121 Z1280 121),Z6086,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2289 u106 106) u107 107),Z7092,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3428⟩,⟨⟨(R u7 Z716 7),Z5287,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1583 127),(R (R Z6562 u28 28) u52 52),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7297 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4234,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z926 20),Z5535,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1816 u107 107),Z6818,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u127 Z2869 127),(R Z7596 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z339 7),Z4540,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1128 u94 94),(R (R (R Z5759 u42 42) u106 106) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1997 7),Z6926,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7793,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5002 u42 42) u106 106),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1372,Z6218,Z1372,Z1372⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7150 u52 52),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3509⟩,⟨⟨Z758,(R Z5345 u90 90),Z758,Z758⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6715,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),Z7398,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z801 76),(R Z5390 u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u1 Z1675 1),Z6745,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2695,Z7461,Z2695,Z2695⟩⟩,⟨⟨Z268,Z4318,Z268,Z268⟩,⟨Z1025,(R (R Z5610 u42 42) u106 106),Z1025,Z1025⟩,⟨Z1858,Z6848,Z1858,Z1858⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7683 u52 52),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4592 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),Z5823,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u104 Z2079 104) u120 120),Z6978,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,Z3335⟩,⟨⟨Z646,(R (R Z5212 u42 42) u106 106),Z646,Z646⟩,⟨(R (R Z1442 u84 84) u90 90),Z6386,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2449 u107 107),Z7203,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3574⟩⟩,⟨⟨⟨Z35,Z3898,Z35,Z35⟩,⟨(R u65 Z849 65),Z5458,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1736 u42 42),Z6780,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2749,Z7513,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4384 u42 42) u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1067,(R (R Z5664 u42 42) u106 106),Z1067,Z1067⟩,⟨Z1902,(R Z6881 u52 52),Z1902,Z1902⟩,⟨Z3071,Z7719,Z3071,Z3071⟩⟩,⟨⟨(R Z514 u12 12),Z4674,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5998,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2242,(R Z7014 u52 52),Z2242,Z2242⟩,Z3385⟩,⟨⟨Z683,Z5260,Z683,Z683⟩,⟨Z1553,Z6490,Z1553,Z1553⟩,⟨(R u121 Z2535 121),(R Z7249 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4114,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z881,Z5484,Z881,Z881⟩,⟨Z1770,Z6800,Z1770,Z1770⟩,⟨(R u126 Z2818 126),Z7581,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4483,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1106,(R (R Z5712 u42 42) u106 106),Z1106,Z1106⟩,⟨Z1957,Z6900,Z1957,Z1957⟩,⟨(R u126 Z3204 126),(R (R Z7757 u28 28) u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4943 u90 90) u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6114,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2304 46),Z7100,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3445⟩,⟨⟨(R u7 Z723 7),Z5293,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1590,Z6614,Z1590,Z1590⟩,⟨Z2599,Z7308,Z2599,Z2599⟩,Z3670⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4260 u90 90),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z956,(R (R Z5545 u42 42) u106 106),Z956,Z956⟩,⟨Z1822,(R Z6829 u28 28),Z1822,Z1822⟩,⟨(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),Z7609,(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4556 u42 42) u106 106) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),(R (R Z5764 u42 42) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6940,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7814,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5015 u42 42) u106 106),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1378,Z6266,Z1378,Z1378⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7157,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3519⟩,⟨⟨(R Z779 u12 12),(R Z5355 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1642,Z6720,Z1642,Z1642⟩,⟨Z2644,(R Z7413 u28 28),Z2644,Z2644⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z808,(R Z5406 u90 90),Z808,Z808⟩,⟨(R u65 Z1695 65),(R Z6754 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7484 u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z287,(R (R Z4332 u42 42) u106 106),Z287,Z287⟩,⟨Z1046,(R (R Z5615 u42 42) u106 106),Z1046,Z1046⟩,⟨(R u104 Z1863 104),Z6853,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u57 Z3020 57),(R Z7694 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4599 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u20 Z1183 20),Z5833,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u57 Z2095 57),Z6986,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3352⟩,⟨⟨Z651,Z5227,Z651,Z651⟩,⟨(R (R Z1470 u30 30) u61 61),Z6406,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u104 Z2485 104),Z7219,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4060 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),(R (R Z5466 u42 42) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1744,Z6784,Z1744,Z1744⟩,⟨Z2761,Z7518,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z308 7),Z4399,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1074,(R (R Z5668 u42 42) u106 106),Z1074,Z1074⟩,⟨Z1919,Z6887,Z1919,Z1919⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7737 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z519,Z4688,Z519,Z519⟩,⟨(R u57 Z1239 57),Z6018,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2259,Z7045,Z2259,Z2259⟩,Z3412⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5270 u42 42) u106 106),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1565,Z6518,Z1565,Z1565⟩,⟨(R u121 Z2544 121),(R Z7263 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4211,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5511 u42 42) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1789,Z6807,Z1789,Z1789⟩,⟨(R u56 Z2832 56),Z7587,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z330 71),Z4498,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1114,(R Z5723 u107 107),Z1114,Z1114⟩,⟨(R u104 Z1966 104),(R Z6915 u52 52),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u127 Z3244 127),(R (R Z7766 u28 28) u52 52),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4947 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1353,Z6138,Z1353,Z1353⟩,⟨Z2332,Z7121,Z2332,Z2332⟩,Z3470⟩,⟨⟨(R u71 Z739 71),(R Z5321 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1595 127),(R Z6646 u52 52),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2608,(R Z7322 u28 28),Z2608,Z2608⟩,Z3729⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4275 u42 42) u90 90) u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z966 u84 84),(R Z5551 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1843 u40 40) u52 52),Z6833,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u57 Z2946 57),Z7627,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4564 u42 42) u106 106),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1145 7),(R (R Z5770 u42 42) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),Z6950,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3302 126),(R Z7838 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z609,(R Z5021 u107 107),Z609,Z609⟩,⟨Z1385,Z6306,Z1385,Z1385⟩,⟨Z2402,(R Z7170 u52 52),Z2402,Z2402⟩,Z3525⟩,⟨⟨(R Z784 u12 12),(R Z5367 u90 90),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1652,Z6725,Z1652,Z1652⟩,⟨Z2648,(R Z7421 u52 52),Z2648,Z2648⟩,Z3789⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35752 ok35752)
