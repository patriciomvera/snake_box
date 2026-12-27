import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s38605 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 891820484667686980) (lf 57349)) (node (lf 1318945) (lf 954862082686615580) (lf 1318945) (lf 1318945)) (node (lf 69823216705591) (lf 9371999931821271629878) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424664121374) (lf 7305766411889671651336) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 9731907717) (lf 136351522545716) (lf 9731907717) (lf 9731907717)) (node (lf 11745419427) (lf 1053967664244621340) (lf 11745419427) (lf 11745419427)) (node (lf 8412670170696942895236) (lf 136354072313920) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712081639) (lf 8781505939988143390732) (lf 16712081639) (lf 16712081639))) (node (node (lf 10805715081) (lf 136354743484423) (lf 10805715081) (lf 10805715081)) (node (lf 3288719399) (lf 8634112148975479734316) (lf 3288719399) (lf 3288719399)) (node (lf 44535388872717) (lf 8486457149184428113996) (lf 44535388872717) (lf 44535388872717)) (node (lf 9372022478413690945710) (lf 891795195900248086) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1677910037) (lf 9371783742546483036184) (lf 1677910037) (lf 1677910037)) (node (lf 828761849185206420) (lf 8634112153373526245428) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8855446076609772716176) (lf 1117024664016519264) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3293449) (lf 7674737337554715590692) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335429) (lf 112159246352395) (lf 1335429) (lf 1335429)) (node (lf 1008894837821472912) (lf 136351656099868) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4362584112) (lf 1117002671233499194) (lf 4362584112) (lf 4362584112)) (node (lf 6778806307) (lf 828743704692031500) (lf 6778806307) (lf 6778806307))) (node (node (lf 42333143932933) (lf 136351924568071) (lf 42333143932933) (lf 42333143932933)) (node (lf 11879620745) (lf 8043600165833586163756) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453701) (lf 136355146186816) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117024664420122824) (lf 7305604288900155785236) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 12013707411) (lf 954846689523630104) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 900818886352961588) (lf 12819226791) (lf 12819226791)) (node (lf 5436465223) (lf 1144050658485190732) (lf 5436465223) (lf 5436465223)) (node (lf 64877763379250) (lf 855785094605422618) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 101715094446217) (lf 1117002668951797784) (lf 101715094446217) (lf 101715094446217)) (node (lf 7010591510958326464662) (lf 900819985864589366) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5704818709) (lf 1117024664687607914) (lf 5704818709) (lf 5704818709)) (node (lf 3227925) (lf 936839988267057190) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409392645) (lf 4295196683) (lf 1409392645) (lf 1409392645)) (node (lf 15235113123) (lf 981894675969933340) (lf 15235113123) (lf 15235113123)) (node (lf 14161633475) (lf 8855464078357723643962) (lf 14161633475) (lf 14161633475)) (node (lf 6778798148) (lf 6125012663782550487052) (lf 6778798148) (lf 6778798148))) (node (node (lf 647215) (lf 16644137024) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 8265042159511796252716) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027399365) (lf 8855392028460266979400) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 936849887495585812) (lf 1957999) (lf 1957999))) (node (node (lf 83417800140907063963435012) (lf 9371720692151699734552) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174686381) (lf 8855337974269622157364) (lf 16174686381) (lf 16174686381)) (node (lf 53331750412365) (lf 1117019165652992084) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712130791) (lf 7010528447911373914144) (lf 16712130791) (lf 16712130791))) (node (node (lf 120409073868947) (lf 8486511163792654336024) (lf 120409073868947) (lf 120409073868947)) (node (lf 1116994424628740248) (lf 9371846809433940754486) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 6375923735) (lf 828743704423596040) (lf 6375923735) (lf 6375923735)) (node (lf 3195173) (lf 8781505959779352690736) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7231862348606289805445) (lf 900814488306286599) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148121765) (lf 1053958868151468060) (lf 12148121765) (lf 12148121765)) (node (lf 117111478853827) (lf 1144024264971190336) (lf 117111478853827) (lf 117111478853827)) (node (lf 16577847527) (lf 720652912501719052) (lf 16577847527) (lf 16577847527))) (node (node (lf 7600842271574581133446) (lf 981901273039798279) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26391299309604) (lf 9371900847131911159852) (lf 26391299309604) (lf 26391299309604)) (node (lf 129206509478091) (lf 8486529204579442917448) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507192090799) (lf 7305649325995941199894) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1237015) (lf 8264961083723387158552) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 8412697181293080428596) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573321) (lf 9371981937213971415130) (lf 123709085573321) (lf 123709085573321)) (node (lf 140204243271870) (lf 7674737335355692335136) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214846491) (lf 1144050654995529752) (lf 2214846491) (lf 2214846491)) (node (lf 102816351084699) (lf 9371927874227233570870) (lf 102816351084699) (lf 102816351084699)) (node (lf 51683154083866) (lf 7231862342004387381256) (lf 51683154083866) (lf 51683154083866)) (node (lf 3211569) (lf 108863999950918) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548869) (lf 3342673) (lf 548869) (lf 548869)) (node (lf 35736342732817) (lf 1035926877187244060) (lf 35736342732817) (lf 35736342732817)) (node (lf 140200551866551) (lf 954865381221597242) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332689952801) (lf 7305793433487435923464) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 13490135177) (lf 900819990092513334) (lf 13490135177) (lf 13490135177)) (node (lf 15503581351) (lf 1053968763756265500) (lf 15503581351) (lf 15503581351)) (node (lf 5302198343) (lf 1080987063388209216) (lf 5302198343) (lf 5302198343)) (node (lf 2040039) (lf 891789698342109196) (lf 2040039) (lf 2040039))) (node (node (lf 14027071633) (lf 136354877988966) (lf 14027071633) (lf 14027071633)) (node (lf 4228243499) (lf 9372026947921477763116) (lf 4228243499) (lf 4228243499)) (node (lf 43985633050636) (lf 1117012568046256204) (lf 43985633050636) (lf 43985633050636)) (node (lf 7584202800) (lf 6272613645666841002010) (lf 7584202800) (lf 7584202800))) (node (node (lf 18143619751945) (lf 1026904284635594776) (lf 18143619751945) (lf 18143619751945)) (node (lf 531458844581576726) (lf 8855491096656953032756) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 745555) (lf 8855473108646722584676) (lf 745555) (lf 745555)) (node (lf 3244301) (lf 855785095410728998) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597575) (lf 819738704393715736) (lf 1597575) (lf 1597575)) (node (lf 123156108083344) (lf 981886979388424220) (lf 123156108083344) (lf 123156108083344)) (node (lf 1597507) (lf 1117004870256787514) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 7453151215494289850380) (lf 15504023779) (lf 15504023779))) (node (node (lf 81000834017446539126980612) (lf 1144016569262653498) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589961) (lf 1116992774689177644) (lf 12416589961) (lf 12416589961)) (node (lf 44535120453641) (lf 8043699260418551283784) (lf 44535120453641) (lf 44535120453641)) (node (lf 60480320979018) (lf 6272613642368306118676) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 14161207443) (lf 136349642620952) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 1026919677798383668) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 9371927890719907987540) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 8781505947684724785178) (lf 1859795) (lf 1859795))) (node (node (lf 828746454143238280) (lf 8265096191712208519192) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651826838) (lf 1026920777310011446) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295908500) (lf 5682227753418909384712) (lf 14295908500) (lf 14295908500)) (node (lf 3293463) (lf 1071957877793341482) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630683653) (lf 119852807454731) (lf 4630683653) (lf 4630683653)) (node (lf 55528357404707) (lf 1053952271081603100) (lf 55528357404707) (lf 55528357404707)) (node (lf 46734143692867) (lf 9371981919621785370682) (lf 46734143692867) (lf 46734143692867)) (node (lf 15369789637) (lf 7231817308207136849932) (lf 15369789637) (lf 15369789637))) (node (node (lf 1302673) (lf 918844284475113544) (lf 1302673) (lf 1302673)) (node (lf 129205167055019) (lf 1117002670293975084) (lf 129205167055019) (lf 129205167055019)) (node (lf 936859236700815496) (lf 8412697192288196706376) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826572574823) (lf 5903651740395191353366) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117108257235091) (lf 7379508360984463310872) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691421747) (lf 8486421107193269551156) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418185) (lf 9371999948313946046548) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577781943) (lf 8781442900588476366880) (lf 16577781943) (lf 16577781943))) (node (node (lf 981886983751221386) (lf 9371954879332323426328) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 32439015923739) (lf 8043735279319965663286) (lf 32439015923739) (lf 32439015923739)) (node (lf 696345) (lf 7305586267904576503816) (lf 696345) (lf 696345)) (node (lf 3162407) (lf 882809992917844030) (lf 3162407) (lf 3162407)))) (node (node (node (lf 319495) (lf 136350984929287) (lf 319495) (lf 319495)) (node (lf 15369412773) (lf 1026940568519524380) (lf 15369412773) (lf 15369412773)) (node (lf 117111747322053) (lf 1008922871206674496) (lf 117111747322053) (lf 117111747322053)) (node (lf 15503777959) (lf 7305676342096147333132) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288473613) (lf 136353670029396) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292645) (lf 8855419034664868462636) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410416439491) (lf 9371972920119112007752) (lf 120410416439491) (lf 120410416439491)) (node (lf 140203773485287) (lf 828755799991205910) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 87421443301523) (lf 8855256894083166552088) (lf 87421443301523) (lf 87421443301523)) (node (lf 12550824099) (lf 9371927873127721943092) (lf 12550824099) (lf 12550824099)) (node (lf 114912724066449) (lf 1144050659424714842) (lf 114912724066449) (lf 114912724066449)) (node (lf 3162371) (lf 7305658340891777351716) (lf 3162371) (lf 3162371))) (node (node (lf 2080595991) (lf 94562295316508) (lf 2080595991) (lf 2080595991)) (node (lf 1482925) (lf 8855446061760190873654) (lf 1482925) (lf 1482925)) (node (lf 14698561738) (lf 7305658325498614562824) (lf 14698561738) (lf 14698561738)) (node (lf 3162431) (lf 1071971072872398928) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548875) (lf 3318163) (lf 548875) (lf 548875)) (node (lf 53330676293649) (lf 837769590141796380) (lf 53330676293649) (lf 53330676293649)) (node (lf 140200551833759) (lf 136351924617274) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843360) (lf 936823495592640520) (lf 1843360) (lf 1843360))) (node (node (lf 352267) (lf 102258876825611) (lf 352267) (lf 352267)) (node (lf 12416508069) (lf 1144046255204073500) (lf 12416508069) (lf 12416508069)) (node (lf 6912860231) (lf 1053967664244621376) (lf 6912860231) (lf 6912860231)) (node (lf 1974501) (lf 6493929535256949604372) (lf 1974501) (lf 1974501))) (node (node (lf 1543675923) (lf 136355549077616) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 8043600170231632674868) (lf 7449600047) (lf 7449600047)) (node (lf 114912724033677) (lf 8486529206778466173004) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194289) (lf 7305631313796454940698) (lf 16175194289) (lf 16175194289))) (node (node (lf 88520954929301) (lf 1143997876692058136) (lf 88520954929301) (lf 88520954929301)) (node (lf 135802505339063) (lf 1144050656874577972) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295916739) (lf 1117021365750022244) (lf 14295916739) (lf 14295916739)) (node (lf 3162383) (lf 936849888703545382) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 1008889888475185176) (lf 1335443) (lf 1335443)) (node (lf 2886000675) (lf 119852807749660) (lf 2886000675) (lf 2886000675)) (node (lf 6644359235) (lf 9371900854828492554298) (lf 6644359235) (lf 6644359235)) (node (lf 15772475619) (lf 5682272791614206427148) (lf 15772475619) (lf 15772475619))) (node (node (lf 112711552835717) (lf 119852807749643) (lf 112711552835717) (lf 112711552835717)) (node (lf 828759099600830600) (lf 1116994973712465964) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 4899512329) (lf 8633995070778330677320) (lf 4899512329) (lf 4899512329)) (node (lf 131407411962059) (lf 7231844334202947633172) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1220629) (lf 7379472332187444281368) (lf 1220629) (lf 1220629)) (node (lf 62126769446957) (lf 136351521964084) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449862223) (lf 1117015867118059604) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 936833391197290522) (lf 2023543) (lf 2023543))) (node (node (lf 50031738724379) (lf 9371900836136794882072) (lf 50031738724379) (lf 50031738724379)) (node (lf 136901614297269) (lf 7822320307239519846454) (lf 136901614297269) (lf 136901614297269)) (node (lf 778323) (lf 6493884492663606050824) (lf 778323) (lf 778323)) (node (lf 3277083) (lf 7305793452179133595690) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074084997) (lf 16643227655) (lf 11074084997) (lf 11074084997)) (node (lf 55528894275589) (lf 1026932871938015260) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042021443) (lf 918844280247222336) (lf 55531042021443) (lf 55531042021443)) (node (lf 56631493189671) (lf 6051252709085342334988) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433739) (lf 1035937874518523976) (lf 1433739) (lf 1433739)) (node (lf 8633913991695816810634) (lf 8633995055385167888428) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 58829979623499) (lf 1117012567777820744) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324327) (lf 6493974572352735019030) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117110136316053) (lf 8633886957998994522136) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959873587) (lf 8265096207105371308084) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192777) (lf 8412724223781565628506) (lf 62128917192777) (lf 62128917192777)) (node (lf 2089087) (lf 101165807943712) (lf 2089087) (lf 2089087))) (node (node (lf 15944730714125) (lf 1117018062114816024) (lf 15944730714125) (lf 15944730714125)) (node (lf 32438948806682) (lf 8855392018564662329398) (lf 32438948806682) (lf 32438948806682)) (node (lf 6510256201) (lf 693629115714191368) (lf 6510256201) (lf 6510256201)) (node (lf 3309863) (lf 104465953439806) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 819754091852234763) (lf 1368199) (lf 1368199)) (node (lf 8412526040113556504708) (lf 1144034160575987740) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853765) (lf 1080980466318344256) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805726941383) (lf 855785093665898508) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5435957257) (lf 136354072715354) (lf 5435957257) (lf 5435957257)) (node (lf 95119232770189) (lf 8855446056262632734764) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634004080183119200394) (lf 9371981927318366765128) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203773485231) (lf 882806692101259286) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6715326495144419672198) (lf 7379535382582227583000) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3557179428) (lf 8855446060660679245876) (lf 3557179428) (lf 3557179428)) (node (lf 132506252353737) (lf 9371972933313251541088) (lf 132506252353737) (lf 132506252353737)) (node (lf 3260675) (lf 882806693040783396) (lf 3260675) (lf 3260675))) (node (node (lf 6375596055) (lf 981879282806915100) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244527) (lf 8634103147273783115830) (lf 35738356244527) (lf 35738356244527)) (node (lf 120410617757850) (lf 855785093397463048) (lf 120410617757850) (lf 120410617757850)) (node (lf 3342661) (lf 882809986878046270) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87046201075363972919787536) (lf 954863182198259740) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1144019321196232862) (lf 8412616119798322495546) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1859683) (lf 6051198665889813790732) (lf 1859683) (lf 1859683))) (node (node (lf 1400971) (lf 981886982677020730) (lf 1400971) (lf 1400971)) (node (lf 1450151) (lf 8412526040109193527340) (lf 1450151) (lf 1450151)) (node (lf 1035937878814244998) (lf 1053968763756265536) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16712081609) (lf 6125012668180596998164) (lf 16712081609) (lf 16712081609))) (node (node (lf 5570224147) (lf 139654620864638) (lf 5570224147) (lf 5570224147)) (node (lf 16040468655) (lf 1116992775226048564) (lf 16040468655) (lf 16040468655)) (node (lf 112713499443340) (lf 8634112166567665778764) (lf 112713499443340) (lf 112713499443340)) (node (lf 974899) (lf 7305658335394219212826) (lf 974899) (lf 974899))) (node (node (lf 101715631349911) (lf 8412616101106624823320) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015642742935) (lf 8264979114614571089974) (lf 105015642742935) (lf 105015642742935)) (node (lf 981901281160872082) (lf 1144050660095803492) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293455) (lf 8781505954281794551846) (lf 3293455) (lf 3293455)))) (node (node (node (lf 872488965) (lf 1143997877564981272) (lf 872488965) (lf 872488965)) (node (lf 12013838499) (lf 16643522588) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 8412724206189379584058) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 6493929530858903093260) (lf 15772442787) (lf 15772442787))) (node (node (lf 918828891447050372) (lf 126450682822667) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 90067113590792198824411146) (lf 136350985093164) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 110514274869385) (lf 8265096218100487585864) (lf 110514274869385) (lf 110514274869385)) (node (lf 130857656139946) (lf 828759098391920660) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 46732801155093) (lf 8412490000317058220056) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124835161333678096) (lf 8265042163909842763828) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 13893198023) (lf 1117018066141347924) (lf 13893198023) (lf 13893198023)) (node (lf 974951) (lf 828753601639006240) (lf 974951) (lf 974951))) (node (node (lf 85232590831888008332066826) (lf 8855419023669752184856) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416622745) (lf 8486403093894271664182) (lf 12416622745) (lf 12416622745)) (node (lf 778263) (lf 5534689829625983565832) (lf 778263) (lf 778263)) (node (lf 3244321) (lf 936849889374634032) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221601413) (lf 810742494416699403) (lf 13221601413) (lf 13221601413)) (node (lf 12148056227) (lf 1144026463994478620) (lf 12148056227) (lf 12148056227)) (node (lf 55531042086981) (lf 1035937872303685696) (lf 55531042086981) (lf 55531042086981)) (node (lf 531485236082262054) (lf 7010483400919983849484) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 1695879) (lf 136352864723016) (lf 1695879) (lf 1695879)) (node (lf 26941055131685) (lf 8412670155297269645356) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291179273090748661770) (lf 8634085142770878251080) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110621361574202983892762670) (lf 720658410059857942) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 954862087250813074) (lf 6863008534118911098904) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3959840787) (lf 8855392017465150701620) (lf 3959840787) (lf 3959840787)) (node (lf 101553901350691461298454544) (lf 8855464095949909688410) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 69826907979838) (lf 7305793446681575456800) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 17594132414476) (lf 9371981900930087698456) (lf 17594132414476) (lf 17594132414476)) (node (lf 12550758555) (lf 8412697182392592056374) (lf 12550758555) (lf 12550758555)) (node (lf 1549291054011318296) (lf 7674566185375712411656) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3244331) (lf 936856486981271620) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79791760533807327459983364) (lf 900818890580885556) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10846928735012479320070) (lf 1080987063388209180) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377182341) (lf 1026940568519524416) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175128805) (lf 101164465766412) (lf 16175128805) (lf 16175128805))) (node (node (lf 9731940489) (lf 136354475016203) (lf 9731940489) (lf 9731940489)) (node (lf 11611185293) (lf 8634103141776224976940) (lf 11611185293) (lf 11611185293)) (node (lf 1679437) (lf 1117024662405906504) (lf 1679437) (lf 1679437)) (node (lf 9372026984762366017710) (lf 7305766419586253045782) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 819742003734659206) (lf 8486340027006813945880) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12148170917) (lf 8634103146174271488052) (lf 12148170917) (lf 12148170917)) (node (lf 8265082710607389065360) (lf 9371981940512506298464) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3178761) (lf 7231979450987862016036) (lf 3178761) (lf 3178761))) (node (node (lf 12819112095) (lf 136350984929308) (lf 12819112095) (lf 12819112095)) (node (lf 35738356211743) (lf 8855473083357955145782) (lf 35738356211743) (lf 35738356211743)) (node (lf 6376087631) (lf 936849886690279432) (lf 6376087631) (lf 6376087631)) (node (lf 3162443) (lf 8781541996272953114686) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 936857580453101638) (lf 90117)) (node (lf 53330676293663) (lf 981883680853491740) (lf 53330676293663) (lf 53330676293663)) (node (lf 69823216705567) (lf 1117024661197946934) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843297) (lf 7674701293364533772296) (lf 1843297) (lf 1843297))) (node (node (lf 10268778629) (lf 136351522578484) (lf 10268778629) (lf 10268778629)) (node (lf 12282290339) (lf 1080989262411497500) (lf 12282290339) (lf 12282290339)) (node (lf 8412670172895966150788) (lf 1026943867054456896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175128777) (lf 7305793435686459179020) (lf 16175128777) (lf 16175128777))) (node (node (lf 11879456905) (lf 136354743771236) (lf 11879456905) (lf 11879456905)) (node (lf 4228259887) (lf 1117019162968637484) (lf 4228259887) (lf 4228259887)) (node (lf 43985633099844) (lf 8634031101774372962380) (lf 43985633099844) (lf 43985633099844)) (node (lf 1974385) (lf 936831192174034966) (lf 1974385) (lf 1974385))) (node (node (lf 18143619768329) (lf 900803493190172696) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499191) (lf 8855473082258443518004) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 9372026976508780085344) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 828755801064947750) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597573) (lf 83572212072472) (lf 1597573) (lf 1597573)) (node (lf 123156108132504) (lf 1144014369366392860) (lf 123156108132504) (lf 123156108132504)) (node (lf 4362584096) (lf 9371846811632964010042) (lf 4362584096) (lf 4362584096)) (node (lf 7181492323) (lf 7010429357724455305228) (lf 7181492323) (lf 7181492323))) (node (node (lf 42334217805837) (lf 136351925198906) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450149) (lf 8412535047308448284716) (lf 1450149) (lf 1450149)) (node (lf 4899528773) (lf 136355548889152) (lf 4899528773) (lf 4899528773)) (node (lf 1925227) (lf 7674539170375017906196) (lf 1925227) (lf 1925227))) (node (node (lf 14161191059) (lf 981868287690506264) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 954862082686713908) (lf 16040452263) (lf 16040452263)) (node (lf 6376005711) (lf 8265123246295321624660) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 882806692369694746) (lf 2023651) (lf 2023651))) (node (node (lf 6789122479188201341064) (lf 9371846792941266337816) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653869361651925158) (lf 954863182198341686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 46734747664404) (lf 1144050660498456682) (lf 46734747664404) (lf 46734747664404)) (node (lf 3277077) (lf 7305703380186586021930) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 9328656412) (lf 2483134469) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 1008916274136809500) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235375299) (lf 1117018064396517434) (lf 15235375299) (lf 15235375299)) (node (lf 6778798116) (lf 6272586616372495335436) (lf 6778798116) (lf 6778798116))) (node (node (lf 81605370723245044590002182) (lf 139647305891904) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204227498147) (lf 8412616112101741101100) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912455598217) (lf 1117009269242888264) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856929895) (lf 855765299369590804) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 83418980732527781374738436) (lf 6715425574329711493144) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16174686353) (lf 1117002670830846004) (lf 16174686353) (lf 16174686353)) (node (lf 62127843434573) (lf 9371981933915436531796) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712130743) (lf 7305676353091263610912) (lf 16712130743) (lf 16712130743))) (node (node (lf 837756402512576650) (lf 8634085116382599184408) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1531963) (lf 7822338321638029361206) (lf 1531963) (lf 1531963)) (node (lf 531476438579724310) (lf 5903633718300100444168) (lf 531476438579724310) (lf 531476438579724310)) (node (lf 3227941) (lf 7305793455477668479024) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 900814492802809900) (lf 1105927) (lf 1105927)) (node (lf 11611185285) (lf 136353669611548) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289283) (lf 954875276826345536) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911047) (lf 828752500785184780) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187857) (lf 1008922871206674439) (lf 1187857) (lf 1187857)) (node (lf 26391299309580) (lf 8265123224305089069100) (lf 26391299309580) (lf 26391299309580)) (node (lf 120410282221763) (lf 8634103157169387765832) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203907735783) (lf 828753600967917590) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 30238650343447) (lf 8412535036313332006936) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550856883) (lf 8486484157588052852788) (lf 12550856883) (lf 12550856883)) (node (lf 132506252353743) (lf 1117021365078933594) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114775742) (lf 891800693458386976) (lf 17114775742) (lf 17114775742))) (node (node (lf 2214846487) (lf 810742494416699420) (lf 2214846487) (lf 2214846487)) (node (lf 855786745484361882) (lf 8412724203990356328502) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 50033282596890) (lf 7305649318299359805448) (lf 50033282596890) (lf 50033282596890)) (node (lf 3244337) (lf 1071965575314260038) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548871) (lf 3227993) (lf 548871) (lf 548871)) (node (lf 53328528777233) (lf 1053941275965161500) (lf 53328528777233) (lf 53328528777233)) (node (lf 140200551866543) (lf 981886979388473402) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510223393) (lf 7674728314962298044424) (lf 6510223393) (lf 6510223393))) (node (node (lf 7379382255801213173892) (lf 136351656763446) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15503646887) (lf 136354877718556) (lf 15503646887) (lf 15503646887)) (node (lf 56630151028807) (lf 136354475016256) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892553) (lf 936825694615896076) (lf 1892553) (lf 1892553))) (node (node (lf 14027202705) (lf 136354877718539) (lf 14027202705) (lf 14027202705)) (node (lf 7449468971) (lf 1144050656337707052) (lf 7449468971) (lf 7449468971)) (node (lf 114912724082885) (lf 8486511192379956658252) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129789599792) (lf 828750302701420570) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 2214797333) (lf 1035911484024553496) (lf 2214797333) (lf 2214797333)) (node (lf 101717107957911) (lf 1117021362528796724) (lf 101717107957911) (lf 101717107957911)) (node (lf 680003) (lf 1117019166726733924) (lf 680003) (lf 680003)) (node (lf 3260685) (lf 882806693175001126) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204363) (lf 837753102903230488) (lf 1204363) (lf 1204363)) (node (lf 1335331) (lf 136351924568092) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 8265096210403906191418) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 7674512144379207122956) (lf 15772459235) (lf 15772459235))) (node (node (lf 81000834017453136398098442) (lf 109960223064128) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1515697) (lf 9371765739143089799212) (lf 1515697) (lf 1515697)) (node (lf 4899528713) (lf 8265060189303468556360) (lf 4899528713) (lf 4899528713)) (node (lf 60480320978986) (lf 6493974571253223391252) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 12013756563) (lf 1143997876691763224) (lf 12013756563) (lf 12013756563)) (node (lf 35737416622125) (lf 1035926877187342388) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449731147) (lf 8412724220483030745172) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 7305793443383040573466) (lf 1859763) (lf 1859763))) (node (node (lf 828750302635278472) (lf 8412670144302153367576) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076653868811560468630) (lf 1035927976698970166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 117112082825364) (lf 5903588682303826657288) (lf 117112082825364) (lf 117112082825364)) (node (lf 3162395) (lf 7231979454286396899370) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630814725) (lf 123151744991243) (lf 4630814725) (lf 4630814725)) (node (lf 55528894275619) (lf 1080973869248479260) (lf 55528894275619) (lf 55528894275619)) (node (lf 55530236715075) (lf 1117021362931449914) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369543845) (lf 7305604284502109274124) (lf 15369543845) (lf 15369543845))) (node (node (lf 1433745) (lf 981894679258415176) (lf 1433745) (lf 1433745)) (node (lf 129205167022243) (lf 9371846803936382615596) (lf 129205167022243) (lf 129205167022243)) (node (lf 1663051) (lf 8486484168583169130568) (lf 1663051) (lf 1663051)) (node (lf 62129856897071) (lf 6272586621870053474326) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117110136283283) (lf 7822230218754297856024) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 8633995059783214399540) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192781) (lf 1117024663211212884) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144050661371723958) (lf 855785095008075808) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 8043618172539877081226) (lf 8486529178191163850776) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34088820293674) (lf 8412670160794827784246) (lf 34088820293674) (lf 34088820293674)) (node (lf 794697) (lf 675614717204676616) (lf 794697) (lf 794697)) (node (lf 3211559) (lf 891817192172601406) (lf 3211559) (lf 3211559)))) (node (node (node (lf 581639) (lf 136350985674796) (lf 581639) (lf 581639)) (node (lf 15369281669) (lf 1035947767908483100) (lf 15369281669) (lf 15369281669)) (node (lf 125907840344261) (lf 1026937269984591936) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526599) (lf 7453250294686092181516) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5435957261) (lf 136353670062164) (lf 5435957261) (lf 5435957261)) (node (lf 11879686315) (lf 1117012565898772524) (lf 11879686315) (lf 11879686315)) (node (lf 129207314800843) (lf 8634112164368642523208) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411994831) (lf 828759098526138390) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 100615582834835) (lf 1116992773347000344) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550824083) (lf 8412724202890844700724) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353741) (lf 8634103170363527299168) (lf 132506252353741) (lf 132506252353741)) (node (lf 3187075) (lf 7305676355290286866468) (lf 3187075) (lf 3187075))) (node (node (lf 4228112411) (lf 900814488306286620) (lf 4228112411) (lf 4228112411)) (node (lf 12483723436) (lf 1117015865104793654) (lf 12483723436) (lf 12483723436)) (node (lf 14698561690) (lf 6494019600652427411464) (lf 14698561690) (lf 14698561690)) (node (lf 3350935) (lf 130854232637534) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3162479) (lf 286739) (lf 286739)) (node (lf 87045020344130017658339344) (lf 100059853537308) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 860289795624386718) (lf 7527172404258653405242) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101198496) (lf 5534689831825006821388) (lf 15101198496) (lf 15101198496))) (node (node (lf 614411) (lf 102263910039610) (lf 614411) (lf 614411)) (node (lf 11208532105) (lf 139654620758044) (lf 11208532105) (lf 11208532105)) (node (lf 98531217785703672605851654) (lf 1080989262411497536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16711983305) (lf 828744804740546580) (lf 16711983305) (lf 16711983305))) (node (node (lf 1812111379) (lf 136355549110384) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 8264961099116549947444) (lf 11879702699) (lf 11879702699)) (node (lf 114362968260804) (lf 8634103159368411021388) (lf 114362968260804) (lf 114362968260804)) (node (lf 16174948529) (lf 7674566195271317061658) (lf 16174948529) (lf 16174948529))) (node (node (lf 84122774184073) (lf 7822320290746845429784) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107859607) (lf 7379535399074901999670) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916691) (lf 9371999957110039068772) (lf 14295916691) (lf 14295916691)) (node (lf 3211535) (lf 101166210596902) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597587) (lf 1008889888743620632) (lf 1597587) (lf 1597587)) (node (lf 3422871587) (lf 125351036977180) (lf 3422871587) (lf 3422871587)) (node (lf 13356277955) (lf 8412697184591615311930) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 5903633720499123699724) (lf 15504007363) (lf 15504007363))) (node (node (lf 774698310208405636) (lf 119856096297024) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1400875) (lf 900814488306450476) (lf 1400875) (lf 1400875)) (node (lf 5436416009) (lf 8855355999663247949896) (lf 5436416009) (lf 5436416009)) (node (lf 131407411962027) (lf 7305631310497920057364) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 29139004465171) (lf 7527046284777389129752) (lf 29139004465171) (lf 29139004465171)) (node (lf 62126769446929) (lf 7527172400960118521908) (lf 62126769446929) (lf 62126769446929)) (node (lf 14027448523) (lf 8486529211176512684116) (lf 14027448523) (lf 14027448523)) (node (lf 8523800679) (lf 7010501426313609642016) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738740763) (lf 8265123213309972791320) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416639129) (lf 8043681236124437119030) (lf 12416639129) (lf 12416639129)) (node (lf 680007) (lf 7231754255613330292744) (lf 680007) (lf 680007)) (node (lf 3293467) (lf 1071950177185284138) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221568645) (lf 16644104220) (lf 13221568645) (lf 13221568645)) (node (lf 10773132750418740527108) (lf 1035940071326973980) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 46734412161093) (lf 954873077803057216) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 6125039685380314759180) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695883) (lf 1053952273028038728) (lf 1695883) (lf 1695883)) (node (lf 8633913990596238000266) (lf 1117004869317263404) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 58829979639883) (lf 9371927884122838220872) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324303) (lf 828750302432985110) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117110136283269) (lf 8855247886883911794712) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691405347) (lf 8412670159695316156468) (lf 3691405347) (lf 3691405347)) (node (lf 101553310987325458780586000) (lf 8486511200076538052698) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 69826438225983) (lf 7305766425083811184672) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143888187405) (lf 9371972893730832941080) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325107) (lf 1117009268034928694) (lf 12819325107) (lf 12819325107)) (node (lf 6510256153) (lf 6493974564656153624584) (lf 6510256153) (lf 6510256153)) (node (lf 3326247) (lf 1071961177267748926) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1630343) (lf 837768490630152203) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 1026943867054456860) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 136353669611584) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941351) (lf 882806691430170636) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288604689) (lf 1080987063388209159) (lf 3288604689) (lf 3288604689)) (node (lf 11611234445) (lf 1117015864433705004) (lf 11611234445) (lf 11611234445)) (node (lf 8634058124478226456714) (lf 8855491107652069310536) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140203773452495) (lf 891813891356016662) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 711652314142883974) (lf 7527109335172172431384) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3557179412) (lf 1117015864970575924) (lf 3557179412) (lf 3557179412)) (node (lf 123709085524113) (lf 8634112177562782056544) (lf 123709085524113) (lf 123709085524113)) (node (lf 3293443) (lf 936849888569327652) (lf 3293443) (lf 3293443))) (node (node (lf 6375858207) (lf 1026915279751708700) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244511) (lf 8855464076158700388406) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510338139) (lf 882806691161735176) (lf 6510338139) (lf 6510338139)) (node (lf 3162439) (lf 8781532989073698357310) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 123705863954585) (lf 981884780365135900) (lf 123705863954585) (lf 123705863954585)) (node (lf 1144019320927797406) (lf 8486403096093294919738) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6913040483) (lf 6124985642184786214924) (lf 6913040483) (lf 6913040483))) (node (node (lf 1663115) (lf 1008908580441292858) (lf 1663115) (lf 1663115)) (node (lf 12416508041) (lf 8633886968994110799916) (lf 12416508041) (lf 12416508041)) (node (lf 1035941177416278150) (lf 136354877718592) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2040049) (lf 6272586620770541846548) (lf 2040049) (lf 2040049))) (node (node (lf 3025491222364862709779) (lf 774702701744455704) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 11745452199) (lf 7379535397975390371892) (lf 11745452199) (lf 11745452199)) (node (lf 114362968211596) (lf 1117019165116121164) (lf 114362968211596) (lf 114362968211596)) (node (lf 811091) (lf 6494019610548032061466) (lf 811091) (lf 811091))) (node (node (lf 101715094462601) (lf 8486403077401597247512) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802505322663) (lf 8412553067204515938358) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 1117021365884239974) (lf 1744981) (lf 1744981)) (node (lf 3326223) (lf 7453376409769309945894) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409359877) (lf 94560953008139) (lf 1409359877) (lf 1409359877)) (node (lf 11476983971) (lf 139646432968732) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 8486511182484352008250) (lf 13624729795) (lf 13624729795)) (node (lf 8634112179769926238370) (lf 828744804203675660) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 647185) (lf 128652189450304) (lf 647185) (lf 647185)) (node (lf 90068884478223274941366282) (lf 7527172396562072010796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027399367) (lf 8412670170690432434248) (lf 14027399367) (lf 14027399367)) (node (lf 130857655943338) (lf 855785094202769428) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 29139004465157) (lf 8486276976612030644248) (lf 29139004465157) (lf 29139004465157)) (node (lf 11879702701) (lf 8412616116499787612212) (lf 11879702701) (lf 11879702701)) (node (lf 16040714443) (lf 9371972926716181774420) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 7305658338692754096160) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590957989897410068490) (lf 1117012564556595224) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622837) (lf 8633977046484216512566) (lf 16711622837) (lf 16711622837)) (node (lf 581655) (lf 5682263782215928414216) (lf 581655) (lf 581655)) (node (lf 3277089) (lf 101166881685552) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074183301) (lf 819749693805658123) (lf 11074183301) (lf 11074183301)) (node (lf 15369281699) (lf 1008922871206674460) (lf 15369281699) (lf 15369281699)) (node (lf 55531042021381) (lf 1053952271081603136) (lf 55531042021381) (lf 55531042021381)) (node (lf 531481387455791142) (lf 7231844329804901122060) (lf 531481387455791142) (lf 531481387455791142))) (node (node (lf 1433759) (lf 136352864755784) (lf 1433759) (lf 1433759)) (node (lf 26941055131661) (lf 8486457131592242069548) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291233317385855918090) (lf 8855446071655795523656) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507192090855) (lf 6272631657866327261206) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7822230218758660702340) (lf 819738699360550936) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282405043) (lf 1117009267900710964) (lf 12282405043) (lf 12282405043)) (node (lf 114912858317001) (lf 1117018066544001114) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826371108926) (lf 7674728328156437577760) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 15944663597068) (lf 1117021360649748504) (lf 15944663597068) (lf 15944663597068)) (node (lf 105015911276715) (lf 8486484158687564480566) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794139) (lf 720650713478463496) (lf 1794139) (lf 1794139)) (node (lf 3260715) (lf 107764488323140) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9740205138888510980100) (lf 1035926877187244043) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144907794593103878) (lf 136354475016220) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172896167502018) (lf 1035947767908483136) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16711999717) (lf 7231979437793722482700) (lf 16711999717) (lf 16711999717))) (node (node (lf 10805715085) (lf 136354475368544) (lf 10805715085) (lf 10805715085)) (node (lf 792728653582860428) (lf 8855464070661142249516) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388921925) (lf 9372026963314640552008) (lf 44535388921925) (lf 44535388921925)) (node (lf 8855513644349823500462) (lf 855766398881218582) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1253401) (lf 8633913979596758794264) (lf 1253401) (lf 1253401)) (node (lf 12148170901) (lf 8855464075059188760628) (lf 12148170901) (lf 12148170901)) (node (lf 8855378520966094717072) (lf 8855491120846208843872) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3211529) (lf 7305766427282834440228) (lf 3211529) (lf 3211529))) (node (node (lf 10671579287) (lf 1144008871808172060) (lf 10671579287) (lf 10671579287)) (node (lf 69823350956087) (lf 1117019163639726134) (lf 69823350956087) (lf 69823350956087)) (node (lf 8523604059) (lf 101164197330952) (lf 8523604059) (lf 8523604059)) (node (lf 3195211) (lf 936853182406590526) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 155653) (lf 155653)) (node (lf 35736342732825) (lf 1008905279020367900) (lf 35736342732825) (lf 35736342732825)) (node (lf 96114251527134608856825886) (lf 1144050657008795702) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6510338129) (lf 855758702299824136) (lf 6510338129) (lf 6510338129))) (node (node (lf 10268844169) (lf 1144013269854748683) (lf 10268844169) (lf 10268844169)) (node (lf 15503515811) (lf 136354743484444) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172896167501956) (lf 1035951066443415616) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1974503) (lf 7453376395475658784780) (lf 1974503) (lf 1974503))) (node (node (lf 14026940553) (lf 136354743804004) (lf 14026940553) (lf 14026940553)) (node (lf 7449485359) (lf 1117021361991925804) (lf 7449485359) (lf 7449485359)) (node (lf 43985633099788) (lf 1117009269511323724) (lf 43985633099788) (lf 43985633099788)) (node (lf 62129856716849) (lf 6051252716781923729434) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214797335) (lf 954846689523925016) (lf 2214797335) (lf 2214797335)) (node (lf 34638307581975) (lf 1117019163505508404) (lf 34638307581975) (lf 34638307581975)) (node (lf 696403) (lf 1144050659827368032) (lf 696403) (lf 696403)) (node (lf 3178765) (lf 828759099599880230) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204359) (lf 774702701744422923) (lf 1204359) (lf 1204359)) (node (lf 123156108132496) (lf 102258876825628) (lf 123156108132496) (lf 123156108132496)) (node (lf 35738289045536) (lf 7822338323837052616762) (lf 35738289045536) (lf 35738289045536)) (node (lf 6913024067) (lf 7231790286609372577804) (lf 6913024067) (lf 6913024067))) (node (node (lf 80999653353768227677749252) (lf 136351925231674) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1515685) (lf 8486322023603420708908) (lf 1515685) (lf 1515685)) (node (lf 40136939708425) (lf 139654620758080) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076801099) (lf 6051252713483388846100) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10403111059) (lf 1026904284635299864) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 981883680853590068) (lf 16040583343) (lf 16040583343)) (node (lf 7449747535) (lf 8855419056655101018196) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 936849887898239002) (lf 2023635) (lf 2023635))) (node (node (lf 720660063086346376) (lf 8043699234030272217112) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9076653869361651925142) (lf 981884780365217846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 117112149942421) (lf 1144050660901109872) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162391) (lf 891813892698193962) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 109960223064092) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 1026930672914726940) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 9371972912422530613306) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 55531914428452) (lf 828747003226963980) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1187979) (lf 918844280247222279) (lf 1187979) (lf 1187979)) (node (lf 129205167038635) (lf 8486403088396713525292) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490495625) (lf 9371900862525073948744) (lf 13490495625) (lf 13490495625)) (node (lf 69826572574827) (lf 8781505944386189901844) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 83418980840614172431630340) (lf 6862999526919656341528) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1080961229026328720) (lf 9371846808334429126708) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62127843434569) (lf 8855491114249139077204) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114783975) (lf 7305703374689027883040) (lf 17114783975) (lf 17114783975))) (node (node (lf 981871590588432522) (lf 8855446045267516456984) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 34638576115739) (lf 8412634131997808754742) (lf 34638576115739) (lf 34638576115739)) (node (lf 794709) (lf 6493929528659879837704) (lf 794709) (lf 794709)) (node (lf 3309861) (lf 7453376415266868084784) (lf 3309861) (lf 3309861)))) (node (node (node (lf 73735) (lf 1035922479140667403) (lf 73735) (lf 73735)) (node (lf 15369347237) (lf 1144030862041055260) (lf 15369347237) (lf 15369347237)) (node (lf 125907840311491) (lf 1035940071326974016) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911015) (lf 828753600296828940) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140957193) (lf 1008922871206674443) (lf 1140957193) (lf 1140957193)) (node (lf 24741830492172) (lf 8412697176895033917484) (lf 24741830492172) (lf 24741830492172)) (node (lf 129206375243971) (lf 8855464086054305038408) (lf 129206375243971) (lf 129206375243971)) (node (lf 140203907735759) (lf 7305658333195195957270) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3691192343) (lf 8486322012608304431128) (lf 3691192343) (lf 3691192343)) (node (lf 12282388643) (lf 8855419039062914973748) (lf 12282388643) (lf 12282388643)) (node (lf 123709085556937) (lf 1117024663613866074) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114710206) (lf 1071944679627145248) (lf 17114710206) (lf 17114710206))) (node (node (lf 4228128799) (lf 819749693805658140) (lf 4228128799) (lf 4228128799)) (node (lf 1532085) (lf 8486511180285328752694) (lf 1532085) (lf 1532085)) (node (lf 423388398255423514) (lf 7674584199774221926408) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3260721) (lf 936859785516154954) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 155659) (lf 3162463) (lf 155659) (lf 155659)) (node (lf 53330676293661) (lf 136351521865756) (lf 53330676293661) (lf 53330676293661)) (node (lf 140200551866527) (lf 1026922976333267002) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332622835744) (lf 7674737322161552801800) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 106507) (lf 136351656796214) (lf 106507) (lf 106507)) (node (lf 8486322024707295297670) (lf 136355146186780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6912811079) (lf 1144037459110920256) (lf 6912811079) (lf 6912811079)) (node (lf 16712081637) (lf 5682272796012252938260) (lf 16712081637) (lf 16712081637))) (node (node (lf 7674638256168252833928) (lf 136354878021734) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243495) (lf 7379517383576880857140) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082829) (lf 8634085144969901506636) (lf 114912724082829) (lf 114912724082829)) (node (lf 7583957040) (lf 7010483408616565243930) (lf 7583957040) (lf 7583957040))) (node (node (lf 1677893641) (lf 1080947480969347096) (lf 1677893641) (lf 1677893641)) (node (lf 105015777091751) (lf 9371999930721760002100) (lf 105015777091751) (lf 105015777091751)) (node (lf 679955) (lf 9371981942711529554020) (lf 679955) (lf 679955)) (node (lf 3293453) (lf 891813892429758502) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335435) (lf 900803497418096664) (lf 1335435) (lf 1335435)) (node (lf 2617548835) (lf 1144016568389681180) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 8412670162993851039802) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 666609716973174796) (lf 15369789635) (lf 15369789635))) (node (node (lf 112709673787525) (lf 112159514787904) (lf 112709673787525) (lf 112709673787525)) (node (lf 1450121) (lf 7379535393577343860780) (lf 1450121) (lf 1450121)) (node (lf 5436416069) (lf 8412634141893413404744) (lf 5436416069) (lf 5436416069)) (node (lf 60480320782378) (lf 828750302298767380) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 14161240211) (lf 6641602569237720039448) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446959) (lf 1053941275965259828) (lf 62126769446959) (lf 62126769446959)) (node (lf 6375989319) (lf 8486511196778003169364) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 7453376403172240179226) (lf 1728691) (lf 1728691))) (node (node (lf 828750302635262088) (lf 8486457120597125791768) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416639157) (lf 1080963973643763766) (lf 12416639157) (lf 12416639157)) (node (lf 117112082825364) (lf 6051162634893771505672) (lf 117112082825364) (lf 117112082825364)) (node (lf 3195163) (lf 7674701312056231444522) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9463472261) (lf 125351036682251) (lf 9463472261) (lf 9463472261)) (node (lf 55528894341157) (lf 136352864206876) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412128323) (lf 1117024661466382394) (lf 46734412128323) (lf 46734412128323)) (node (lf 125909249589412) (lf 7453178237092054122508) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1695889) (lf 1008916276754251848) (lf 1695889) (lf 1695889)) (node (lf 6862972516324592599178) (lf 8412634126500250615852) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 50033081294923) (lf 8634058121173113978952) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574799) (lf 7010456384819777716246) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 99516071190661) (lf 8264952076524132401176) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557187619) (lf 1117004869854134324) (lf 3557187619) (lf 3557187619)) (node (lf 53331750395921) (lf 9372026969911710318676) (lf 53331750395921) (lf 53331750395921)) (node (lf 16712130745) (lf 891813892027105312) (lf 16712130745) (lf 16712130745))) (node (node (lf 18143888236565) (lf 8634103130781108699160) (lf 18143888236565) (lf 18143888236565)) (node (lf 34088820293658) (lf 8486457137089800208438) (lf 34088820293658) (lf 34088820293658)) (node (lf 794649) (lf 5903651732698609958920) (lf 794649) (lf 794649)) (node (lf 3227943) (lf 909831590682116158) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122439) (lf 136350985707564) (lf 1122439) (lf 1122439)) (node (lf 125905692565637) (lf 1080983764853276700) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713432342661) (lf 1035944469373550656) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143526567) (lf 828759097855049740) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214731785) (lf 1008926169741606923) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292621) (lf 8412724198492798189612) (lf 97318390292621) (lf 97318390292621)) (node (lf 129207314768067) (lf 8855473093253559795784) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411994799) (lf 7305703369191469744150) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 100615985504407) (lf 9371765728147973521432) (lf 100615985504407) (lf 100615985504407)) (node (lf 6863008549520194945170) (lf 8486511179185817124916) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085556881) (lf 8855464099248444571744) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195139) (lf 7305703376888051138596) (lf 3195139) (lf 3195139))) (node (node (lf 6375596059) (lf 918828887084204060) (lf 6375596059) (lf 6375596059)) (node (lf 1564735) (lf 9371954895824997842998) (lf 1564735) (lf 1564735)) (node (lf 14698496154) (lf 7231916385199915925512) (lf 14698496154) (lf 14698496154)) (node (lf 3195205) (lf 7305793463174249873470) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (node (lf 87046200935750735069642768) (lf 900819985864507420) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1144019321196298414) (lf 7822320309438543102010) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15101198496) (lf 5682263784414951669772) (lf 15101198496) (lf 15101198496))) (node (node (lf 1155211) (lf 900822189384204346) (lf 1155211) (lf 1155211)) (node (lf 1368229) (lf 7379508371979579588652) (lf 1368229) (lf 1368229)) (node (lf 927851487757353094) (lf 136354743484480) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2040037) (lf 7305586274501646270484) (lf 2040037) (lf 2040037))) (node (node (lf 1812127763) (lf 139654620758023) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 8486322028001467220020) (lf 11879702695) (lf 11879702695)) (node (lf 936861435992506508) (lf 1117018065604477004) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507124760752) (lf 7305649328194964455450) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 101715094462613) (lf 8043681219631762702360) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802102669463) (lf 7822257256844736544822) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698569923) (lf 1117024664284954724) (lf 14698569923) (lf 14698569923)) (node (lf 3244303) (lf 1071957877524906022) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597603) (lf 136349643497496) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 126450682822684) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 8855419042361449857082) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 6051207673089068548108) (lf 15504007331) (lf 15504007331))) (node (node (lf 918813498284261508) (lf 123151745286155) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 58827831877675) (lf 954857684640202796) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912455614661) (lf 1117004871196311624) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407411765419) (lf 7674566191972782178324) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 29139004497941) (lf 8043555118842196099096) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215908654132681342992) (lf 7822320306140008218676) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448519) (lf 8634103163766457532500) (lf 14027448519) (lf 14027448519)) (node (lf 1040503) (lf 7305649331493499338784) (lf 1040503) (lf 1040503))) (node (node (lf 50031738707987) (lf 8412697165899917639704) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622839) (lf 8265042165009354391606) (lf 16711622839) (lf 16711622839)) (node (lf 778311) (lf 7305541231908302716936) (lf 778311) (lf 778311)) (node (lf 3178785) (lf 855785096081817648) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10000375941) (lf 16643227659) (lf 10000375941) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 1053954470104891420) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55530505183301) (lf 981894675969933376) (lf 55530505183301) (lf 55530505183301)) (node (lf 65427854647335) (lf 6272613637970259607564) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1302663) (lf 1053952273296474184) (lf 1302663) (lf 1302663)) (node (lf 8633913991695749628042) (lf 9371864818334892130348) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 58829979607107) (lf 8412724213885960978504) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324271) (lf 7010483406417541988374) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 810731505810817156) (lf 1116991673835356184) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3691405331) (lf 8486457135990288580660) (lf 3691405331) (lf 3691405331)) (node (lf 101553901283135817486237712) (lf 8855446081551400173658) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 69826908110942) (lf 7674701306558673305632) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 144131132739452940) (lf 8634112137980363456536) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 12819325099) (lf 9371900852629469298742) (lf 12819325099) (lf 12819325099)) (node (lf 5704851481) (lf 828750301493461000) (lf 5704851481) (lf 5704851481)) (node (lf 3162411) (lf 891820490707484740) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 98960341893131) (lf 1122313) (lf 1122313)) (node (lf 56628540137507) (lf 1035951066443415580) (lf 56628540137507) (lf 56628540137507)) (node (lf 117111747289221) (lf 1144030862041055296) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805189808295) (lf 909828289194442764) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436088337) (lf 136354475016199) (lf 5436088337) (lf 5436088337)) (node (lf 97318390243469) (lf 9371954890327439704108) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058123378647646346) (lf 1117021363870974024) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140203773452463) (lf 936849887629803542) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 819738705199775878) (lf 7822257240352062128152) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3557064724) (lf 9371954894725486215220) (lf 3557064724) (lf 3557064724)) (node (lf 132506252353681) (lf 8855473106447699329120) (lf 132506252353681) (lf 132506252353681)) (node (lf 3318163) (lf 101166076379172) (lf 3318163) (lf 3318163))) (node (node (lf 10805829787) (lf 1035922479140667420) (lf 10805829787) (lf 10805829787)) (node (lf 69823350956091) (lf 1117018064128081974) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701915) (lf 891813890416492552) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227975) (lf 7674737351848366751806) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 123705863905425) (lf 1026920777309929500) (lf 123705863905425) (lf 123705863905425)) (node (lf 9371806279240076607646) (lf 8633977048683239768122) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 7181475939) (lf 6272559594774731063308) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155085) (lf 1035930175722176523) (lf 1155085) (lf 1155085)) (node (lf 1515687) (lf 1116991675177533484) (lf 1515687) (lf 1515687)) (node (lf 1035941177349128326) (lf 1144040757645852736) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1974473) (lf 7010456383720266088468) (lf 1974473) (lf 1974473))) (node (node (lf 10134659219) (lf 810731499300290584) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 8264979113515059462196) (lf 12819226795) (lf 12819226795)) (node (lf 1695823) (lf 1117021364139409484) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 7305676349792728727578) (lf 811059) (lf 811059))) (node (node (lf 88520954912905) (lf 8633977029991542095896) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802505322647) (lf 8486340043499488362550) (lf 135802505322647) (lf 135802505322647)) (node (lf 5704933445) (lf 1117024664419172454) (lf 5704933445) (lf 5704933445)) (node (lf 3178773) (lf 7674737338654227218470) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 98959536390155) (lf 2483101701) (lf 2483101701)) (node (lf 15235080355) (lf 918844280247222300) (lf 15235080355) (lf 15235080355)) (node (lf 14161600707) (lf 8855446063959214129210) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 7305586270103599759372) (lf 1876069) (lf 1876069))) (node (node (lf 253963) (lf 16644104256) (lf 253963) (lf 253963)) (node (lf 90068884532267569981440010) (lf 7822320301741961707564) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912455614601) (lf 8486457146985404858440) (lf 114912455614601) (lf 114912455614601)) (node (lf 129207784521898) (lf 882806691967041556) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 46732801187861) (lf 8855211858086892765208) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174686383) (lf 8486403092794760036404) (lf 16174686383) (lf 16174686383)) (node (lf 16040714439) (lf 8634112170965712289876) (lf 16040714439) (lf 16040714439)) (node (lf 974903) (lf 747685505382268960) (lf 974903) (lf 974903))) (node (node (lf 120407194820755) (lf 9371927857734559154200) (lf 120407194820755) (lf 120407194820755)) (node (lf 136901614280857) (lf 8855337975369133785142) (lf 136901614280857) (lf 136901614280857)) (node (lf 6376022087) (lf 5903624711100845686792) (lf 6376022087) (lf 6376022087)) (node (lf 3326241) (lf 7231979457584931782704) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13221666949) (lf 94562295316491) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565667) (lf 1026937269984591900) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926090784102505085681668) (lf 1080973869248479296) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911075) (lf 7305631306099873546252) (lf 16040911075) (lf 16040911075))) (node (node (lf 1695903) (lf 1144024265575612488) (lf 1695903) (lf 1695903)) (node (lf 24741897609229) (lf 8634031084182186917932) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291233317385788735498) (lf 1117015866312753224) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203907735787) (lf 6493992586751244533782) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 954862087049461892) (lf 7379517368183718068248) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12550840499) (lf 9371900851529957670964) (lf 12550840499) (lf 12550840499)) (node (lf 123709085573325) (lf 9371972930014716657754) (lf 123709085573325) (lf 123709085573325)) (node (lf 140204310388927) (lf 882793494203629600) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 17594132365324) (lf 1117024659184680984) (lf 17594132365324) (lf 17594132365324)) (node (lf 105015911276699) (lf 8855419040162426601526) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 6272631650169745866760) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 1071964475802632260) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740205143286557491204) (lf 1080962874132037643) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10847144912192639614982) (lf 1144037459110920220) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7822338331541218279556) (lf 1053962166686400576) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504023753) (lf 7305766414088694906892) (lf 15504023753) (lf 15504023753))) (node (node (lf 11879456909) (lf 1144037459983581280) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 1117018063456993324) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 1144050658216755272) (lf 44535388921869) (lf 44535388921869)) (node (lf 9372026984762365821102) (lf 7305793441184017317910) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 18143619768341) (lf 8855274908481676066840) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416622741) (lf 1117018063993864244) (lf 12416622741) (lf 12416622741)) (node (lf 8855446076609906966672) (lf 1117021365481586784) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3227913) (lf 8781505953182282924068) (lf 3227913) (lf 3227913))) (node (node (lf 12819095707) (lf 900818886352863260) (lf 12819095707) (lf 12819095707)) (node (lf 69823350956079) (lf 9371981917422762115126) (lf 69823350956079) (lf 69823350956079)) (node (lf 8523604047) (lf 1071957875511640072) (lf 8523604047) (lf 8523604047)) (node (lf 3244363) (lf 8781587032269226901566) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 286725) (lf 3260753) (lf 286725) (lf 286725)) (node (lf 53328528777241) (lf 1026919677798285340) (lf 53328528777241) (lf 53328528777241)) (node (lf 96114251522628260181950494) (lf 900822184887844922) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6510338081) (lf 8781505937789120135176) (lf 6510338081) (lf 6510338081))) (node (node (lf 13490069641) (lf 100064886784054) (lf 13490069641) (lf 13490069641)) (node (lf 12282355879) (lf 1144039658134208540) (lf 12282355879) (lf 12282355879)) (node (lf 4899528771) (lf 1053965465221333056) (lf 4899528771) (lf 4899528771)) (node (lf 16711999689) (lf 7674737324360576057356) (lf 16711999689) (lf 16711999689))) (node (node (lf 11879587985) (lf 1080990361923141643) (lf 11879587985) (lf 11879587985)) (node (lf 3154468903) (lf 1117024660526858284) (lf 3154468903) (lf 3154468903)) (node (lf 42336164282380) (lf 9371900864724097204300) (lf 42336164282380) (lf 42336164282380)) (node (lf 7584202832) (lf 6125039693076896153626) (lf 7584202832) (lf 7584202832))) (node (node (lf 1677910025) (lf 981868287690801176) (lf 1677910025) (lf 1677910025)) (node (lf 531458844581576742) (lf 9371981916323250487348) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 6107603027) (lf 8634112179761805312100) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 7305703377987562766374) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335431) (lf 810731505138958360) (lf 1335431) (lf 1335431)) (node (lf 1008894837821472912) (lf 900822184887795740) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4362469408) (lf 8412634134196832010298) (lf 4362469408) (lf 4362469408)) (node (lf 6913024035) (lf 7305577262904345001996) (lf 6913024035) (lf 6913024035))) (node (node (lf 81000833945388945089052676) (lf 1144016568389681163) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351817) (lf 8633895976193365557292) (lf 1351817) (lf 1351817)) (node (lf 5436416071) (lf 7822338331533634011208) (lf 5436416071) (lf 5436416071)) (node (lf 61030076604459) (lf 6125039689778361270292) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013723795) (lf 1035911484024258584) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 1008905279020466228) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5302214727) (lf 1117012568583127124) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 855768597904474138) (lf 2023603) (lf 2023603))) (node (node (lf 828750302635278484) (lf 1117004867975086104) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9076626847213796245654) (lf 1008906378532094006) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295908548) (lf 5460866824533992112136) (lf 14295908548) (lf 14295908548)) (node (lf 3277079) (lf 936849888971980842) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483200005) (lf 109960491499548) (lf 2483200005) (lf 2483200005)) (node (lf 29140078338083) (lf 1035937872303685660) (lf 29140078338083) (lf 29140078338083)) (node (lf 1613893) (lf 1117019163908161594) (lf 1613893) (lf 1613893)) (node (lf 6778552356) (lf 7010456379322219577356) (lf 6778552356) (lf 6778552356))) (node (node (lf 1187975) (lf 918844280247222283) (lf 1187975) (lf 1187975)) (node (lf 129204361715875) (lf 8855337969871575646252) (lf 129204361715875) (lf 129204361715875)) (node (lf 14027399305) (lf 8265123239698251857992) (lf 14027399305) (lf 14027399305)) (node (lf 62129856929871) (lf 891794096388620308) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 99516071190675) (lf 810731500105793560) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 8412634130898297126964) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 1117021364676280404) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783927) (lf 7453277327278972731424) (lf 17114783927) (lf 17114783927))) (node (node (lf 981886983952621706) (lf 1117015863091527704) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 34638576050203) (lf 1117004869988352054) (lf 34638576050203) (lf 34638576050203)) (node (lf 696393) (lf 828744803935240200) (lf 696393) (lf 696393)) (node (lf 3326245) (lf 7674737344151785357360) (lf 3326245) (lf 3326245)))) (node (node (node (lf 188423) (lf 1080958476085461003) (lf 188423) (lf 188423)) (node (lf 12148056197) (lf 1008926169741606940) (lf 12148056197) (lf 12148056197)) (node (lf 125908377182403) (lf 136353132675136) (lf 125908377182403) (lf 125908377182403)) (node (lf 16577781959) (lf 7305658327697637818380) (lf 16577781959) (lf 16577781959))) (node (node (lf 2214731789) (lf 136353669611527) (lf 2214731789) (lf 2214731789)) (node (lf 26391299260428) (lf 8486484153190006341676) (lf 26391299260428) (lf 26391299260428)) (node (lf 129207314784459) (lf 1117018065336041544) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203907735727) (lf 6494019608349008805910) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 84022336846697872777953286) (lf 8633895965198249279512) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388627) (lf 1117012566435643444) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579145) (lf 9372026973210245202010) (lf 132505178579145) (lf 132505178579145)) (node (lf 140204243271870) (lf 828753601907441700) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6375612447) (lf 837764092583575580) (lf 6375612447) (lf 6375612447)) (node (lf 1532077) (lf 8634085132875273601078) (lf 1532077) (lf 1532077)) (node (lf 120410684874907) (lf 828753600028393480) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309873) (lf 114361558089808) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286731) (lf 3244383) (lf 286731) (lf 286731)) (node (lf 53330676293657) (lf 1144013269854748700) (lf 53330676293657) (lf 53330676293657)) (node (lf 140200551833775) (lf 1035930175722225722) (lf 140200551833775) (lf 140200551833775)) (node (lf 1843408) (lf 891787499318853640) (lf 1843408) (lf 1843408))) (node (node (lf 221195) (lf 1144014370239397942) (lf 221195) (lf 221195)) (node (lf 11879637157) (lf 136355548889116) (lf 11879637157) (lf 11879637157)) (node (lf 6912794691) (lf 1035953265466703936) (lf 6912794691) (lf 6912794691)) (node (lf 16175112393) (lf 5903633724897170210836) (lf 16175112393) (lf 16175112393))) (node (node (lf 1204243) (lf 136355146457194) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 7822239241346715402292) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 1117015866581188684) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194321) (lf 7231844337501482516506) (lf 16175194321) (lf 16175194321))) (node (node (lf 2214797321) (lf 136349642915864) (lf 2214797321) (lf 2214797321)) (node (lf 105015777091735) (lf 1117024661063729204) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698586323) (lf 8855491123045232099428) (lf 14698586323) (lf 14698586323)) (node (lf 3326221) (lf 909828290939273254) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 981868290979348504) (lf 1597579) (lf 1597579)) (node (lf 2885984291) (lf 109955995140124) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 1117009268303364154) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 8781316788803793485836) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552868493) (lf 119852807749639) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515657) (lf 7822257251347178405932) (lf 1515657) (lf 1515657)) (node (lf 44535120437257) (lf 8486421118188385828936) (lf 44535120437257) (lf 44535120437257)) (node (lf 58830449360938) (lf 7010483405318030360596) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 7748434236364146507923) (lf 6715389545532692463640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416605713) (lf 1080962874132135988) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449731143) (lf 8855446078252865290324) (lf 7449731143) (lf 7449731143)) (node (lf 135255098540210) (lf 891797394923503642) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1269787) (lf 1117009266021662744) (lf 1269787) (lf 1269787)) (node (lf 101717107974297) (lf 136351656181814) (lf 101717107974297) (lf 101717107974297)) (node (lf 14295793812) (lf 6272523563778688778248) (lf 14295793812) (lf 14295793812)) (node (lf 3244315) (lf 8781505956480817807402) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000343173) (lf 131948911755275) (lf 10000343173) (lf 10000343173)) (node (lf 55528357404677) (lf 1144024264971190300) (lf 55528357404677) (lf 55528357404677)) (node (lf 55530505150531) (lf 1144050657277231162) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892455) (lf 7674539165976971395084) (lf 1892455) (lf 1892455))) (node (node (lf 1302667) (lf 1026930675263766600) (lf 1302667) (lf 1302667)) (node (lf 8633859947400709554314) (lf 8486421102795223040044) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50032947060803) (lf 8855419050058031251528) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826572574767) (lf 7305604289999667413014) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108257235077) (lf 8486313005409049673752) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557187603) (lf 9371864822732938641460) (lf 3557187603) (lf 3557187603)) (node (lf 62127843418129) (lf 1144050659022061652) (lf 62127843418129) (lf 62127843418129)) (node (lf 16712122552) (lf 936849888300892192) (lf 16712122552) (lf 16712122552))) (node (node (lf 18143888236557) (lf 8855464059666025971736) (lf 18143888236557) (lf 18143888236557)) (node (lf 34088820228122) (lf 8634031089679745056822) (lf 34088820228122) (lf 34088820228122)) (node (lf 598041) (lf 828747002958528520) (lf 598041) (lf 598041)) (node (lf 3260711) (lf 936853188446388286) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1237127) (lf 1144008871808172043) (lf 1237127) (lf 1237127)) (node (lf 125906229436549) (lf 136354072313884) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377215173) (lf 1053958868151468096) (lf 125908377215173) (lf 125908377215173)) (node (lf 127008828350631) (lf 7305703363693911605260) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473609) (lf 1080983764853276679) (lf 3288473609) (lf 3288473609)) (node (lf 11611234469) (lf 8634085127377715462188) (lf 11611234469) (lf 11611234469)) (node (lf 8043708269824413548682) (lf 1117019164847685704) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203773485263) (lf 855785094336987158) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 100615985488019) (lf 837753097870065688) (lf 100615985488019) (lf 100615985488019)) (node (lf 1482805) (lf 8634085131775761973300) (lf 1482805) (lf 1482805)) (node (lf 132505178579089) (lf 1117018066946654304) (lf 132505178579089) (lf 132505178579089)) (node (lf 3227907) (lf 855785095276511268) (lf 3227907) (lf 3227907))) (node (node (lf 4228112407) (lf 954857684640038940) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244535) (lf 8486529194683838267446) (lf 35738356244535) (lf 35738356244535)) (node (lf 120410617757850) (lf 7305703361494888349704) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227973) (lf 7674728344649111994430) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548899) (lf 3309935) (lf 548899) (lf 548899)) (node (lf 87046201075363972919820304) (lf 918834384642424860) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1144019321196298398) (lf 8265042167208377647162) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15101198496) (lf 5903624713299868942348) (lf 15101198496) (lf 15101198496))) (node (node (lf 1269899) (lf 954865381221548043) (lf 1269899) (lf 1269899)) (node (lf 12416589991) (lf 8264952087519248678956) (lf 12416589991) (lf 12416589991)) (node (lf 8486430125394151096454) (lf 1144039658134208576) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876169) (lf 6051225691885624573972) (lf 1876169) (lf 1876169))) (node (node (lf 3422740499) (lf 139654620831870) (lf 3422740499) (lf 3422740499)) (node (lf 12819243183) (lf 8855256909476329340980) (lf 12819243183) (lf 12819243183)) (node (lf 114362968260748) (lf 9371972922318135263308) (lf 114362968260748) (lf 114362968260748)) (node (lf 974947) (lf 828753601236353050) (lf 974947) (lf 974947))) (node (node (lf 88520954929289) (lf 8265042148516679974936) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015642841239) (lf 8043618185729653817398) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569875) (lf 9372026978707803340900) (lf 14698569875) (lf 14698569875)) (node (lf 3260687) (lf 7231979452087373643814) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7158066364012550996100) (lf 136349643530264) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 131948912050204) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 1117012566838296634) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 6272568601973985820684) (lf 15772442819) (lf 15772442819))) (node (node (lf 918828891648401546) (lf 125351036977163) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 58827831861283) (lf 981879282807078956) (lf 58827831861283) (lf 58827831861283)) (node (lf 13490512069) (lf 8043735289215570313288) (lf 13490512069) (lf 13490512069)) (node (lf 130857656139978) (lf 828753600833699860) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 46731190542357) (lf 8264916047727113371672) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124826914795126800) (lf 8043681235024925491252) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040730831) (lf 8855464092651374805076) (lf 16040730831) (lf 16040730831)) (node (lf 8523800631) (lf 738678306127511584) (lf 8523800631) (lf 8523800631))) (node (node (lf 85231410240267290920763402) (lf 8486484142194890063896) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136901614297241) (lf 8412616117599299239990) (lf 136901614297241) (lf 136901614297241)) (node (lf 974943) (lf 7674476113383164837896) (lf 974943) (lf 974943)) (node (lf 3211553) (lf 891813893100847152) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074117765) (lf 16644136988) (lf 11074117765) (lf 11074117765)) (node (lf 11611185315) (lf 136353132675100) (lf 11611185315) (lf 11611185315)) (node (lf 55531042054213) (lf 1026930672914726976) (lf 55531042054213) (lf 55531042054213)) (node (lf 531485236082262086) (lf 828750301761896460) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 1433735) (lf 1080973870792310856) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 8265096202707324796972) (lf 1417261) (lf 1417261)) (node (lf 99739700883462732043010058) (lf 8486511190180933402696) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110620845065368920025317422) (lf 7305631311597431685142) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 954846693886673028) (lf 9371756720948718764056) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3959840803) (lf 8634031088580233429044) (lf 3959840803) (lf 3959840803)) (node (lf 101553901350691461298487312) (lf 1117015867520712794) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 69826908110910) (lf 855771896439357472) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 17594132414484) (lf 1117019161626460184) (lf 17594132414484) (lf 17594132414484)) (node (lf 12819325083) (lf 8265123229802647207990) (lf 12819325083) (lf 12819325083)) (node (lf 6510157849) (lf 7305631303900850290696) (lf 6510157849) (lf 6510157849)) (node (lf 3195179) (lf 909834889216999492) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9739988966106397196292) (lf 900818886352863239) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540203047) (lf 1053965465221333020) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840311429) (lf 1008926169741606976) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870067985174806694) (lf 936849886958714892) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436219409) (lf 136354475335776) (lf 5436219409) (lf 5436219409)) (node (lf 11879686285) (lf 8486529189186280128556) (lf 11879686285) (lf 11879686285)) (node (lf 8634058124478159274122) (lf 9371999941716876279880) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9372026984762366017742) (lf 101165136855062) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 819742003801809030) (lf 8412553050711841521688) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12416622771) (lf 8486529193584326639668) (lf 12416622771) (lf 12416622771)) (node (lf 8855446076609906966728) (lf 1117019166458298464) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3350935) (lf 1071957877390688292) (lf 3350935) (lf 3350935))) (node (node (lf 10805829783) (lf 1053936877918584860) (lf 10805829783) (lf 10805829783)) (node (lf 35738356211759) (lf 9371972910223507357750) (lf 35738356211759) (lf 35738356211759)) (node (lf 8523620447) (lf 909828288926007304) (lf 8523620447) (lf 8523620447)) (node (lf 3293511) (lf 891817186132803646) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 88521290481808) (lf 1053942375476805660) (lf 88521290481808) (lf 88521290481808)) (node (lf 35738356162593) (lf 8855337977568157040698) (lf 35738356162593) (lf 35738356162593)) (node (lf 6778806339) (lf 6493920523659648335884) (lf 6778806339) (lf 6778806339))) (node (node (lf 42334217707533) (lf 1053944576715079738) (lf 42334217707533) (lf 42334217707533)) (node (lf 1368201) (lf 7379517379178834346028) (lf 1368201) (lf 1368201)) (node (lf 1646665) (lf 1080992560946430016) (lf 1646665) (lf 1646665)) (node (lf 2040009) (lf 7231817312605183361044) (lf 2040009) (lf 2040009))) (node (node (lf 10403094675) (lf 900803493189877784) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 1116994974249336884) (lf 16040452267) (lf 16040452267)) (node (lf 5436465227) (lf 1117024662674341964) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 7305703371390492999706) (lf 679987) (lf 679987))) (node (node (lf 101715631349909) (lf 8855337958876459368472) (lf 101715631349909) (lf 101715631349909)) (node (lf 135801968320663) (lf 1116994974383554614) (lf 135801968320663) (lf 135801968320663)) (node (lf 5704933397) (lf 1144050660230021222) (lf 5704933397) (lf 5704933397)) (node (lf 3195157) (lf 8781541983078813581350) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 102258473926667) (lf 4630585349) (lf 4630585349)) (node (lf 12013887651) (lf 954873077803057180) (lf 12013887651) (lf 12013887651)) (node (lf 15235342531) (lf 1117015865373229114) (lf 15235342531) (lf 15235342531)) (node (lf 55531981545509) (lf 6051225687487578062860) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 385055) (lf 16643522571) (lf 385055) (lf 385055)) (node (lf 96218878664867) (lf 8043681230626878980140) (lf 96218878664867) (lf 96218878664867)) (node (lf 13490512009) (lf 8634031099575349706824) (lf 13490512009) (lf 13490512009)) (node (lf 1071985919098699946) (lf 891813891221798932) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 46732801122309) (lf 1116987275788779544) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879686289) (lf 8633977045384704884788) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 8855473099850629562452) (lf 1712209) (lf 1712209)) (node (lf 17114800375) (lf 6494019613846566944800) (lf 17114800375) (lf 17114800375))) (node (node (lf 120409073901723) (lf 8412724187497681911832) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622809) (lf 1117002670965063734) (lf 16711622809) (lf 16711622809)) (node (lf 6376022039) (lf 6493920521460625080328) (lf 6376022039) (lf 6376022039)) (node (lf 3178789) (lf 7305766433879904206896) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 94567328645164) (lf 13221798021) (lf 13221798021)) (node (lf 125906229436579) (lf 1035944469373550620) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681079912863791333380) (lf 136352864206912) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007367) (lf 7674566187574735667212) (lf 15504007367) (lf 15504007367))) (node (node (lf 1695919) (lf 136353133191244) (lf 1695919) (lf 1695919)) (node (lf 26941055082509) (lf 1117009267363840044) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410416455883) (lf 9371954905720602493000) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192090831) (lf 828752501456273430) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 954862087250813060) (lf 8043600154838469885976) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12148170915) (lf 8265123228703135580212) (lf 12148170915) (lf 12148170915)) (node (lf 132505178595533) (lf 1117019166055645274) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114775790) (lf 7453376406470775062560) (lf 17114775790) (lf 17114775790))) (node (node (lf 1302559) (lf 9372026936926361485336) (lf 1302559) (lf 1302559)) (node (lf 105015911211163) (lf 1117012566569861174) (lf 105015911211163) (lf 105015911211163)) (node (lf 51683154083914) (lf 6493992579054663139336) (lf 51683154083914) (lf 51683154083914)) (node (lf 3178801) (lf 936857586492899398) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740205143287027277830) (lf 136351521865735) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10847144912193109417990) (lf 1035953265466703900) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8412634141899923931268) (lf 1080983764853276736) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 855760901323079692) (lf 1892581) (lf 1892581))) (node (node (lf 14026940557) (lf 1080989262411497483) (lf 14026940557) (lf 14026940557)) (node (lf 3288719403) (lf 9371972904725949218860) (lf 3288719403) (lf 3288719403)) (node (lf 42336231399437) (lf 8265096220299510841420) (lf 42336231399437) (lf 42336231399437)) (node (lf 9372026984762097385646) (lf 7674737329858134196246) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 13745439023113) (lf 1116994972370288664) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148056213) (lf 9371972909123995729972) (lf 12148056213) (lf 12148056213)) (node (lf 8855446076609906933904) (lf 9371999954911015813216) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3260681) (lf 7305793448880598712356) (lf 3260681) (lf 3260681))) (node (node (lf 12819095703) (lf 918833285130780700) (lf 12819095703) (lf 12819095703)) (node (lf 69823350956063) (lf 1117021362663014454) (lf 69823350956063) (lf 69823350956063)) (node (lf 8523603999) (lf 7231979435594699227144) (lf 8523603999) (lf 8523603999)) (node (lf 3342667) (lf 7674737355146901635140) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p38605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x452e0f0914aa0c7026483150658132419282dc09920b5408e039902284df041413744ef813613ba05cc095017113c604d84f089eb026c27a428d80e20a3216ac09905a90b3604c82cc859f026416742d181320b4280ec09920390b4e04c82d2892f01cc24b417180de05c20bcc06f02f1022e036808a816b025405a40b3812a02ca05bc095016d05ce0378172a02f025c80b41c5812e07120e1c0970385072604b81c8893301cc24c449b80e6126a824c43b2091403e038900ea2a70c9487047d58faa0aea8a8c73b0e4106560ca9146a29f063c10a514d80de07dc0cc8170a297023c08981cd036d452631b8036a28f04740bac06f02e9434e07790d2a28b03ec10f514383ee05de0378176a17701bc0fb819702e11ec604881eb078e1ec40db47d7a1761f5a24ec07309391ec63d882bca1f31b743b247b1a1f21ec2882c1090af51f4688287d08fff1fac3ff47ab903a1eaa8a0c08d01d20b7c02180a4a1eb006487a87d0a27f04440be8166a27b00cc24144c38066007c2618480a277047c01b513986961c8289bc1f701c144d601a8482a26705ac09750d9a1b20af280fc099203d409e0299026a2630c7c380512f8e6a1d5a860c2df01d2423213dc06904f51e5e03690c081871e5c061512d80d20e1485a4a258b1240823e4c7c90151284650883fb144944ae19e80e08f4720543d151298e0a15523f9c7f30ef1449e1d983a2a16b42d4061508f860e423a3fdc81f0ff5449604c831301c113ce04d84f28f2301940618791103a1de403d800721250886083822089ef026c27b5123895e154a890c3852145447e39e8720a22f445c27b511d807202a288dc2990e2944664008554a22f00a4070479b8f36030a88ac0c30f2220743bc807aa05f182481751138efa2012888c791018516f62de8720a127424c13d510d80ca4432887c0ed00ff019403f510d807a01da885c18301da0c048515109883e0ce285ec6090ab1428e03290bd10221f4413c8013000e428a85ec0650f021ea485e50b5a16a09fa852c0c3214a0862854c019018642a43b647dd90221f72883c1ff07451fbe40d87eea20b20443d947c98f92030a3c9c793018540be0618559205e1e42881c06501ca029403c91018efa1e2215cc3c7057143fe2c485f30bc143f618b8418a1f7024415c50f9902a1f6a87bc8090fd61e3a868c7dd10221e3217ac09501fa0bd486847758eea202287ac8110ee543ce25d857a8f331e64061505386960dca3eac7d520a60cd2878c56b0e2943be39a90ed8bee1d62875c29d075543a61a884010799439e07d90868f3f1e7c40f877aa1cb0d2c1e650e38bf62baa870c53701c11dde07c8776a1bf040410f50dd86960dc286dc2bb21b3030c85487d6a1af20743ea47cd90361f3286ac7b90efb206c3be50d380d2434a828c04f20a1434e01d80768f0f207c3c3508ba1160cda868c0570165430e04880690462430c15d90cf8f96433640f87d6a16b42d43e650cb80d2430a859c1e1039e030c05387c98f2220743c24777812a0134059477581861ddc3cd476b8f921f443b587750ef21fdc85947958f2a030a859d0b300f5432606184930f2a1fd640d87f4a18f07fc862c06f071e05da861c23104f54306263808aa17f045482750bd80ee00140b350bb903e1f8285cc09b216f14cc070504fa09e030a85ac81b0f29413e3cb904f02cd1f9e3ba87e6a16700242495087812a421a3d2c81d0f4942c603b9089818642243bc50af902a1ec284fd09f0f9142b60f48166a15720743e447ad903e1eb23f9c81d0fe542a640f8792a14f1ed410a50a5a1121ed20e3c097038d1e9e3d388150f9d428e0b3807721431e9484fc81d0ef14276109814121371edc84cc81f0f3d424604c9090a12f1dd43e850958c3a1aa2849c7d101861dd43cc5091863a0b420e5c0970395423e1188278839704940e5508d866a422e06187df211320743c8508780aa02ca842c7330ead420e29f8512882f025c0e54415882e036c20a508181ba106283fc6e30ec141f623485a6a0f706c40eb50798652108283bc109044941d639b8758a0e7083c21150718b121782837c20d084541b60b28388a0d71cfc3b050698e5e419e01880330c75419618e82cca0c70c6c167506188e6144a2c0c4e70a2515de2bb80cd0b01417e39b83fb070d417600f803308f9416e11b82ef059940a621d9028a0b3026c29c843b09ed415e08e8154a0ab0cdc3e49053903a1f7a3f4c81d0fd112560398494a0a301b4080819d0115413e40a87a6a09b197c333872ea097034c06c8036a09301cc29c8494a08f2c1c1f38c4ca08b04040fb8197043d410e0918598a083147c2ab503f8bea183281ec10103ee065c110480d903a2032114c191023a055a111c2290192088a81dcab920730f9c60850378e7e1d3a81ac0db044940ce0838344a063154c3f9902f903a2002816c73f0e8a1a82815c3190dfd40a604d853909dd409604d8435204909be29a826ea04f01b408284c301154096285853309dd408e29a84bd092909be25e857e84bf09bc12f8036a04313442ef501f863e0b4280ec23b0599406e26885e28ac315842b980e0a0330edc3a75017825a071280ac5910b2600da809c3310e1940461a883ef0795403e11d831b051940362f9900b8b12177a804cc8b0b96317a803c33105c140162a485511a1d) (ReplayFast.packedGroup 6 0x3c22836c73d20d94a7e09e8372a53b187415a84d10d5d3c262c785ee9d1b3c241c28e8d1d92074c718529b8cba1cba94cc1b11e413c2604a80971e0e3a640e98e409d3714fc38348c3856a0f42447c0950132025c7218f0903a63a6a443c8c3111e0fd444348c387de1004461529586a24a5294bc09b013246a2944c61d0c853abe04a80971d3b3a749448eaf03a2396274ece9d1e194a560d883cca52715fc28b52918bea1782947c3ef08454a3601580cf02f1393e0e981cd1c9d4a2e36e87149d3b3a740e98e46a51307340e78e22913317d444c5287856a0f2a942c23f04821cba941c09105fe1e62940c10b0af91da6034822d0ed149fe0498529102549f61168252a4f707f41ef81c2a4f3041c93bc1f901c149d629e849a85d30c4c1749273846e0b32938c1f924b549be028808aa4db1b2467c526b8b0e1782934c61d0c89499e1988420a4cb061c709479f82821e7c03c5263821203ec715526185b243ea92fc03909fa029a92ec5dd09ad434616d80a521a243ea92dc317082549668918788a20344040525173809245ca92bc099063a038292ac0ef00ed494e0958416a4a30b6c11890faa49f017c01b524d845e0b7487d524b8c661d243975249885a10ac7e247d785fe0cd43eb90faa48f0bfc11782d9057549160fd812502f122e629c88b8a48707f41ef831d082549061ef906487631d0c1d8874ea47f0ad43628faea47b186c390523b8c36190a0afc11f038505660af801f02b148e63628756a46f11a42d752358b1e41f2485c58f0b4d241e18f905a917310ec24b487b8b0a168a432c8b910f6219245cc90b011a024417188b90d360cc44834485849a0b9223dc47b00461212919c0590a1e10d423e523186920dc2917c72b0c9948b62c785a8a4571c7432045e58bf61792914c58f0b59489e1fa83cea44b02340489200a4471c3c35b522184d20e0290fc46f0b5d487604481aca4370d241fd8388a4330d6c1c0521788e6193290ac62b0d6d484e27385e8a423111c2d3520f863a1062906c7c11005482e317862d006d48262c785e890f7023c04883e707d221ea903c2010c21481637380e0a4070804309520186620b8a8ffc13d03b547f62238512a3f714fc30751f9811e024c2c485e2913b0fb4211487b913a21ec8fbc34b07a147d611b82cea3e7024c04691f18a9614128f7c08f011a47b610681d8a3d7187435751e98a761bea8f3c5870bc51fde03487f70fea425c3ca800f04f54796049852b10251ede04a80fb01c1084e10987b70149478e02c80b4a3c313cc27b84350a351fce24987f300f5477e31886b6a3bb03a427f80450151476e25584b11f85476602680b4a3af07ec09281c2a3ab1c441a251d3814a1edc10a51d1876605e20b3c1ef070a059a8e7c64b0b52120a8e6c11f239707d40e151c981d6011428080a8a38f070c0e3812d0bd145260ff81728ce318e48a4466b8cd619c439751c5862e0d128e1c7470ebd47060fc821e887f10fc21e872ea1b3024418483c721b146fe84f827a8f4f0e14088908f0f4e059a8ded11108f946ee00f8172a37314d424b51b78dca1d7a8dac22d221a427c13c51b38a46204a8d8c06f03fe03828d7d101014d46b60cc821ea3571bbc3af51a98dba1aea8b6c3070462024403487950f321f343ee916ca26f01bc89b51a78c3619128d2c0e5007201da8d1c0df0af146861e381eb036d442611782bb221209528cfc6310d79467636f80e0a33704740bc515383fe01bc8a9519982e600cc24a5197842a029c3dbc7870f6d46568888480a3270e741cb872ea32318ac35e518f814a05048c6c7a10f11462e03f91130aa546260ff9102a1ab435410a518786960f2a8c2c53522f1460e28080a6a30306640bb517f8a6a12528bec5350af145ee1a883cca2f310cc24a5177806a11fa853c813214d44664099118a2eb0c9437f51738b42050a8b1d163082545c6219849ca2df08c485590d722db09e415e8383227d45ae0ff8176a2d30f0c0db51678efa01ea8b2c433092d458e192875ea2c310ac249515f823a05c28aec433096e12028adc8010aa5456602b80fb22af0be405951558c96120289fc3c30825448e3be8076a23b10cc24047d581220b6411787d4a22310e421b872ea21707b440951098f861f62881c11d02e50ea60c1811487430e8439383a88fab0bfc3ea50c1811a43023e4c08d0f91424e0349092a16b01a485a50b381ce42ca3b5c06b0ed51ec618487b08573024415c50c381e2448a85ec523217942b61819108903f0234881481d83c644fa40dc1e322152066046911c902f0c1c861407b80ca01ea03bc06500ed01f6032807c80f3019403c41b7811e06da13cc06904f102a604680a88577024415d41b9811e06e20ddc08f0375124e0358492814b023405244d98126136213ec06904f909fe034827e82cf019c0b344d78126135a26dc09309b5029e04680a68157023405548158a96140a15ec0910579137604984dc8edf206c3b7480b9036202a3e1c81b0f851e8640d87a0902720748884769903a1da2408c81d10251fe640e87f88fd71fac40c48098fd620223f8c7eb0fe11fb640888168f8b20443e247bb902a1eea3b6c81f0ed91f0640f87ec8ee7207c3e040198ee600623b8c77100311dbe3b780188edb1db400c47698ed20062847c069211d045608a80672159)) (q (ReplayFast.packedGroup 6 0x3c4493d81c31e860f0c92847699d2a3724418807300de3b5c0888131266e01c479d90d30ef21e940b387810fce0c0407780c7003602cc16b842306691126039806f1dae0444098933700e23cec86987790ef61dcc84c878701de00ec24f81430b3639f47b08ecf1eb2114c22480a71cba0a9479a8769012620842868f5e9d9f01cc014801b08fa13e428880a71cb939f603880731e7603bc24f80c70052006c29f84af1eb6455423e84811e6a13e431e822d014e095478e8e5c9c9701cc0128301061a0c1c7df927b1f4520c672586171cfa372474a81890b964d444184e7d9b923a540c4813100de01b40d185cb1061399e0f180ed26b5392e06a807300de009472581e303c20794767935f1df1392e24f80d9018e399c2bc84f90afe372474a8f190e261c0c0c480ed0076035c06a807300de018c03b87790ef61e043d287ab0f0e1f9c9b18e3d1cde207485683831cfa104c1eb83c32296392a78cc0d9018e127c733857f0af2372474a818901da00ec00d85110a1a01dc3bc87810fce455c389870301da00ec039807100c61c3c78c8f2b1f363e7c18291e49e5703b4063801b06020cdc78ec2d701653c660398fc5012601cc038806f1f0e3bb47e18f6d022249243b44e679b923a540c480ed0076399c89187b89ccf180c6e48e95031203b406a807300e201bc012821503a63c647338f111c7a070c1eb83d91cfa1e9c7344f19818e006c05a85110a1a031c00d80b3039a0624076803b01aa01cc038806f00c6009417982f907ce070c7968f151e3a3cac78c8ecf085a443408893650ef54d8e0e99362a6cb0244118876ca6c7039c05353618f421eba9afc3d70385465e0e99196a31b0104073918c9b9301b4039806f1b9216e4707535d8e5216b240dc38510354d6e0c190d500ed4d663bc8076a6af0b7c05447758eea155a9aac22d04f14d4e1fa923ea69f0ad4808534b8d92195a9a2c6c907f64212992cdc11d7e12a47604ec79d8e37d42588fd49d8f12ac2518df29d2b4d2c255934f264a01cc0378ec7268a3a52763c5b91d8d4c9624f93250b964d461df88f6a69f4d2c0398ec700de12ac9a6c5b91de54d2e76385b500e601bc03685b91b914c8625584b31fbd3b1e99084ab1d8d4d1e012801b07d2055299cc23121254c761268374a1970c1c8654ec7a63a4d1c7635259a67215ea7b4c0ef00e601c47b48e67007a0b7c92c8818a6930acc808534780e63f849a2c611033e009400d837d02a94c466fa84a71bf11f863b987e09bdf0b7c8454ded9bda128c6f747c9818e006c05a448b860208b416f87c90152122c3c487cd04f53e763a393109eb73d642548f5a9bd301cc0388de91f394cfe2598f809d8f01cc99f8ec6a687144405a531d8b964c7447b533f89564cfa9a0c67f09014cfe036806f0b7636e2859c08f21654cf61869120a67712947ec51558052006c8aa518d83a64632788d33b1e22074472e533b83a6073472553398d2211fa99bc07300de3b5c0bf8eb2a66b139c35b5333845a4c326e6c2ab0e2936ee6d48dbd1b4e073c6dd4da99b5236ac0e88dcc9b53074c0e68da8a6630934323518d814e46340a1532fa65237d23f9c017000e1fca996c34925854cae22f87c10ef54ca625484af1fa94c9e886877904ee204a6f4c07300e201b425384b31bd14c7698e83bf0d3e4c9699285cd0b9e2332992c8310b9620b2991c7c108b94c86039806f00da372c2dd8e0ea63f1ccc3648754a63b01bc0398fe10b763bda98dc1851b8d4c6698c818303123a4a98ccead02fe3b4a98bc1831ea13fae7f086531fd54c562bf8fe6a6270fec83a531180e201bc204836307554c3e39c923ca61b0c04849476b8ed609ea985c7290e5a090a984c2d507ce0b3a983c30f04f5459e2a991671009013602680f901154c160118029005e00d4981d0150b554c0628f84fb09ae11743f787fca1a314f424b47b3886a13ba3c5c7470ec10ae618280e90f2900161e382db057206dc002801321a10ae63d990af0fba1e2c15c800701494bfe2ee81baa1a30bfc86852fd80ce07c43cc52fb81f602ca97cc4430e5d4bde06380c5086a017401b4191832205ca97ac12902f14bce23c805b0c994bc629d86b1088613c2977d1e10a2d4bb60d888c2a5d706bc1e652e983621782973c0a303b91b8e37192e58e8a1d7a971c74325c30ed43a752df88ae4b7630e8640a5b7115432052d98b1e17ac8e6922ca5af07e492b52cfa59e1c6c35449078c56464448386b6a5ab139c28c52d38c361902968c0a30a1148ae9158372a59f17d42ef52cd8d864b2e31186a8a5930ee404481a8a27b007c89e52c780b202e28cfc09b0132467a6fecfdd1bfa12947f151bfa37e01ea765c2b502ca3b2a962c09b012a145a961c73b0c461c8283fc74520fd4b061f68760a57f0d442009286a57b152438352bb885e42a295cc7250e9d4ade2b28616a56b02240d54e8d813602648c88095005e007474652b3880248fa958c4590c814abe36087569d1b146428b85650901223e4478eaf078e3a32956c34925514aae1a48372a55304d41b952a7849a4372952cea5039e3862951c4cd099e42a2723ce311c820e147234e8d812a025c7468eae9d53026c04a856b0a2d395604d80970bd9223e04c888f1caa073c0e88ea89cab223c04a80991c3a073472a52a189a21aa2784c09b012e) (q (ReplayFast.packedGroup 6 0x2bda567c4cb15aa2b4c5a78681159d4fe698e8d1695331a4454c4b4f8c461b443544b4988b24b7254cc3e709962a6430e92b1169e2d343408b489533132c5be8b471532028c28384530d322cea9fbc68114fd4fd629d80e0a7e71a045be53f18e923f0a172c0a305c92de654d8b7916964fbe22c93ed8146141a444c02711114fae1a493e4a7d306bc8ff4b49968e2d243689094a7cf110c31d53e5848a0dc29bdc53326f54f8e2cb81c10bd54f8629984f0a7bf091432353dd88124f6e3a38762a5074a0c2d153d98b8a35ba9ebc43b0a7213c29eacb7d23d62e2a9e9c5890e414f463609094919b009c46653cf864a1c529e6c70f0ebd4f2e299857ea7931d0433b53c7819a13da9e2c20d040a26fa9e1c5330c1d4f0639a85fb0eb14efe27b85330a354d0e9a18a32a77b037420d513b8136169c2d4843522754eee08f8154a7734734308448b81d2122a46ec02711b94ede01388d89157009c45553b5836247da9d9c1fd08314ec61a5930ea75f358c8068d7ca75b04c41b953ab8ad2038206cc02901b14ea61008422a74f15ac30753a58e6e0fec3ab53a3888e4b7206cc0d909ed4e8622184f6a73f10243c5539d8ad64e029cdc13d20a54e5e29d831f272d4e663a28676a72f0b5401a84f6a72b07ec09281c4a72719fc5455391821215fa9c7c61b1cdd4e362fd85dea71704f49c4c20d03b94e1e2c393858c364e0e1a491509a8b4e0c6a24c9f8d0e2e0264ccc9f0d9232629c1c6c91a7933b636286d119d935d636286d11ae934fe36286d11a7d2e0e36286d117054e061a08714a6ff410c397537d8e7e46da88cc0f722314dee29d87149f0f3e1c0d553798d86350a9bbc48d0cad4dd639c8720a6e70fd46214f5b9eb633ca9b8c69d09014dbe2b2851a88db15a4236851aa6db04f4955536b88ee4da6136864ca6cf2a3c09e8d4aa6cb1b24842536383ea03829afcf610b8e265a9adc13d06e94d5e246898aa6a309943264879804e21e29a5c5d119e94d0e1038988908b009c422533f841a075a99bc20f12394c6611d831b05a94c1e06580c905aa00c40e153018e7e1d8a97fc20d19454b3e0fa8224a5071c7c1b9527d863e1bf28b3c0f122cd00161818004a39f017c8e751d381ce474a86cc1eb21b13e8e0248fa29cbb039c72e527b8e664d2a93cc42d26010ae604682b8a4b31154969514f81da453a3d3c1ef0f4d49560219356a4a31b14967524983da4bfa906c03d24f9460e0759182a3b30c5c93c45e58b12179285ec0f5217942b607990ac903f00e440f4eff8a3e3bfa74ac0fd1d29465e0209362832307dc0c8515781fe02d240ec0671039206607288189c970c74725501d863640728aac4f309e2163c21a85aca297194c3b55101811e02448fb506381960334167803509e1400618f80e09f8f188c3574fc588b2141a7e1c36307453efe39a87549f4716840a24f9f8e5a0e9a7cdd0a100f13e1e0bb919b03593dee07f80b68fe714ec18f86b50df51dae3f9876a9edb016c0ae4f6b88b249a27b4c7390e6a367a7b0d3191b8e4c640c28dd49ebf3d6c67886c319ed3d6e36486c519d53d6659d8cbb027a29127a9cd4108b2346a772c0391dc93d0e116830d04f13cb607c91d89e57013c08e819302ad3c7e4f689f308b227ba78ec58f0bd53c6639791111e2b18d401b4eff885a13ec26b4efd8cc643423cbc1050f2d3bb611d90629dcb039488080769dc310648e184129daf18dc27286b69d9f00ec92a46f983fe106a11ac23505191bde37b80df0df13a561768e8980b202ca743c521085612b4280804501d617242e6845d241a154a742c5c90b9a34c273ec053098a022a737c3490e411f163299306804f009c3e284ab00de01b42da8dca8f871e243e182549cbb01048cb4e4b87aa416a71ed0fb0fba4a0a6f4c3832485084e0e980e7042537262cc872e90631c9439683aa8f93027428c47c58b76009a3b4c7c504a9009e0378073004e112677985b91fc1009e6e48e95093e036406380730052006c1558769004e06342598fc724b201cc72e8e6f01ca00ec27c84490ef601da224c0e500e601bc77680711f0e00ec0128787014e02a415281d11eda3c7c16e8e4b1f4646d493d83851f7d009e24f876908923a546e4803b00e6031c014801b01de38f40bf80271cba37a418090d30ef21dec3c090ab0ee61f9c152933f045a09ec32787c9090218f478e82548f931f2406a80c7003611cc05982d7066e1c0c10f83bf0d41018e916847c804f38f40bf80ef0076127c03980631bd2434c3bc877b0f4a1e1c3b982a5267e009c2598e86804f08b4014801b004e0b7c27c82550c7a11fa031c0d9018e00a400d92590a1613e40bf80ef007601dc3bc877b0f4a1e1c1528f690602018c013c073004e029c05481d126ae0b5c16d88311e2a49047b5406380e6018c7448e8503e249fa71ec0ef007601cc24f806f0966063477f80770ef61e043c387e71cba38f473e84f901520b7c1528ee09cfb01bc03980711dca0c0406c80c70052006c2bd847f0e06192c19b82df1dc13976063801b268520c6039806f1dc23dec08881668ed31da46e448218662109a3b4c4b100e601bc77e85b92001112603988311e9a11241558f4488933a54039806f10623b5c08880711e763d340988dc9266e035401290d306021de486b87a502ce3d4c22487691cba) (ReplayFast.packedGroup 6 0x163c1f384cb1e3e319c9af8ab89e3f0f4c2c785eb00520f9c2658f1f15e6343c9afc0a32422141a97cc3d307ce163c2f58afd25f24e9c64a8a850b1e17ac0d78aa71add4be664a8a85035e00a468a91e11add4b2e0d784cb153a4b2c9d38a0d16fa2cc45b993d5041a075c0ec813105ba16b42239268a597283459881af00522d345b991e1814647b289dc3b316952bfe9348aff06e944ae90886409f8b12340b28ef29ed74e8c2d34f1f8b1e17ac0d78aa680534f0c27880350052008c89d4bcf8146141c0ed8aff888e04c42d64aa78b3e4cfa52fc1312459167e09885a887a71a6c1e9859f1a8d281e1fd84208b3f1a6c348859f14be0f4c1f393dd0996281a52fc69114be0f4c6a784cb212a1b443428d4094bf0f4c69c468186c60f8a2cfcb5b07a71a4434d83d30d021b8c9ee859f171636446cd8bff270e358a2cfc3d3179e1a4434093dd0dc6132c553873f0ebe1b0452f90950b3e04f435492ab0c462fba52fc73f0ebe1b0437184cb14bd2a9e55383d30d023c7c7b593dd0dc6132c06c86c1212a2bfc2cf40d989ee10d406c809b0eca102c20680e10ade1c5407e851a9ed714ec9bd876506520fb434e842120112a9e34083e70dc6132c55385c514093c7e1e9868109e613d4019802326f64f7406e8179019a1a7415582ad02ba06a411385c526bd323e22c845719612f3e3078b478a662d1a5bcc9f913e62a125bbc9f315712d5e27b91e100464bea5a5c28b27e12d1e2b584f295bb11642d14a07940e34e2524c5710c29285e126935a941704f422c928293ef17dc3aa43d38d2229244fb83d327ba0f9c50b8b470d821b8c2658a0a951306fc2068a818bd6287e3928762941742549658d3293ef0f4c5248b470d821b8c2658b5725962d521e9c69114924f741f383d31512282c4fb8a8115a2287a544cb470d82132c37190950b3d2996100889c8b3f4b2c53f43d39492167c1f38add09960f4c9ee869b027a4aac5ff43d3968e1b049ee86e316964c041e983d70bd6160c5329095191e4cb45d44a65a7ba04f484a8a8914c92d2e84a8afe968f1d943af872507ae17aa57fc13d15f34aac5fa4add94aa1b8c2658add0e7e1d7c3608a5fa12a297a56ec6e309964e9c553cb31154e2a72555d2df0d3a2d0a553cb7316fa2e149ea820d24760b642134a498d222922552c6230da24dda528c42714a20b9a524c69b149129460e9837494930f9c3408b5b1a8e2b7c4f98d38941f1cdc1fd90ec8d031a443404a098e920e9a4fdc24506e927d606d821e8d071a1454546818d060f9c3408a81141627dc546824d14a2115c34c8a488d031a0c1f38aa5099628244f989f913f64254368868113e928265068a0f212a1b443408a08954b1a6c54246838b3e1a0c9d3869b14c317146be49ff813a0772341c3e713fe04f42658a61154e4c7409e868325562aac5a7868115492a9e530813d09964aac5fa8bf7169e1a045f74aa38ad6184a530c13d09962984551931d0d362ae2551c36315121a6c3414a9b88ae168a341cacf0d064b7c5644a6194c21a6c64a4a6186c6132c5308a89827a0dd41b9871d0d5e0acc16e82d923fe10840d783ed07c5298634d8afc93ff27fc52ac69b1715294e1a1912a93ff132c4ff909514aa294a52ec20d040a253252ac68325be1a045a14a5394a61b445c2869925be2cf2529c69b172127fe2658b7f169e4fcc5bb49ed8516449a4f1c73f0ebd167e1f389e30d22167c9ee89ed13fe285e56e8bcf15a234d24ffd3dd099627fc503d0950d821d7c39f8bd315a22b7a4ffc6e3099634cc52e8d3893db278c348859f09962d5c5a98a0116b5167e1f389e30dc6294c4ff859f14aa27dc5448a8108b209348d3459fa7ba1b8c2cf8b49142e27b22cfca7f143a188c39d83491cde167c1b949ff93fe282c5a48a0694a7278c9ee83e714a6298409e84cb15362be495593ef154d2a6e34d8d9094c30f9c4f18a5327ba132c09e8a6116924254360875f0e7e2a669558bc694c304f45308a650146141c22992ab17ea1a645db4a65a5562a8a530d2ab1789294e2658b7909961b8c5298b4914bf2ddc5be8a5d8c461cfc3af86c10d51294e5a68b4714031cfc4f7d3d10ebd278e1f389e314a629945008a6113de132c5a78a5f153219e452e4a9993e62982529c9e314a62a643468d4695330f9c4f18a5315ba340c05184cb1a6a141c22a8cbf0d32351a529c69113c60f9c5294a5980ae02e2529c4cb14b2294c2658b4f153227cc69c86811a652a6656f868115b529665ae8b5316b64254368868116a9294e5708d3b13e7093494449e387ce2a644f189f314aa27dc52986911501294e1268459151a2946322861b0d022a224f9c69107ce2a644f984cb14a22a6c5438a85169e4fda528c4cb14ae29645a7868114a527ce4f98f1f25b9285e5288a1715a3093491849e38996283c4f18a0b15a219e45a78a0895a3132c50589ff140e2a6e22c91eb0a0e0b747b54a998d220f9c54c8a9b027a132c5688af901463f146c8850708a61a646714af98d36347257bc44125f12b465688af915ab116443d4a9b89962d2c54d80a316f2141c229868f167d2a663488a98959f2c2c5a78b0295332a641f38acf027a132c56a80a3169214140ee853f0402184c305869b1add2b5626593f9169e4c7468a86811a212b3e2658acf16922bfc57e8b4f0d02)))) (q (q (ReplayFast.packedGroup 6 0x2ffc34f89670b9e2eea4b3d52f2a62259aa99c7450dea1d82a98c3bf17fd54be81b8bfeaa5b017423e50e182124382a95c1090c1d54a61988424a5530d2c95452058dca481283ac5f520e9549e06580cd0df9549606d80dd0df9548e35c901d0ced548604a809b0a31547e04b809b0bdd547645c91b90a25546e1d28291075554660b583a6aa2f0e94a8ac2872765544e3928727025d53fea7f8c72800b03a4002551187ea2c6aa87c18902fa3712a86c72b0e460e92a85c283048554263d6877a8ce719cc39755078b0e168aa82c3f512b152ee80a94baaa070d9c20b54d7a9ae3292a80d4c10e2953fe2e38c5ea9fb0d6c92554fb8dc253ac38a54f98dc21ae2a7bc4d1169d53d616c8420a9e7119c98254f18db61ae2a77cfc91fb61d4c7ee54e181365382a76c31305a153ae18983190d7153a618982cc8af303242bc54e783f605ca7b7cfb51ce20b7c7b75183808a460aa72c23705a5538e0fd812502e1538621a8036a9bf037c1664441888213ba8a4c3a722920e8aa6ec7290c99536e2fd85f71aad53661928700a98f531c585521b8e6e486aa6bcc4f07de3012a6ac3f50845534e2c485851a4d53463a494bba97e1cbaa4ed49d2975533e1fa8b92a99b31cc1fa8c2ea9970e9c094872ea993032c0648418a98f368c15a8c4ea98b1af437082cca9870d7c1b08036a97f0d94a5f54c18196033438054bf86ce00daa5ec7550eb61ccc62383f5193552ee6088401175d52de1d394b70745529e2fb94a6a9730fd43ac54b7863a07fc20c54b598961b4462354b382d60e82a58c72d074552be8088c2ea95b30dc8088bdea9570fd41e554a987de2602a53c5fb1a4552962fb85fb136550ce2e29432a94717cc4de54a18e961cbaa4fcc0908022e8aa4ec3fb07ea2e7a090c12102461cbaa4dc1f9083152661a583491731525e11890d8a92b0fd49b254938a921c324d8c9b10b9e33124c2c9850b8e52424c2cc530b9e2612a45d48b18e552462e48982a91f165427854898d8a1d52a43d4890b92521aa46cd4b0b922772a45c5c9131d52264d785cf1985521e2e389a0a90b2b7c2e4893ea9070b7c77254818e4a169aa3fc13106e951f61a282b0a8f7032c064841aa8f32c0c1268b84a8ef022c15854758866126288bc53b222d51ae22c946aa6ef1b0c9bb5473960e09345c754718ff6200aa37c61d1cdd51b61fd9266a8d7115c65a546588b25192a34c40b0dce1d82a33d23b1935519622b8ca8a8c71b0ca26455d8ada157407054618c461aaa9d6c3492759517e09892aaa75b4eb42d44f158c663c52a2ed2f9006d516e23185aca8b30934a2bc37506e204c438e94470b59515622385aea8a709641338036a8a31b14a26544fa1ee154aa26d2890e120b649d54e3d85fe38f2a25c0f70e0a0c148454cab88b2115c655541f8bf6178288bc09b222d35d66ba941f1b05447e1a4911ea8930fb49335447888e1912a22c5e10e3e0dc2a21c24d28830dc438e8642a87f0cc493383ed27a241aa9d5c61d0d55137e26f85ec8ab7156c9d5543d849a0dc2a1dc45525b950e609c92aaa86f10fc24e54358a92140aa19c5cb0b9a264aa18c5c70b92265a2bcc0dd0af150be2ea8b38a85b1b044f1542b8e8a1d822bec0dd0af950a62659082a84f0cc4385542587da4c02a11c4d1259950863618d0ca83f1b0c6bc541d89fa1c2aa0dc021006a11f2948c58725214a4e04a809b018a034c949482d804e20b2a0bc55112915056a0b85c528295066a0b85c51d0a26baa0bcd310b8e3372a0ac5cb1985504e0b983a0a82318bc12d864ca81f14ec4f1540d8c461b0c3554ffb89a24e327aacf551ff6182c7ab4f558c0e18147aa540b86d20dac01b54098c5e090a9dfd3bf0a31501e28c940581fe15fa84dc14321360852a01c43509e1500634a8d68a17f019c85f4fbf8bee3efa9f8c5830e3e4fc24f6c74913d94ffe33d8d52a7fb17ec7df53fb8d8a1c1a9fcc6c90e0d4fde16c8708a7e717ec3aa53f1a75a16b29c6c589271944be362912ea7ab1b1435487170ead4f463608708a75f0cc45774f198a96028c2824d0d86621c225e7c54b0e192d1e3a28f1895df08342134aa785be0dd253bc48d24f527de21a84f481b31ccc36489f6805300a45a380d887a717d43ac40d981b200a434d84cb275d00a61e98a770b1e17ac9d3802894ef1a6c1f383d301b2163c2f581af154e132c53b8d1d151a32848f08b0494ef343453b8bcf15dd2a9e06c83d30b1e41f46be85cb19e91abe19e82b081b31a6c5538b47154e03643578b67169a2dcc567c5f314491abe55380d9159e4f7437183d309ea0f9c21a844109961a4435785ad026227cc9c3d2ab15512b3e55380d9159e2d9c5a68b73172217d4512503b8c46362a06cc0d916e62a9c5b38b798996403206ccaa7159e0f9c34884cb0dc64f7435783c3212a1b0406c876526f60fb41948b7913e640ec579820d08491abe5428afd1ade32546c58bf5041a188c357842705b248c29afcbdf19020fec6b452f98e922d5e31a872e959f2d5c1f384cb13e61a1456752cb80aa03f40594b57954e132c3488d5b201a35ba5a3c3e7168e184c9e18b569e3f163c2d3922d16ef10d457fc05d08fd2a9e34883d307ce163c2f592cb25f23c7c5bc8b770b1e17ac9d381af154e2bcc126858f15fd3c7e1e983e70b1e17ac9658b7907a6) (q (ReplayFast.packedGroup 6 0x137299cc09126714d6670e92431c2909fe13f90b52156000c9ac549d8ca614bc3fa87cd0926500e00b87c4a6e7142ca01529b85b2205a8dfc30121264ccc1188e191c9638728c0c003001e46fa890ce1324ca448276ece1b1da70a747104eb983fe325e0bb8e210337066c2558da69893077c62491811c2d31260f092451c2931163e28e26981f0abc7104c0d83363882330c66125352ff625b8efc97ef4dcc64a4ba9981e31241f78bfc973b2fdc64b83ef18892e6e5cd8ba9080230325cdc3fb07ea2e6a4c8cc0f07f60fd45ce496d92b652a44c8495b92b625b26eacdd5030e3b4a747d49d29ad38e60c3818d031e3a3a71ace3505ba0b6471c4e359c6a0b6c76e4ead98e628e409e8b309c8b3a7475c8e451d593ae620f8e451d7157fe0fb81729ea73d4c6c555fd8222413aafdc05d02b957e607884b30ab2444c03c55f783fa04baafad0f70aa957ce21a8480abe3110427795eb0e5d541610d861092b754144ad53c98c624f22af7c12b038554be082952e9b5306346d454cf87f6533a9d5cbd518620fbc63a51d187ae5322735d4530701390e0108035090122ee09e92829167188c950485f835a47440d248439086217a456c0a3056a4802449c20503ad210e42188bb116622b4449889f856a026c04a8099012e028c7358e4309a206c444f52bb88e65482952c7290d793c4615a93aa9e0b091417d4ea59e96060c7774ea182fe3aea74bd2a51d2d39467288f0503a23a92729c5272575377e0e88e529b633c447504dafa15e06ea6d6cdaf1bbe36b416c8db09bbf0b6c16e8ddeabdb034406784129bd70d0417d4ddd8136026435e4daf9b5e377416f8deaa37322e48dc8516abd700d4019836ca6bb11cc9ae921696af1d145ab55e98b2a17a2af3c099013646429b4c47926d15796317825d242d578e1329216abc30d3c0998372abbf1a2c82455dd864a1ae2aedc9c70a96269aaebd5d716b549be080926eabb3138435b55d788b22d32119c22d04660dc213ec22d04f9575638e8370ab6756cc4e055d38a1a03fc299857aaba30c0413d55cf8fee144aae6c51123c5572e14682b0aa6f03c4a9b55c989fa459aae3c69d282957160d282af034d570e53d813d1a6157062ba94a4ab7f255412689d0ab7b298c09c8a0c8ae715cca52c21d0c2d528ea5294a313910eae3a483aaab771cdc2008756ab7318c435c55658d86559496655b78c6256d637486b8ab671a244e355b187de1082ad7c2b5200d56b62088172ab57048401b54cb87460e9c0ff94cb02e54b062048b4a9f031b049604de59bca12ac7c05177804245daad4c0ef2219569e02a80b8ab4b11cc2d355a3869a0dca3f0c0ef05fe08bc01e82d9066a1f8412942178c12085aacdc06501de0bfc061509b8222078c84d54f180ba169a785c63129e13916acd8f0b1c89002616f801700121f2c3c3877324aa095430f844f0c81568608f81230bd5567e2b58512ab3b1b6c8ef50e181320c7c870559b83a63912720c1d3039a3902accd36513c1565e4eb85c91a8152c6186827e993b1c94a584c0f993a303c2008baaa29714bc8a5532b807e10b427f932b2b2b039403d55938ec61bdaac8c53509353c3e30781090c21396e78781d1039a396a787ce4903a63c3a750cea11c4d3a6674c8e1a9d4f3a7c0e78eb09d433acc0e78ea09d333a640e78ea69c8b395c0e68e449e17074478547c380860b7c3e192548fcb1eec3f2531b831e4c6a6e2c18f030a3712ac7c03102a95636017847eab1700e405255898982185aac3c12102a9561637682c70d71560e94282ccab0307f41ef91c6aaff176c0e24439887211faabed28520c9429618190a49d9b0794766557b896a4612abcc03900f155de06480dd0af5500e2999402aaeb4b744ed5573814624faa87c1c31d23007cab94dbf9d22543c6df47d7845e0b643eb5573806611faab8c03500660db4888556f9f1a0e147e54a758fe21e3a51aca75124e083c51a42ed85ea0bb412154e7824a539a82bc04f20ad056e027815a991b05dc0ba80c9003e022a3fbc53908761272008c7f70926004400b9092925724ac6468991040e28ea495c92b14fa08144e4492b841e0834495556d8a621b62ab5c58b0edd55a627385eea7874f0c2f4513580be44d413855678e5217aaab2c4fb0e0d558e80a85a6aac315fc2708518a6f74dec36f86b6aabf13b42f4508d81ee148c846555d80be5382aadc5dd1e2d42de0fa8097021242daaacc1f5038600943db512981ee44a23b8c42d00961dc288ac065222906e601d8113039a03b40dc950900f1555e04c831b01c1555608981e10371090616882cd04821ada8a7c60703ce453aaa9c5a108b949f635a927caaa303fc299850d016a008c2774e918312060c748554f8c561ae2aa6c54b0c19552e36e86b8aa9303bc03d5547a0a6228aaa2c3f10841550e955888aa5d717ac1a892eaa62f3bdc98b8dfaaa83132c35b553f8d6a13c2a9ec24d247523de0d890fe919b23dc34f88ccaa774d74326553988de242a87ac22d21ea3d0a9cbc6b5272d49560749254832304740c850198e864062993c069264d122e035848aa547024c951504f80ce413a8eac31923a945be183916eaa6f12bc01f80788f9f1f3c3bf8077000e09ea553caa7084d54d602e905d02ad54c639f875f064a4c02a97c04f01152eee360870692cf) (ReplayFast.packedGroup 6 0x485429585dd1c5914ae28e8033003e137426d842f085a13e47138e2508fe127c25c8da7205e01fa1d4c51d021e00c429e853b1c4e38b471485dd249210bc33940178536386c03481251c2a023c1c6810f006207ac29583a90cea42bc00b851d0a7a14ec3cd8e271c5a38a43ff85dd249210bc1e3866d09b9005e33a90af0a560ea40928e1503d60a6c70d808f0252049c1c68031218a193c3358e27292e387498486a30d6a38b4714852d0bba005aa4bc1eb071a043c0198231078e4ce486581bb0a4e1f2c2ed8e29219a13dc35182bca18b14ac1d481251c2a023c1c681eb0536386c034803302521fb43cd87ff0cea42bc08780311c5a431471485dd24920f1c70e93090d464cf626e842f0fb5431670a90c5227f17ac27b50c580d21a8c35a94971c391fb6716852d0fb7589c71346d98cd61fda33ac033024e04a4295877f024a38540f5808f071a0a6c70d80690752030c0158025001a14740708e2d0a4614b4713866b2c2e43421d4c0250056003407183a901c214dc715452b804a00ac006852b01c60ea40708e2b0a6a19beb028e268cdb1a8c9848e1c8a5738bc33781251c2a023c1c681eb0536386c034852b0f361ffc3cc87ed006638b433686531c4e1fdc24c960d1c5212dc71585dd1dfe3892336c753071a55b4351866c8a5714bc295913e8cdf38bc14d8e1b00d20494327866d0cde14c4716466f8d46193c7178e1503d6023c1c687990fda1b643a98e2c8cdb049470a81eb0536386c034838d00624c2470e8231078e19b415e86a71c524ce401980250056003428e85250a5e13c47158e270ab645fa336c08f071a043c3ed90cd215e1e4c0dd852f0a56176c71390591c510a6ea6b8129024e00c4146829b1c4e19bc33a872e853704a40938031051a049470a838d0536369cb0e881b0cd919ce26e83c32c2519b6336829b1b4e38bc297806b011e19ccb1190b0903707b47164673801a05ec0bb438d85fa19cc717803110360e34332828c871b206cb158e1f06060e32339d62d103519b633686729037386c18683071c4638741ea8e1b001a0bf41868e23060e38741878e2f006600c416a8413241e0d9c85086e91c5a04a4b13881b1c2542863ae86b30e5d40be0bd800d24ca43147104f9b83e207b40f38e131c2a385c092800d2c1e05ca3e7c1e7205d0aa629283110f2909de0768115831e01e2006d637001a04542598e2a801b04547159609001a388c0ff8f42801b045471583a904ee00346d38f9b0f9e385c7698e1b00d2077c18680c30f7642847098e2d0c120aa4b1a8218a25b008c04542a9883e0aa2850ced31c36045471583a91f36077c186912c9f37023c70a81fb1e87384c2dc8e2c801b1f3c70b81151c560ea47698e1b1e86023c001800d1c2a07ec0fe8e131c46060c7cd81669e871f3c70b81151c560ea413b8ed31c36077c3c88e2d061a0c043048e232c8201fc3bf87bb084208623e7c1151c560ea413b8ed31c36077c60781f503f2369c70a8e23011e0c343c843a981e258da13bc64f2c0a389c13b8da7097e581471380dd093509de3e78ed31c360c3413b8e232c8242841d447cf8c9e581471380dd0f9e45c471247cf807e58f208ad6371da6386c03481df022a388c0fc81ff03fa590470b8e131c2a38b4076808f1e864cf471387cf1c420aac8c28e1f1c4a0c0401f90b08f9f14c42948e2f0f9e38a299ec1151c4638b40ff85c11c253d0e25d881b8b82389a08ac1152c351f3e21d8efc822b58cc08a8e1303ee385c0768e2d03be107c3e7860704311f3eb1981151c2607dc70b80ed03f638540478e2d1da6386c186806903be1ed43dd88130f9e14b4327963b1c4d1ea638390ac822b58cc7698e1b070a0c343d481151c2e03b440d91b52c851ea63d490971da6386c1c281df267a3d0c07796439c320a8c70f50a1a14201fab20c1f903fe385c0c18e12ac7b58cc7698e1b00d2077c858808f1c2a07ec0fe963cac7f4a1416a563da242388ab1dc5290fee38a2b1cc0ef2c6d04560fb81f51c26045470a43a983f207fc0fe8e170752384a1c6c38d1c4558de6078da6ac6b07dc70b8e21031e0abc6d35633a4ca063c0fb8e16ac630a7470d562f887a16b2b0ec0ef2c3958b6182961c87530ea470a562b852e3882b14c0f12229589e29e849cac4b07fc0bc5623807a0a42b10c107226d587e28f842d09b1587614c8e1e85370a6c710561b9c3e58661558e20a2331c1488c509fa13e01ea89fce290fee389a87dc1711c250b6617f82d9227e43ea817c523205d585e24f80e31c56498c0828e171b4e58560c7807e866f1c1419b42919c420a4470c56138d460b52b08c1e50606204a060c09106121e5205dc0c10176583e0cc8e208183065cb0480c11c5502ee0d683930176386aa58d60924c5303633187f68177369c0bd8383017614740d6839507160e3c71180c11c5614842598e2700fe50dc3bc864f296103060b5816d0182041442f40c182da01bc0bd8383181a369c0d68393072a0e2c70d80c11c4e10fcb06c4bb22fd52c685594b0818302ec060851d0956149c2978e291c5e026c070831f1c3a08c413c909f00fd582e21d9022ac13148c716524fa222493ab03c12502e558162da8e2cac0703c403d42a99c3e0aa4710560185b20cdaa6bc3931c4152a60b683a4871b0e34710401780d21e6c84987ff002e))) (q (ReplayFast.packedGroup 6 0x369c25980171c3e041c70b81ad052e0e3c1ca838b1c36388ca1b830d03ca193c0874017981e14fc008800d02e6001c194960f0219001e0038f9b1c59001e0b88e2b0caa5814713961b1da6386c1808c0f1b4e58e40038e25007e12bc88a91810126005a003c6552c0a389cb0d8ed31c360c046078da72c72019421980070f2a024c714819b0c9e460418ac49f2091066eb028e27012638a429c9170800f5814713819b092a066c32a96051c4e586c7698e1b2c7214e471480930932193c00391bf1c45066e6078da72c363b4c70d849f033506ee01f84af2c0505c618a86c72c0a389c0b886751c5238bcb028e270a6a003403986c703761dac92b8e1d0d4e3b4c70d82310caa586c180801121961f2c3e990cd0ff61fac15e86d707861c0c2bd84f909b6176c0d9838c837719d471480932c0a389c29a865500e6586c7698e1b060258e400687812672001c0dd4781ac0a389c36381718c9e5642003c6552c363b4c70d8301181e369cb1c80650022003484990b5000e0e0c1c290b102e2384a3b5ce2303e638b2363d6050976389a33ad6050ce7389c336c4bb20911956716961b1da6386c1809639181e369c32a84051c4658147138073001a148c29885291c5638bc714832521711956008800d02e602ec0bc416387060044006817b02c643ea328c6c7102516f617f96008a571304249c50b0af509f613e803d213d05c60bd8170882f1484250916083370c04b1c8011001a1df43e6807f033605ec932838302e1101670981ef22410f26315864c862b3884b1896191c3e388418a8e172c721c3c360853f001a01a418082af054a369c70c822d031e46d488683830ef21e0486b90ab0fce09ec1e487a90c9e388c16c8e2d1c3a0ce43f98e2887931b0419287a91c450c5608496390e1e14dc20283151c3a1de486b84171c360c8c1e44315981e369c29b8011001a124c18a807e892712c42558e251c4e198c8b844178022003485590cb211e193c1c1914d1c260e1471183250df61a8c8b74405821214dc0068099063e438489b80731c2616ec71343c9801a01c43329557052a1bec70e8e190d46491a1d4c43317f90e3620b8e148673079c93f431582f605cc932429b8cca1bfa148d6091c5506ee71192571c3900460088f42833755240038278821f460485a401180660a4471783150fb600441488e2f0632387c1918e1b00d2049470a83251c460c7c70e83c7046258e414d808f071a043c71082af1b4e0ea40bd819b033201fc70b87790efe1e0420f90d70fd21eac40987bb0fce0ce42028219057a06ec2939250875300441488e2f0646386c1d4831f1c3a423c1c1800d02ed0ea600882911c5e0c8c70d8069024a38541928e23063e38741e382310632387cb1c829b01be023c1c6810f00661f2c3e690cd0f5a1e5415e81bb0a4e1a8c1d4431580220a4471783231c360c7c70e82310632387cb1c83251c46037c0928e150252049c1c6864f0cd6389ca4b87d104f50a4600882911c3e0c4c18a8e1d1c360f243e584930c9e432a249c3c90f9600441488e1f062a386c1898e1d0462311400880df006612721e4c1251c2a00441488e1f062e388c1898e1d078e0c5470d82310536037c1c6810f006643343d682bd03761a8c35383a98bb613dc71442918752386c0928e1500220c84711831b1c3a0f1c065800d0522107c70b91ad1c410a46b1c87d705210ea601983a90a4a14bc715960d1c4d0ea6b1c9637053601a40928e15011e0e343ca801101be00cc00683a91c4e194ca4e90b50706325a1d4c49d092a193c24f87908537049440d8e14802304a4093803307520044713904d0939005e714864f0fed00461e48e2f0056009400683a901c2038c00b8e230536386c0928e15071a194c29784931c2e0784008449381c6303c93184a72296369a1e4c02b004a00341d480e101c6005c711829b1c3601a40928e15011e04a4093838d0066124c32886a30caa38a42de83c90fda1cbc359841b1c3a0e0c118908f0f961f3486687fb0f2a0af40d9852a8793003400b83c91c4516f600681270252005c71186510caa38a4327866b0b7a389a32ac6b107921cba328c4930752005c7118129024e1984a6c45bd8056009400683a901c2038c00b8e230536386c0928e15071a149c00881e11c2e303c93184a70ed6369a008c08f216a00441c18eb8892700ac012800d0752038407180171c460a6c70d8069024a38540478129024e0e34087803300621d743978e2d03da124c71485290bba030c3cc879b215e425c3ff9249078614ac16a8e1d211e0e0c209452b8d4618c499e44938d6244fa1e4c75d073a106a1d4c29b1c36124c1d48e1d0a3a005c71181251c2a00341e48e270a7214f47168e291c5e07b4353916c87930a6c70d849307523874118851d00d2049470a808f071a043c2958e2f0a7638b471481ed0186424c85786510caa49241e485bc8a5714740928e15071a38b432981ed2671124e6078da701de586a1d4c0171c460ea4710838f18910ea628e829b1c3601a40928e15011e0e3406187990f2a1e6c85790970fea1ffc1d48e2f0a5614e42998e271c56194ca01851d094e124a295c1251c2a023c1c6851d0536386c03480c3215e1e6c3ff83a9002e388c08780311c5214ac16a83c3249238b2295ce290a3a023c1c680690f361ffc3ca877d0d46) (q (ReplayFast.packedGroup 6 0x540eab3864ca9fb02c40aa54db83fa386aa6cc2d505f5535e14c931905f552c618683091f05527698382faa5ff360497f8a8ea92f247c517820f148551c6807828d0646553a9a5d34b1af951769e190daa5e34bc42f44b9d839a53525cdcb9b1739512e1fa90e4a8671c9c396963ea863049cb125403825607229fac7350e7a30129acd4db1ad14cf60a4814f006d45b6084916c837307840dc452b8a6614aa99cc4e32bd14cbe048959aa25303bc03f4e178a4a44a2002c1eb00090e661cc8e16a0af064c82b53278c6a561298dc0e52af14be601c9594a4ff0c5ca4d527d8a7649f293bc1cd2aa949960389556a4c71d447b441cb83f6072a92ec0ff2b994946292944aa37f0d9497c446d815a11b28dac4332c5d46ce66985f7198d461682491850a2d400635b86bd0a7a40028d6c0fb23c512d625a917ca35305540ac805d12153ffe29484fb0c123bfca3890c283430684a974f9f85b6562a706c06703de1e62705c059086a143c23f44938a66124a6f7c0e91bdd382618f86b523e9327e3928f9e97172e2c25584a70946382a5c5cb8b096212b47064b8b9ffe12cc7044b89a65e3f7a5b7c7230e56303a235c56508d6144a59fc4cb0a25295619686cb0e111a6634c8b8a92a30fbc836469994aa2dbc2e689510b962cfc34c8b89077e40dc5c54b8d880243ba5c4cb89171a29545b780d9193d46761df9036a0db0d44836519b82e640640bc5181a5ea466c2d44b8188c2169a532c3f5278129565c5868923f629945c08a5517124fe45c6516f92164dcc904516383fa071a596c3ed27b52996596860f0a7e29545329162a2db14dc05e4a6594ca18428b1cb8917761d928b0c70f0c1d4536551856b04360874902875f0eca1c543a3831708262a8c2b583e70052567c28b912180b24bea886c70f0ec943ee30d8656a1c304dc97350db9e1e15ec30750d7827a075a865d0cb1b3a1b446d050cb8d8a1b246cd50c59b3e36943618da29d4b3a946f84009845a01a416f8043011a1f2c00487870ee61db48a095e104a542d605182e6a1631d1c1d195ad074d428e318863505a9427e27385e90b2e055c02e805525a941ce35e86b71c6f0c7c37f49a9a86650c465c85cf135138d604890da9c4f389c71a8e369e7f4b8c54f8f3f28be2a52826c2cb04850ede1db90369e7f1a6c79f502f9e723b8c0c18de69f370c841464f4987de41ca79fcf3f1e92172455e4f49958e2acc49883bd206e2b2c80c874f153e1d049a28ac49e8f081483d4f3f87622a7c0a889311e7e0f941be8ab30e7e2ab41f78415228e05947774f438e4a3cfe1be874e9dcf186c95847d787da1f5a76ec6c10ecd29d6022845d14ea029a76dc6190e2e4abc35c4ed384fe1ca4ab44eb9877e4ae2749c3f521dd39ae33886bc9ca7078c10a4e2f831645ca0dcc189037138b63c8863b20ce00840aa4e2b8e8a1bcc3af4e298bd20722713c09d1c6a3b6c16f8ee69c4b10fc24a4e23804200c40ab49f5819627d2710c0fb016d387e02c91949c3b1d143b14e1ba2c61d8a70cd0291c26132270bc1ff0642104a70ac3ef08023182709c53309dd37a6294925c9bab024c7294dc783f2089406584129b83031406782249b4f0ad4a064d67877205442d4872d0b22164c7354c9786b653f4a2e4c49823e07160fa81c4988b015405a4c0f887e12625fed4db1b0925b601a82cd05a60c7c76b495b89ce46a240dc63904fd1fd62a587068fdb1b743b047eb8dc246723edc4750b590ebe1ad83af029a0e023ebc2b307951f4e10284228fa3016c02881a88f5b0bec1f393970a2d1ea629f86148f2300cc01181548f032c1c579854b15a51dae04d807106464fd236bca8f026a2e3a363cef51d8205fc6fc46759aaa17dc6b34673938e19be2e289ae8cab00cc27744db86c6540a21cc4391d2606346e34439830e06046e044058e4a1cb41d243958c6218ac3504393a42a10e435b438fa36e5704070438da63637521c5c6c30e0d0b66360954e858b1e840a14297858a1af2148c0370c720b2c13fc4e70d7909ee10283311e8e3d243538f3e833714640b8c0ff0165058e39587230745043e29181f3102502f619292768177047c0e2401792b625b41fd840112dd0046088838521e9003e07a91b2801b1bdc37f853b0d79001e76e8e21000e0c041558e1e800f001c00694b1001a303c0088007021a005c714800f0ce5005e2948e2c80230034003810b0521003e2968e2c801b3b746078da7001a043c70c822d000e038c06580bb02e21de485582790706003c86b80171c3e0b6470e827b0022384c05e9243264e07a470a400f821e386411681710ef242ac13c80bb000e038c6078da700ca058c007881282e3043c70c8c0f1b4e00f4008800701c6499403b410f854a3882007c091011e003c70e8e151bd209e205ec0111c26001c0718c0f1b4e024404780bd1c3a38546f490a2802f02ec0088e13000e038c6078da7020e385c0f190a30706005c048808f26b1005e0088e13000e041c70b81e3021638ac0718c0f1b4e01944098779002d02ee0088e23000e038c6078da71da6101470d401789665852008c66f002200340bc8173017605ec1c1800701c603346078da7002e38ac931810b1c2e06b470f8393071e0e541c58e1b1c4650dc18081e50c9e09fa00bc011001a05e40b980bb0706001c07180cd181e) (ReplayFast.packedGroup 6 0x1df440e8ecf1bf120760fa81010c1e08923cfc17b21be1b1a052c2db01d23b040208ef5022202943c487a1030205020b3cec11dea04441b78f4f02fa078c1f4879f1cee01040e980e7028242743d08789014a1f840b38fcf0842392c16d8fa68fc30f947b9838122820b741af8fb929d23e9a3cfc3e91e9e0f941b787771bf21e947b9838124320d7c3cf80cb019203f416684131f723e9c7e7841f0fc11e7e1f487a507021cac393872d24323d3c3bb8df901da068c7608ef502fa0f9405980b70fb601647ec864d0f3e073479295ef03fa3f3c3b180168f3f3b046fc803b06de24943cf845712411e9602b881d0165059e0f28111028242743ce841f0f4a3ee40b3828f1f21207607d8f4f1d8203e46fc8189007603f47dc80e307ca0dbc40e8ef523ae3c9408981cd03c2050484e87a3083e1dfc7e790d307323e4240ec0fb1e9e3b0407c8df9031200ec07e8fb901c6032406583e506de04440f1962f093e01e43bc877b0efe1e9484c87bb103a05141c184131f9e107c2e28218ac5f03ec7a78ec101f237e40c48161034658bc48f8983041a184c4cb562f81f603e47a78ec1022237e40c4803b01fa3ee407180cd0192032c1f2836f20b63e9c04882ff2c5e3c940e681410f461dfc767562f80ca070c019962f0ef258b2b17c1e31026122424a8fdeac5b00ec076818900ed1e7e6fc8ec11dea1b1c088879eac570444074804102821e743d087a50f12029416d8fa7203a55f47c881671f9d585e04882ff0f29578e66e85cd1341431686590c4a97716d42dc8ef88faf145c74485128d07115c32045b78b8e29322d8c5b114c616dc54285c70d2e29322dbc5b715161ce42d88a630b0a0fa450683e714560d2c91e45b78b62298c2e3868b149916c62d883e9141a0f9caf18a2a8b6358ac2c485b707d228341f38a2b069616c430c86310e421ce454545b18b6258ac2ed962d0d0628842c485b707d228341f38a2b0696214c42b8a390d7a0acc16183cb07ea2a4c3a387d7151652ec39c9616a977119c23c94baac5b40943074683ac5616242ed85b70d060fa450683e714560d2c51c873d0e42404430c82b30d721af429d87b2ac5729bc2c785a907ce28ac1f495bd1419589616186392a154e4e2c796228b6f2a349c9868307d20f9c5158a0d069616dcb11d5bd0b5116de5468a570b06163c53787210b6e28929c9c61d0c464e4c5424bbb8322185a341c683150a16c45dd83410d3a15ac38a8a4d0d0a1b04545961d8e7256d624690fa97770f9c5158a39151e2eec54983f52b6a1cd43ab875924721b042fd8a8d14de585627391deabc7414c09885aeab6b52545454bbb8d062a1454783e9141a0f9c515834b17762a2c39c923d25a64fc622393f0977756d45dd5533881e54caadac6832bc62a12a7ec6e925c92eeea7e853f17764b92a9cce250ced53f67158683150a1904223851b0a260bcc2d387290b1e1644ada84f6a693164c0aa51e58b2653f2341c3e714560fa450682652b7a4d72328d5a50e52485a2d8c5b10d2e29ec2e58a4c8b63194451c83e70b622a3c342869d1516293439c848d08462a2c5428a2b07da0fbc1fa8a2115261e2c36090fa8b632a142d8865114f60fa450683e714560d2c8f28683261e2a2a8f2ca0d2a721544526846927e11a0e51c83e7145629ec1f48a0d1d262a4c34185b10ca20d2c390911f14421f5c54691e50d82425426593490b6e18329a4c53f0aa2144c2348a4ca3cb22743c5468387d228341f38a2b069628e430c861d151a1f5c37486b9269228822d8c651147229ec1f48a0d07ce28ac1a58a5723ca2a147498a930d062a3c2a5860d0b6216dc91e87211516578e30e92e50dd22a32341c68324b25852a9cc5b10c19479652b865114f647943488a8ea3cb152c30685cb0be62934a9c8a6e8ca329ecaf1867f23ca1a141f48a0d07ce28ac5428a8f21ba09448298a39041e04c491b8a4d0aa20844101859b07ce28ac1f48a0d10a2215451c870d0e0e0cb420f86c121ca461c08982b3028656e43ce8651151947968f28685151d479653d8a570a960fa450683e7145628e4108820f0406166c1a5885106e6437412280470e1a1fd4194832d083e43948c381130566050c17d879d013a47948f85619858618e412155e3951658641f495e31419586e239890aac330f9c51583e9141a04c452f873914f60d2c53785890b96293490f9617a47a2a12b0ac69d1499578e1f3942fa0a628aa4a5c62b2bc5175e4a585d7285e2d424a5c949129a17444a55613836255522ebc5d70ba62cd2303c1b124d6181c83d5233a5562e7a17cc2f305f2193491986bc9e0b0274782560fa99e308ab04c6e923bd563600e958cac0b28bc09a89828faf1ba43c587d72b71580e513813512e1580629d84eea1d306c487455e983f2386a6dcc1851b71573604a82faa79f106418b93ceab8314d43074eaf9d5e215aadec13120a556b60158154ab37081471c8dbcab2b00cc011815c9447006c012806d1445562e308819903ee561286bc1b121ad28ee37691de9423284c5084a2382ba06a23f2c25704c600da19ac0f3066a1f9410c4a13944628ec2008a12ab0b3c3c10f8610aaf355e4ade8137026a2d6aabcc9af125204f44aa5557825e3c5236bc6d713b955561f7917a94470fd41f78a22aa933f3c7da87051fa541a6af790690385))))) (q (q (q (ReplayFast.packedGroup 6 0x20b445580d5018e01bc03680250036211244ec8ab00de01b41988dc5104122261f794f52021211610f884502aa04d4acd402780e20ecc01340d78d861a62013c071004e035c1df88d891031b0468641a5a1923bea06bc88901ae01c41dc83bf00de01b40d2813125562202444c071033e222490f85af088e01c41df868b12124b4c4814889911201c41df88e891170fb476e87f49113035c03883bf10a601c41dc936d1101035e44583bf00e32224467883500e22224037806d11d2496c0d5813102a2080444080d72a86054444081311f3a551a06bc8891156245c06b889d111501c64678889115601bc03688bd110220d403893a9035501c6038806f07da0e8444583ef07ca228a45ec889119e0dbc2cd806f144620d206bc8ab01ae03541c183fb083622f2467c06f00da0e3406a80c702f6087a44ec06f00e222741d048bd80de22f42dd8eee911322ac444806f00e2009c1d083ed00da1a5434f8689119e234491d824520f20ac2469c61b0d05222634d88890d3e22ac46e802711ae4e9403980710d821b2436288d12792234a45ec07300e201bc45e48dda06e1a7c46e48898d3e222245ed56f1df122ae455869f117949fe31886e92731405e2c79016a4e31cbc1f09582a4b701b403781a8a3bb1cb42d451a18d6e1af418f9582a31f0c74a19515b888e4f7a589c35106962c4a8a5d16b26013ad617487069d2f13f440c4e5f87aa4c6271fce3f1d2d29f653e81d1039e3ad253ec007039a397a533ca670bf629f28a0c5131e59394604b93629c7f39440e981cd1c7d39b68a08e7701ee39b28a0c0e901d63ee220ec75f0839446621984b9019a1252885c5c718e5393604680931c9942fe04790be8673182419c50f7819e0f9420c50df8d8a3482869c51f09fa154c87b80a89d0b10ac85d46739d0a19ca864c5b90b763fda85dc06b0a5e432284ec1c7025d3bae777841f1dd53e8e3978f9f8b2e165401b4f259806328c1f78c4c9e1b1ca4aab4ed58a4a1c142ac4ecf947641ca766c7630c2245b43074ec98e861d3a750c0dd09dd344622a94349a03021410e810c945b15d438a4a139b0217146a54a11891a36c24f4c231060e0aea4f3d2772a1258b24f2c63905861ae20f0c1e103d2078c0f78f0c83c327940f081eb1da927967668ec89243403c35c481d9d4237c23f0cd751af51eae80e909107451e9629d953e8f47023c88543398a3e03d419c915a8f3f07f41ee95ee8f3b32bc68084571a211b66072914a8d8f032406e857e873328445098a2c85eb18dc31c933c85d313ec35442b980524822147c06d009e56aa0dbc31d2bb9059e0fc8224828b0224350412d8a4a4462052cd4f0ba63612002cec106de0f9405291d71e4a044c1f48145070648643d28e770082074400281410f3a1e8c3d590ab025a392c1cc81671f4d04b60e88113011e3f3c0f591a1025a3e9a002d1d71e4a07440bd80051e9e06241538df8800b475c79281f7208a27d410f8df924e6038c0838fa71f7200147cf8fcf0f120e643e68167a11e3e420a2c3e907ca02948eb8f2506de3b040b38031024e0e043d28e77028a05ec8b591d71e4a07440898fcf03d606dc857828f1f4e00147dc82a1031a37e2147d1d71e4a023c096c2e9203a49cc18f8fb91f220bf47f480e900d204b406141b7a3ae3c947e781eb234206dc7d38a1324e6098618f8764828b0744020811302821e743d581451f720ba41308fa703fe46847e7414583a2044c02081410f4203a40a282db1f4e40749399065063e3e447e78fe900d207ac09682b882cf0f9405291d71e4a3b040b381cd1e9e07dc0bc4167814a05d40bd83e91d820f9405291d71e4a044c1b7816707021e9473b804102821e743d5817901b6077c0ff9273036e3f3c1e38fa684c30ba47d391a124b63f3a0b3c3e91d820f9405291d71e4a044c1b7837906be3dcc02381410f3a1e8c3d5877f02ce39dc3bb8df92b523ee4a748fa723423f3c0ff925a82cf3b041b783e5014a475c79281131ee6011c0a087a10f120fa40b387e10289059e07380e51e9e42ec6fc4145822607448c740a5828a3ee405281671d823bd4088836f07d2456497d87771ee601646fc86c71fb256a43bd90991f45051605281671dea0f9476082f5070248641f4835f0eee53a43638fa724e23f3c3d382991f2102960b383e51d8239dc0528f73070248641f4836106be472c79281d1028a3ee4a748fa705ba27944f389e907de49c47e741459d8239dc0b383e5014a0e041b091cb1e4a0744393872d07d248647b98ef506de0b7cb1589e513ce27a43cf83ef03f23f3a052c2611d82059c77a83e5014a3ee4174828f1f4e3e440a286d90f4e3f3a36cc1f9062e49fc209835b0e8e0e9a0a2c2a10d8d029673b808d1dea0f9407480a5046e40749399065063e3e4406d82fd1f9e3fa40f7838502ce3b0477a81110f3e413c096c5311fcd029673b8ec102ce0dbc7d380a503a23c940fa879f103a0a9c3c481671d820dbc7d380a503a23c940fa83e5239604ac3cf812d01d2010477a811100ce37e4490849f00f21dec84c81450b363b3c7f381f10b82585c7ef85310db23fa2767cfa705b63b0402080e9015213e47f291dd1fb209a489e49219f4e3b04074836f02ce02940e88f2507ca07d477a806712423f7c767961703e23f9a767c52d1fcd248682491c6903b) (q (ReplayFast.packedGroup 6 0x336a44ec903056e278c3608909113a329c3fa8cb8913b280415b89031212278c360930107da22743838a3d0a96182c2118c50947b32ac96e8cd89403240c15b8cad19ca278c36089090fea3352481c339056e339c481941514021cc441a4a018036317c46d8a01177e1d1c3af876307da0c94208855d14474ea43094a0186a2555480881af056617ac769858319ea1874390491195820fa459c4909906a436c39293c29207505467382b711564b4c67788e98e8a20d246cc747106923161f48ac28673308460a82b7108a171460b42b7856e1a6c19c48778e4e1cac1af87ed20ca552a15bc2b728291eb63189522856f0adc9d3833889a72b44498433989a60ce465b8c1519821eb459a8a3f069606c4a1283cc8f5b0fa4481433989a60adc19c87ac876f4124a914339918a0ce459b939b14810ce6462833918ba2d04525813d11b24aac4cf83b717790ce646288e90b0e13e448481b10b0e4ba48f389e326021b041f687070e1243941e782ff164221dc19c8422921327f41a58689261e291a474cc571eb22cec52292ab176e23641db899891b3081486b48c587d223146678c55157e0ec45d983ef24cd231646c88c518ba0ec45de83ef252a292a461c3511185231647488c513d650fc51748e991d206c48f384cb13c64c0436083ed0e0e0f3429f871d23fa1902474c3b1142923667ce8ce491af0fbc83748c5836250948bd47ad983e301c3d68b1b118a04f451348c5a5562e4c1da90368f5b0fa4a1f8aac89a7330c66882b709a630846738cf919ea4a241228c5f118a1eb45df48c586a20fbcaaa9287036216c456444d399a20adc6738c2109a6231467788c78dd2470a462cc2109a648ec1228cf918be1eb68e186c11a1a1c1c3848ac90a7e0ca43d68a4d013a0fa40d891ff1685134e26988c518be404415995b719dd2316a7e8bb889a7161c30d8bbf06a2454215bc4d30d360ada269c4d31969224e268909489a7330c15b868511ad110e26585de883b236439742b7883a110c4498ca9182632c46288ca70d1232cc65688c7118a32bc36192d314aa518c91d92cd281a1c1c384845108b62aec12284d305660adc19480f705f6244404e926b0672076451e4893883a224c4848cb728ca23a2484c893088624242688a009213224c20e8443197e323c969868919d5224e20e8909112632ea484cc1d18322d2460a4443996a10742218cb7197e32ec2688909197a1d144f74911836606d48544909a59a3302474d2dd1999110e20e84431126116496e8cf49127338c6648587203606c45224443983a2d2460c441d88862364b04844311b21ca420e8ca91826314465986b70d7a1b041598d0d15760fa4474441d883a224c6608cbb197a186c4888903957a50fc6294893883a110c2c1889308b2288c77c4893883a240c664889318ad240e60c89091829107622189030dd258243948725088240a406f80dd27321d9c145841c920732d446b8cc291b31c948d5844091af339c22c92d319dd224e8ce8a45133206c409b88928887235c481873f281e1a242218cb316ae2aeca1f8c508887503c2778443166623646608cbb197a186c4888abd0d721b046868c5292230fa448848d99b8a23646644dc5a0f211642c38dc514470fa45115079a81e1cfc6728b571f3b2b0ca1f8c5696af13bc22183e925c657c2599c6b513c524267738c1a920753f435048d791ae240c4848b3316ae32cc55d8f9d18a12d5e4818b3312062d5c77c8cc1157a314c7cecd0d0d821aea77cc4591b8b36a49698ac526622cf26d4c3bb206d2d5e56186bb0d8233946868c5696670fa435e8619122232a46098ca7195a32bc5998587276124464888cc9196e51942c28a22922324445ab8c15197a2cd41a5858926e92d5e2c3845914474b4c59e8a47122f04f42d14911983232ec6708b3b0b0e0d2c9ba490991ae1a84481c6310dd21afa46bc8d726022372474cb33276a28f246ed6090d412366665946525a5235e15983ed11ae236439f957d07d2582446e8ca918264ed459948dd91ba33244748cb691bb23744748c15276a2cd2474c45925a6306c8c38b3c91bb30649da8b3a91b3235c18e82b311b20b3411f8b570d4123661f688d907d2582446e8cc9196e3b9c66548dd968623749da8c1491bb161c09e8add19cd23666548c1303620f3a46bc31d11ae0b34120823f2141235e1f682b307d2289c8c389fc91a302b428b48cf88f24bcc2d648cd81724b1c02b83c8913b227439f874f077e26a245ec4e704fe56042f648ab998651ac67348a380363e7caaf8036913b20d4392921328b921e639487230bd21ac43af486b93fa09345224291803611fcab481c10521214e338872e86d70dac1ae8154908b1cfc41a4671803619c241ac01b1caa3b343af42d985660b62416c1f5043d1b6623185a687bf0f7c0e3454d8c464dda06ac30f0db1031e215845c816b13042d74073888e4b4a038c54d215101be6d681871c4d01b637d875e804f176c27740258e5a16b200dc02700e220b442288350d3a0aac488801b113a21aa00dc845105a01cc4558027106a0354063806f00da009400d821f10a602d41f381c3268e36a4acd4073804e20d445580d5018e01cc03680250036087c429887902ae11a426485650b9a233243cc06f00da48dc47481372b35211634f882d80e24edc1dd8879004e) (ReplayFast.packedGroup 6 0x482e2198efca40b47f42d485a708c6333a8fec59112b6333c23a85ae8c6718d4394863323b3333c2d44e1f8a26387c28b51aba9e216a28c3d1b1035545b626592089c4b14d47124e5d9cba0b9a8a8c11f039145360a58036a28b54142b0886aa13b16242fd92e8992f1d2414583b306ce405464b46f588c2333a1b3c3672a311bce37a86f301c1426e08e83a6a0eb05ac01b501584ce0eba7a4cb470e5d3c364ad86d882fb05f484d4401880241d2716c53f25a136a66d48cdd056e33f46108b8d177d385694f8cc29b530adc67e8c5f18422efc2008c5ba40e108a603c4ed0d6d2e862fd91b29727054491646ed8dd61bb40704b41854e068a58dcb0d17422c3470a8c06961b583c1f794cf1781137e26f91de95df4a141694aad841a4b9a269ce9100350ade269869b056d2a7e2c4930e942b06c42f142b7856e339c50a8b4307ce2b2456893dd177d28be2d4872513f90ade15b8a2e949743746104a2f98be33745269015144f2cb483748c387da1d8a15bc2b709a6230c4d090b9149a334450a8c2116860d2c0d8950518be236caaa8bbf0e8e0f348fb91b7071e0fb41598a530dce0a1c1934a15856e230c4d088db196527f6a829469071d26560b5909c92072a9c0ee48c3918605ecaf148c3949a339c461890307ce3c345a1813506e9240e4618a4d056e317c5a18c21040a04d44ca81d691870fa41f28ce7056e293461089951592134c4fe83390b1e17ac46186e3177e1d1c48149fd856e29346108995159205ec2698cd1142a33d4461929d177e32d43a3856b236e27f49774a159842317c26989eb0e8e55545df490392061d8a4fec7470ec62a8c2089144918755544618c5a93d71b743af4995835e06c478e8cd0876f1ba431896090e8a0eda4a4c7b705f5247eac9876089a7134c48f9037145e265459083bf076a260c9568ba089a7134c8ce891f932a339c48f8b4328820f9c786486ba94a0382269ca15206e134c4cf8a4b07762d0495683b51779134e50a891f206e2ab44358a27076a0f9c4f5895d09a625224f5c20510422a7a435cda913fa510443583e713d52ab6522899907760ed459d92ad176d2a7e54a92ad153d289e6d48a1599f2247c5268aad134126561f2891f923e46744ca491f923e301c50a8b212c0a414a50acda9132b317c48fcaef206e0efc5779037076a2c3448f8aef0e7e0adc3448a15132a163c916890b2352048408f8e912ad238b250aca271e922852586cda915dd247e5778da9056e42e481b891f076a265658d8b0d07de555421181b1040a2652586c95d25522c3258dcb1b1726580c955491fa06e289c1da891f12a22852892c95b0b512bbe15b9125184233e466e8a4d15de0cc456483e916860d2c1b98131245a23dc6685125856e42e45268c2111b633440d895551df22efa864c3ed1c3942e62c7922d277217aa85bc1b10b12406a850d5a123512ab61028aac9e933d241f7834b08460dcca4b81cd21c9405662f8cdd149a4054837507986760cfc0705069aaee184a81ac6132aee386a80acc2118be0fbc5df5001819640d232ec6650cba532a774c76503f23b8276fc0cd01ba087a71dce3b1dbe0b747744e758ce21afa739d0011cea13f427d8e729ceb3f5c2808e74a00339dc7f284ff1fb13e8e14293989f3f17cc3064f4996722c347a4894899ab1cfc66a89e29f3b0a149854f0d9e1a2d0a7acd5eb1c493c56394872d2a713c361268ac89df31d1c500ccd50ebd0ade15b869b1402330a766c0fd016d2806500869b056d006e00d93029ca3006c7284e6b80363e8a6e2c01b1f3d359e00d8f0c99ab006c76642f580360bd23f2c01b0fc9333e00d933c999b006c8004cc9803645b265dc01b2299294e00d8a52996f006c7354cb38036359a658c01b1e29325e00d8c96871f006c1c747eb80361faa656c01b217132ae00d924e9953006caae40bd803602f262ac01b29a1314600d920a983b006cab14c13803642da5d9c01b24092d5e00d94e09693006ca61455d803615725a3c01b297d156e00d855a966f006ca294b358036502a599c01b168d2b0600d92d6957f006c8924abb8036495a51fc01b23b11ede00d87b684bf006c12f40e1803603822b0c01b0ac100de00d803692b7006c80a48c585461c5215bc8c518a60adc661895b233a264a4adccc1147e081441083e7157923164628a01233a5242462ca01118a17248ce899e918b280415b88c512b60f9c8ce85c9129224c4126923b0d12266a462ca45118a2cec7ac92ab176e40642e48998918b0ef44cc8205104223121dec3bd206d107620e86bc955b2084521c3e71591280615b8ce707ca0f9c5268b43142e2b224adc3e5056d240e0fe81c30b2e41a244ec5eb291e17b215bc2b70d36240a422c6dd09ce256c99a82410e460c743f644dfa09219da19cc6dd0ebe21e487c87250e8e552c92185ea856f0ce46608cbb113a240c15b85db108a137c65f92dd2512012c3448cbd0d864b3493c870689bf139cb048cbd25a6111c2c08a010d8e471c26f4a0189ce501c2c049118d12338219cc8451402240c81b833912062444517939b07762c82488c84512062ab419c884505ae1714488939b14852ab655683ed20d61b0468685c515812ab69338ac10846083c1df8930908b240c42282b694830ad43554a3da38e17b244ec2b7113a33044848a018b8a))) (q (ReplayFast.packedGroup 6 0x59346cc4c279a9627742e98d8097fb2ff42f99358982b2a3c6268d8111ee35925f1cb071b42313460192bf1b492f166758cf326ca33da566cc27178a344c56692bf1a2d2bee5d88cc5197e4acc60a481d903a3bba578caf115f52bb65f18c391ad62bb49598d7095e32bc45f94c3d88aa115c67f4ac7958e33ca578cd971882363a3f0cd6d0fc230f45788f111af5348e691929914b5593e9498670ac9b2a146ad8c4321d22fd2334c66905615746ae88bfeac973bd47e783851f213ac63158ccc9c073ac470184a5095e3fd2758cfef1bfe12a47f64e9f9b6236ec2528e5b000e3ac40e78e9e9d671ecc8394eb19d62129475956498066120266fccdf1609591e1688242ac8b33e465a854b19b9590e0b28e269c0738042508e02abc7199415846bfa0921afaae8cda3151a312c8748d62a1c7438c585499d937617ec4f04931926226727add5d12bc533b66768f5aac83061c771499fac5244540728e7691ab267c4cd89a30d92235273ac3c916ae46424b8c57b0a6e32b40698e748d7f49d435f48d592e22574add89a29197003435c48c9863e0b3244ac6b90d76026c338486380ba1202423c8d5119222544318847113e232ab1fcf671cca0b747c14ef79fa23bdc1c28f92ac7b351c2298d1ca36700cc01181569ebf1d248934cdf95be4b7c57e4ba1974246cc2f98cde99db3d7c67649319262267ab1dc0ed043158e62e7893eac6f173c41b533b9ab617ec6cc4e3ba7f6278260fc9dd160e300c0b28e3a97132e2460f933b1bf157462e585cf138d4c867f48fe50d4e3e9a988d32126214ca611680092ba119d69948674ac6b49d44f1516b82ca2f4a4ccd16b0ec524c64cd893128c62662b19cc2d056a2b62b18c695056d58be4f08d85040e2a4a676cced19f558ae4e3816517d5589e15a8adeac232a146218bf5252a356ab07c5471a3d19d66c185fb0ce94ca62f98674983f4ca42508df2958f33ec5de8c1f257e2b1ab02ccf50b8e351a66cccf721de33624e1c99d0b96270a7adcf5b19ed41869ae92bb08e653cc9df80570036579405980cd01fe13dc830559b81121594acd56038d161fdaaf8d2f30e8e4f743af8a3d0a7613c444e95338066070a435d2f31c5654cc2ae886aabdf273c2a689caabd7492c6588c54973b512c5ce9052abd3439c05995cf8ada185aad5c3230ec156a61c0814d26de4bec95b559b89921a2cae75593a5764d7490b8149029e3142917c269245e4882136c26d2a754f1695d81512789113e237953a80e3113c0385583a6ba11ccaf2826d84da006aac0c08300c155be55190e72a7d48861dc9220aad70d841af864d08ca11dc01b5563a4861d92aaeca530e2947f695d95e523fa5692aabd2bb08e65694a0891fcaa8f16a40d681a90b26086c0bc542588e648a29e2c47314f2516ca1285ac84bf4aec32895a508e6097c2d74a37840a28da9a3c4671691196e246865aa687363c6c393451b252226444923a9a0734f46819259197d4c0e981815698132ad46388c6d1b4e3022662c2b719894c2698483e294bb15943074a0594ba281253cd21725764d1c9ae4a37946e083c53c4bf197e62fbc2a68bf094e729cc9e293431905550e24c843d0b4d3b5607b8ed4842f03d410b540f8e4e503a37acf090de90f7e0fe83deaa7f15ac28d5431862e40ca674c2b719d139360478e4ca31f0f6c8c74397872e50c2a2dc59128b5046608c956a802301a400850f580d243d26eac06b1ba904b6182812c8917010c245533781e65842007c1e7001d085e0f382168ee3024c3b8454d8e721532539ca33124a083c5394a05a66e2812a9cc5492025548e3928f14aa33008c058805d277d543e1428242aa13482427880dd29eb057c78e540f8e5a503c2f554f180ba120a954c0dd25514a163a292849667169459954e18e5e44442d2952ca9a31cb42c98591166e0e02a47d48f0b4d309622b8455184937be0468deea99f2bc46bd8be91b064afc61e528599624a1287bc0d121ed52fe396945b297d530e2c785eb29b61d8aa5fc35f229a1f6c5a454a98c2e19caa4bc613292357a43b14f4b806e038410d8f4aa91f11c4230914d224951ae3628fbea43b0ee490e4c319a9230c463a934f15c1097e0a5859104bd51a60779114a8cb05d48a385930b51517648592350b1e4f0c904846109e13f3601984f09b1b1b146c64f4b835a04740d54f2193a6258c1fd89889e0f3bbc0c38df09d3311a428d4b818b522e046674e418e521cac391812f03fe1d8a4f3cf211f9a37c47e88f4b1d7617744f34ba9805217b24c8c9911751377e74c8e411bbe3c1aa29cc2d179634d456c934f18d550ce02d8036a817028ca0554258b26097a976c35125d9503e3cf8762a81704dc0034c41a57e31021c7d3b70e8e4bcc1c75407ac4e1d7a9efc41129514f26aa791910dde13ba9dcc747123d4ede20786e70f154ec62c99362a753051c6285377863e49ca9bacdc50bd14d8e135825b006d47664ad91d8a68f18b4317914ca67b3b7c3094a358436068a4e0ca35040a08344e0455f8ade157c070530f819a03741125303a0ce0482979c74708221d8a37ad22d0dea242a96bc03509dd4ab612086baa55348a4a878f1ca50b256c39752798b1e1cba935c1b12035496e02785aca4af256c62a50a3863a428a2cac5950b2e13c48e585eca49f16a48a6c1532299) (q (ReplayFast.packedGroup 6 0x3cfc46a8c631fea053405c874f0e4a4b5c7b7c2ad1edd4b5e31c80352cfe41cc27792a903564004819967d11954aa68eb85ea9feb0fa4b468695114609043448f3f07ca0e6420a8c63029a02e435992a129d63dba631c223228e055c0278c6291475a3434a824108f60f941f48689073215dc20a88d5114600d424c8d239a463eb67f784a71fd9348e25184ad1fe923560a389a891475a3434a824107ca0fa434483990aee10544d4814d0d66377495080db2002057c4518f550b8e348a120c37b07ca0fa4b4686950d120e6420a815102a6088c8a380b904823cfc46a8ea50116040c7b7424182a605442bb8fad006a18e48bb84991c060a7c0458243019603240668d6b0482057c78e84ee9f5b052c0a981510d66377435f92a1229a032c06f965101163acc70146b38ce21acc04c889487330e6458d8991091a3eb41c0872b06be0d8435f92a10196036c80080b7038636c27d6cb1b132212345cd861b0e7215dca29815102a6052c32b92d30d82111c44a80990ce21adc8248b890116032c06480cd2542057c78e92d693ef27dc954915497c73eb45f1568dad060e0439685a928295a2e0bc81a2ad1319fc1e494711d864a840299687a9d60ac2b42d4711d86020c1585683a82a5a060a88f5aacff037c06688cb068a59f611d82b09ffb3ff4614504b887e412ca1b567ba50e3f22accd59912d627841fd898e9137105444d56799f563de416e8e7aac8753a415856279ad64ef2a5acbaf131e590c55c53bd99ca572c19182b0a47f54bc30b46fd8dfa48fa4b8c97117114afe06f93bca47f026420a890f10da229448c89131d1e48fa7fecc67178e2b4c9a78d1c9b37311c5818d9b1b3e4afc5fd4d4588ae30b269fd4b5189d12a67fc8ffd0952381a69ad2d319834b746cd4c2d9a8e589c6174ad9985a34ec69a923f15b130c657d8c30957b2af46604cbd9fa62bee65e8d3f1a892af657d8abcace3115c6a35645848a190aa53c269079130c661894a70eb525b631b84e592da13929bcd07301be4a826b5c0cb019a1bfa359c6f70ce21acc0688d6a9a9b191c6814d498c6e399a672c319068930c66188bd4998b3634a628da8997b35349bc8d48976332bc56282e5148d1e765d8879d18a733846728ce9176e4d1462b479d8c8e48ec22c879c976332f46608cc518a64d145d854cf9a62352c2a58d04a93f06c48f64d239a4630aaa29cd730b8e2c6a9d5cd4b0d8a353a129cc47193640445fd403d807a01f43bd877304a648341178f99201e3eba943d6452ce234e269ece8f250d338ea2985c719c2338c60c8ac31b4e33925e2d2890c8e190c5e284570c3634f2681cc431b2a32546cc94951b15323e9448647191e340a6b9d3ab1a33527c1fa83fb1729342e68592891789342e321923b0c3a35cc2e88d02987b533c61e8d0b1cf64b4c7f792dd09fa34625e1cbc3163534463918e669a17344461e92d31a1559de6c285c51a9d4a1e6218bf51b220d449435675ac8a58f691d92691b3558ce1538e029f5b11ec2bb90051fde3eb4b1e96452ce258cab39c6bd11921adab38c45308ae3452b22c45508ae3412943cc43250e2bf2739ce7315bd3c9e80296449d870f245ab91a09cff2ff47938ec31cfe074454993c114dd5996a2d955f0bd213a48aa4eaf9b823aba959d2b316153bbe00b897f13ba24fc4b5898f12523bbc41b835106623714b3290b52426269aaccc9dd2b32275a44cc6f7113159be4ed897f13ba24fc91f89e09eaf27d481982b10d160a32103c207040a322a052ccf3014a4d946134efb81b60324ae54e0592b6523a495c7291bba256a1e9cf271eae381477d8e7f07a624aab36c9c7041a263ab35cddd0fd62252b15cf5517fa58ac77d482f882a3c2441753599b3e17dc6bb531799da3f4a0b2c165180539ce6a39287185d318e20a935897872e6c4c8861b0c82496422b8c2517860fbc63148a98dee226e7478899a18a3f4a443ce7310733fdc52b48339b52173cb2a482fa51a088c4178ea5262e221c44d8899115120be4148833107220ac200882eacd34a3404a80971ec2005c74e8822accf3c7c9045665802e24fc4bf928713b5598e3238b9a9fef30a46848f4718cd3fc6a518e051fe212947fb5661973648ec4c8565f81960a329accb1b1d4a23521aec35d169225b49ac54c5854e2e2a956c49721a222e406f92ac9ccf531435b439396ae53141c949618b9625821e9c039039e0f4c733565d81b603241a2565b882a3a7c1cc8e02a3ab036c06482cd1e161ae414691d50561572e1a295ca8537036c06e82cd068a1ae414d82b0acb31ae4a6fd01d05613bde33a8ef717d240345ee43d387a6248a35fc49b29be1afab2bd2892476366ab2ac9db137625fc4e889a7253a24fa8b5ca63185e2b7c6828d2722d638c605181b11c61594e3778764aca313b4904564d893a132294acb07252a27729acc72b09ca2d22959cd2105ca2a4a47dc8eb0b8a23ea950c2cd11954a6669392a11a0943865828a8d1a8e438468e52959a3e352c8708a8ea077300c5478d65252a3132788cd211a9e43845494eef925226ec4b5929512fd38ee84a903b0d51363615384c89ad718dc44a904b0dfd139627286bc9a2f0a541d04d138d86363267fd23b13a133ae6758b0a99ef38ec4ee4cf393ae35042e98d7699d72a4cb1792e71a4132fe22c8d4a9883) (ReplayFast.packedGroup 6 0xfa420a813102a605448a3920907a614fc254cf0703550f4e28980b9110e59521aec68907ca02b474783e9082a026c8248cb306ba0f4c245d4d10b590f4e64687771d1e10540a98f6f2a5e022ca9390630206552460f435d9c0614fc29981ab1e0e538c0ba8129006644fa0d5ccf713b502b634483e507d218c433f81ab015a0dfc13386eb03c21394240835d07ca1a24747848a85130a2414980e102d305a451a435d815a0a9c1f284150d1219fc6d480ad07d21bac8248e8f053712c42518e0083c336a47479049082a11ecb1985330af6441408281ad290d02b633f81ab07ca02043448da90c62467c20a83e903c20e04396872706be468414d835d09c2139ca4380831d1e02b481286130436087437680e107a61eb2245c4151f910a6e1f283e90c6207841c0872706be19fc0d586890d46193c20a847b1d1e122c2548f970536232426f44a987ca28ea245c631203a199435c429b9ef23eac40b929b1d9a3ef20f0c67f03560f943448da90c62467c20a83e91d1e29fc27c84e510c60a6c0a3814d006e4c9c14287e105621ddc795905125aa14648a881e120923f2c2518f791cf63e5c2458fbc853718c47b784a9051240743f0829a89533dbcb4384a894ff0f94344867f03563a3c20a847b14fe3f22543c0a315f9205eb3c88171f5529fe1f286890cfe28ee9438da88dd718c451d92730d7906ae0d5919f080353442d441ab87d202041bd837f07ca467c659815303564c9c1428a87082a10043758a7e950f467c65984a90b4a19848ef8a838a16183a53fd1771f911bae1f286891d1d1006040919f19660dfc0a983e507d20dec0d58285264e111c2548447080112a63f08f6f0561100631885a70e4a137c37590da835718c48cf895b0cc21ae480e82cd29d2032ca3b408187ca0fa4040824506fe0964134826703564a4c20084a90d1244945668bc5082a1bdc5788c531fa6344c5f89343192128ce37b931689530fa4040826908020f941228da9095234f432392892ce112a6040825903564a4c13384a8943b310c15a8afc908f49a469e4401835602041bc826704d209641bf83e907ca211c5638401232a2356240872309c9100612288d518a6100496a81710b01100691d8c1b1772332c678840119ad23561228acd0d7e1054b1986c702e2235496a80cb021204140e392a11d3e18643218a7f150e2874519934515052b3658d8b9b1ae6115cb314ac781020964133837f132f24ac2d448478d125054949826704b212a61bf912483570204133826904b20dfc12283e5082a0fa42bb8a5903560b4c25486f72cc2211c23d8d0b15e2314c5768ad90aa22b342298fee908f0f941f4808104d206ac1bf825904ce296425488472b1a4492423ca590aee16b4914801b0b22164c0e480d31b82211c24e82a72cb512a61f483e505a610543448da91d1e2f8c757895b003627dc23f8e911c52599473f41ab87d20204134857704ce09641bf824507ca10540d5824109522f0c35f96330f391afe95686370d7d12a649585ac848311fc7488b570c6e4de20d5c26904ce09641bf83e50d12467c318941500363a445ab86bd1476416a040c241252606ac1c0872b2ad602040d58381068e090494994bf09521c9c3a786a089530f941f486890cfe36a469e8e8f1ce64b7c9a5408183560e041af872b04824a4c1f483e506ba02042548931ac4e4a8435c94eb29bd12a6120929303560e04a5f8689282902063bb80530102235214dd5e30d7102b627384e100c202b4aa8829b1c0603841e9d4eb0cd106ae1e98931158e12a41f283d3026209041f494530356111c431933910f630c20d5c99704820fa40d58777010a146c9e5851883570f9456383d309520fa4a298241082a06ac2898c63099633b466c909518a506ae1f48997029a051c12086c702f205c428c8533272206aa4e1c5c71ae5265e1e989a889530f4c120929307ca0fa44d48147029a19c42548777010a2354272886312631a54a0a44a984822b1c1f483d3135205340a38c3d252619c4158965d29d605e481981aa87a72b1c12083e5082a0fa40a88a7902a6052c11191472d02265c37b92d71dee3a944988ff128ea1d3c39883d324124dcc25489c30b9635d21e9c2231d4a454498894a324ba0f4a7f8c223228e10547528c630d8e56440af8f1d1fe14b5e3bb952f01163dbc28b80c9019a118c2d2815f227d3bde00b914704460e324cbd14704464a4c20a8671187a4b5c4cb87772a5e022c15685171ad6132c27395491ded265e11182b1071a4b2ca7583450fc2042c8c28f552622265a96bd1471736264400b838d00e63dba7fad4eb0fc13dbe3bb952f0a353d0e3bb8f6e987b403cb2788950646232a563c6892d052356ab0851a8fc34b2c1a2810b0a350906b4683992d1a1a2412083e90d2a0f9446a94530fc22b1c66c8f3f18a633b4a2647e187ca5a34344869511aa514c23d82410dee0fa42bb84151352053405c8c6320a2348c24d849901be3d5401a82d50fc230f45764c639c06126c24c80df019a00d4ae548d5ad1a1a2412086f707ca105446a931711aa0fa40a882232d1a1a2412086f70d2a15dc1f284151e86169c7aa94750fc24c44156954891ab0f94b4686950d122e6c4c892d3088e228e7a185a684835a34120839987021c9c3a7424187ca0fa4b4686950d120e6420a82411146)))) (q (q (ReplayFast.packedGroup 6 0x5341e5802d0c7259fc8399437050a132435c9505058e1582423ce231df6561240ec37b03560fa41f281530296169c48583cb0e521644b3f9073050a114c27746fd882a207437e94e302ee07dc4f34833a90a522c75d8fc91f6a16841988d4a8dfb3a3c37e881d848a105440e8eee8dfb538c0ba8177006604a42f580dd03ee4adc277457b87ca10540d5857b115107867478d9b210a07822bdc0810af61bac37e81ab0af61bac040866906f21d2c339921d035237049879001226e50dc0848d8c8f3b4a8439780db25e919a61f483e50cd11bae01285ad04b2099c495457b810215ec37586fd811219ca375c1ab0e9615ec1bf837b01020fa41f28673028e05341e580350c7259fc397849d20e6410c2648285266a4a04b2c457b86fe06ac04083e5082a0fa40a981510b4e242c11191470e521644495857b1d1e088c263962a8af710541c6967f002e528c24e81a487971acc498435d8e961cbc140c6390d6507865858da3189e32949a78c0483571a2c0404169a9d60d12056c153183902061f28415010202b40b48b1b050206ac519869507d20f940f0874f0e4a1c9c2d4838104ce0e620f0c37f03c106ae14083e502d202b41f48da904d206ac67a8ced19de2b24610862314810a061f28169163602b420a83e906ba1a54140824506fe096413385af0e9e1c8c39883cb0dee53946768abd1fe6168476243cb8b5e2c6c95080cb016615ec36086b905662c6c62986430e3a186c1e58c1a8af715ec29f87070eae33ea2bdc51b0f390a060b483e5163602b420a8a3302d20fa41ae83e5163602b404084150e9e1c9c1c08f3f1e861d3c3918727126259fc83982850d7215ec80e82808d7f40cc158466987021cac1af893086bb0f940b480ad07d236a413483c919da317c5648d0d19f105a605683e507d205a4122826906ba19a44e18bc519c51ac6ae0849a8cd30d740b4837904ce09a412c80ad07ca10541f486bf0732270c153829a8733465446a847a86bb05a4134837f015a1a8495c85a882d305a41cc808102d202b41ae869507ca10540f086f70cd2270c2e38cbc8cd30f94223841502a21bb4a3286691e0e1ac4af789cc8d634b7496989d483c31a541f483e50d62078423d46b187d20f940a886ed0e9e1c8c30889f5119640cca6f46698b9e005a1aec169073202041ae83e507d202b40b488a313861054631959105370a6c375466192420ac22bdc6b908a640742bd810b0561114e35c901d1fea0ac2142c6b1001a589a0b4c0ad07ca10540b481ab115108ee23c934683570fa41f282850c5606ac1c0872d0e4e0d7c1b0968883570a1431580ad01020fa41f281ab242a46448398d6b19ca407429b83d3056106ae02e837b050a06ac056808107d20f9421a847d0a160f4c3158453001a1ae411d8281858e0ac48198612801b49f400682810485114e31594712d0e4a82142c0ad0d4107864b68862835702b41ca86a11bba11e42338b4907021694a504169815a0f9420a83e9035605a437b90c51d1e3fcc350864d282218b41698faf185a531c22984a31ff2547468d8c671a3e4d145e341ab815a0f941f4802502a6052c0b482850d4231443264169815a529c35040ad87ca1a24056867f1b5102b6056868907d20f940d5824504d2099c37e81e102d2111c2409339108e57420b4c3e507d21a2405681ab048a09a437e81e104ce05a4144c19b0a25078694386471a7905a60d582a7035609641f283e901021a24056828504ce091413486fd099619a46e284151d1e20cc29994e506f20dfc44381e1267215b459b82890546198419381690ab919a6ae88c410cd235148f548878d121bf4a434833a09258ca37ec3e50d1202b41f4828503560dfc20046699d1e191c6c88d9527aa3662254c43526e64cf427b428581a2034c37e41ab81021a241f280ad0cfe06ac1428447095220cc1c0872d0bd219a2419c47b088e0f9443193390cd3574496e8c4089534dcc21a88630902007c02994870c26086c0bc81a8850b19fc34481ab07ca02b474783e9050a19a41c0872d068e17a42544669850a020434481ab07ca02b4747841506ba0dec33f868907d20f943348833029a05c428c967a906719fc71182d3110e015428c92871065221e71182d302ae04740918f070cc259ba334c67f0a26380c9438669259653b4419d67919bd0a1633f868903560f940568e8f07d2026c142877710660e041a388c90a6604142bd8a3b0106221c5a44a3b8d1206aca4348c99d1e105428d928727ae3eb2419c28501020d768288610850b026c33f868903560f940568e8f07d210541428381068e0d74ae98061169210ec419888789c612a6ae88c4125be39ca1aed0491c050a1604d84cb035619fc34483e5015a3a3c20a83e902620dec1ae84a9028e053465890491066221c99c8037050a090ca7682b0910f574462091eb185a161454d48339d1e105494386eb9fda12ac6ff44a98a7e3a3c20a914709510d7670193d70cd24b2c28d41ab8cfe02b4040868906ba1bac0d586ed102f47741c046ed82a219920d5c3e51d1e10541f481ab0702551c39683610bd205d440e9655106e52fa0d5c3e51d1e0fa420a815302a2451c90488332bd23c1c28b853f03551bae9b9860e87a7414430b435d8cfe02b4040868906ba00940a883d30ccb414491f4025804a0e021e9c3e51d1e) (q (ReplayFast.packedGroup 6 0x21e490988bd143d1eb6aef87ac850b0a143488888841f083c1028a7a911322241f2800d07763a3a444c3e911122b6400683bb15da1f4c5104aed91122b6400683e5077641b43e98a2a911300341dc83bb07ca2b64142897f12d6274449f86851112275a56cc00d077628e464a83e5182232945d782850d0a326c8748c8106a21cdc91e858325d52b365588951127d2b1e4e88bf512a2310a55ec2b3035e3b4a103c2071466083c53d4a9b9b2234546c58d9929ee356a53fd4c11459290667a86d119dd28ee33892789467263c1038a3893ef33d465a84d119a10a1600683bb07720f9414289e793ba328c6d28c4d29aa081454749c38c56090c73a428587ca00341dd8e8f050a329493383e916150a1600683bb07ca0a1433f83b913ce3a3c1f492671606270c4fc49e79d1e4d9464d49c3a68a25ac55482051041221e650946315710a16142800d07760f941f489c3110e36924e1ce8f110e228c58548879d1e221c4e19365160e328c60188891899270e64d8d9d17f651b4581496d80ba01549b742858d160a12498c9e10b92353a490c9d10b9234e246acd4715be30bc5e9934f18e5234e10289f89193028c17148b9945625fc3e98c10915332949e08c809147499c652446188c2453244dc9e115262c2c65282051e21226686f8d1c910f2bf44438c9517ea0fec6cc48879b2a499c64a482f89521f5c28b80fb0c25137e31884de82cb05944ee4285801a0eec1dc882f07ca36a4a43922d07ca173c9fa8284905f0df4006428593c225fc4c7899d297106ae4ed89dd0d8a2782052d66d125102064fb85e8801b003434e800d0d220034052882f03560fa404087770106021414287738ad6146caf987d6850b0f9400681ab0d363a3c6d4841508f659ea040c00d105e4e9c04083e507d2003405281ab0d363a3c6d4817b082a0dbc23d8285110e4a1c69e8e7b1bfe46943bd87870ee622647de8cc1191e496492a489985460a64a768f791f2e59e4906488787ca10541f4800d03561a6c7478da9010211ec330829a9067171c531482f801a1a6c0d59414903b0e0439687270e560d7c1b084e51bba468401b84e10106475452982b1201e53e4146466191724ab401a8d488357029400681ab0d361984334cea9196519860d580a502a20f943308669054e0e02334c415297e3a3c7574661814a054420081a3a51a37040d143cbaa42122a0d5c00d014a054434881ab2b1a10020d5c1510b5d0296006869d001a1a6ca43800d014a0f2c0d58ea9080106ae0d580a5079611d4a2d86611cfa0a9c0628b49070119861f280a50cc10f2e006869d079519864178400879706ac052800d0d225634200847a83c332ac1c041ab801a1a7400686910d360784040800d07ca10546d4941903560f2c2b5959f1172348a1e5cda903561054b3d42859d9a3dec05c87151c06008c86841e18b5e0296006869d001a1a6c052800d0d2204a47ad86ed001a020405286911eb60dec1f483e51b5201740f0803522ee15acaf491b9262107860a5805d0e96444423f8ea9006d04a68d98862814b003434e800d0d3604a433283e5001a1a446d480a52366020420a81ab09320a6a0d5c9911ae6234c5cd4129814a003434e869b283102960a580a502ea020445183e5001a1a743488153082a0fa40d58e8f025255bc4858f072ca906ae052800d0d3a199404088a307ca003434e86911b5210541f48e8f0b4e0a6c2c892ac825354bc156950101150296006869d0d363d6a040c685001900f6029808a801b0f9420a83e906de020424f8285014a05ec04481ab0d3e00340d681a923ae00f437b90c51d1e381c7628f290076044c03e877b213205040e891211d0100f61f28081014a04a4044800d108e06ac34b828507d220cc334400d8102029409485730d3e02240d5817b050a127c1f2841507d20dbc1bd837f00ba051c059800d0dee43147478e071efa3a0401e82dd05be3ebca768fc0801b0f2c140967f20e605a4006866082530204052808903561a5c142844707ca0fa434f81e1110e09141bf825904ce3a3c40e81a923ae04a42f586472c21221e1f283e90356020405280890d3e0784142866906f601740a38e8f082a0f2c140967f20e6130400686b9203a0b1c15890331eaa2fac6458d771b024d146c2484782a206b40d4879d83ee4602052c08107ca105434f81ab014a22a21aec57b1eae5622052c35d0356020414280a507d20f9434b879d10670964133881d14ba44f240ecca905024de23cec0810d2e0d740d58285014a15ec1f4866900ba46cc71184831eae4ada1aec1ab01021a7c1f2841511520a14040847106ba0dfc12c899686bb0a14040847103561a7c1ae86688af7409c30740a581021a7c05241e1a18a0782052c57b03560f9474780a52b3119a61428081098a19a22bdc1ab07ca1054747889907ca0a140408223082a15ec262966908011bf694684008af70a140d5808108e20d761bd814b0b4a0d72142c0810d3e06ac14286f707ca226a142c08107ca10541f4828506fe1bac747857b01120a84419457b87ca0fa4040869703560a14122837f06f209642bd81a90e961e7430c86431a0515ee1f283e901020a141bf8e8f04ce096437e857a850b06ac2bd8081050a207433442858af60204142881d898e183a142c37b035615ec04083e907ca1d2c40e8847028e) (ReplayFast.packedGroup 6 0x5961be8165245a0eb41dc83e5077638c65e2867282cb060c1d6828502ca1d7a713c6b90d7618dc2774165875a0a140c183b902ca377e86387629ba70d4491e4165875a0a1437786f107ca060c6df80b906fa0ddc157829d05560a941dc83bb02ca234c2098dd30e5e110435e4dd39c8219c2469d4b511a6374a0b2c3e5272e05926dfc1c703fa1d8a0b2c3ad050a1bbc1bb94370de21b041dd83e506fa0abc14e82ab054a0ee41668031039239346df86a1093e391c1f6841303f2077c0b28ab90fa724fc3e989f882cb377c6868a8f1a3e05944ee80a3040a38ca6efca39192a263c64d8ddf1b7638fc6d8824f02fe124418094689b7f0f941d682850de20b3401881c90d820df414e83b907761a5c6df841303f240d47ad4dbf9ba608047188dbf2c722b220c1c0b906fa0f94157829d05560a941d6828507720eec39287231c4e1a740c18dad0d723a86ab185ea9b5b1c942f585e9035e49146d641838e46060c74ec6b90d6e1d763b29065063a104c01a8ea083071c8c377875d1d3a1af4277803302ea07246d694b51ba6060c55889f903622baa713c72506fa0eec2d490629b5b1fcca5a8eab11a7234c0c1cdad1c4e05940c192671da325fc1f7896a9d573aac558955515513aae713882102c93a7636086f10eba0b3401881750392391e6e982011c6236fc55c88d391a624fa6dfcd0d1b7d38c65478f251d3936fe6df8c669ba7374c55c8ab1155227e4b098aea9ba7374c68f882118cd374e6df8821151e35940b28e31189936fe51c8baf182232040518e4682ff36fc7558dd302fe3b42759d3bf00aa05c40598513019a4e8273ac269075a4864a53805d0d2e0f947598151028e506c6488e749d670d6c13483ad2432529c34b862b29c21d1c02e86912bce54d478a8467229a3acc066808b2cfd391e0d88e46a0c70ee4a434dc9a222372282dc72d0e4e468421a940f09de037470d501da1b60374ac24ff9aca613ba7facb57059a1bc490a4ff3806e2cdc1418fee9fe33aa46598ff08d5f1abcb234f0d82a63c348a64ff186b61d1c7d7828308c60a5490c446382a6052c2314b4182a2486412c945b202a0d6c4ad8b3702d644cc7f8856f16813fc646294c116834b3c5a04fef8e260ac253fc34314fd3ef605980fd14fd3ed67da87250bd13ed61ad83a321ee4dd27d7c7472162419ca654fada1ee371475d4fab8c764dfa7cbce031ddd3de664f812f22c60e827abc5671dde05ac1b3951307421c8c8e881fd24821fac35c4d4988fe3a445ab8d489e87099c12c8bf11b8a3aeca598ce2984b44f42418ca91a912ec632186470e3a186ca558c2517613cfe15887770a2d3ca635d8e132235348e1ad83a7220e348a78ad2190296054c338835b07ca163caaf914d0506090c1638ebb0742475c78e4f118e523aec954950c9def452415887230e221ae21ccc399272e4dc428943998e2a4b2c34e83990a35159e017809b018a54843eb856709013bbe33884e5006d324680e906529d232441d04ec597e219c466c87250bd213b427580370506090c1638ebb07423cac0b68a5305613aee9d985ea97e32fc46ee4eaf806e13b465b4c07912a02643388c07006d3a9690c87470fda4a5c36e83e506b640540a88147112a323cabe803506721662703c69d290d0cf680e86dd0d3a3a7c19e94e9006a381a74fc7152a5e0ac2688c6dd1a2227ac38a872329d2552a73fc2851cf70964739c6dd1ce6552c391875e9ce7419487c4d1193d6384c6884e0789de1d9406e8ee09c07033c87b8ddd02e654326e6c28302c6452435082b10e4a131626285a69b37163c48585e9086a2bc4a84446188c20a0ca6582430e4a169c75980dd241e504a230c15302960a046ee80ad08c209026c6c14b02a600dc88880ac9aeb0a548a44d4586b630f44ad814b0b5134f6784922d2ca24532691c35b074648641f290fd19790516141814502c75974a7690fd02c6090a685c5611b190a4e1ad814705260e0267bc747081e0a1c1d14ce5850e53ac0a2c1450561338e12c8dc52abe2cda66fc0890ae651f266cce6b050652dc1214cd78e8e20d4339429382d60d9c14981a8998319c4647872f006a410a65ec3a719233cac1584c8f8ce200dc57b86b70d7a1bc4166446388c618ec01b872f0b4a5482646d21902a20d6c272914d0506532c350872520f90786a68801b0e5e419c0f04c6f9e1249e491490671955318e90c81510296054c3a3835b08c6453414190b088c7118c57b828898a7163c9094c418e8e256c00d8cab02d644cc1d28411038d30f63a386710e5e532c141895a94773c2451d4c3186b6427c273838104b259cc616c7292425307e30d8658983b1b24686487990f23072604c68b1e292b6e6048c6e955f2bec6868aaf15b652545704c1da7b64bcc8e1840f23d228f25f8c7292a3d2f8e12c90151793371490948798e8e0d6c97991c31caa21e451e8e6b0fe60964a854bc5850a222430888351e1e2ee44fa8edf0e4a39442f54bc39966054404c809b254a16a25dcc285106a2424a8287250bd649140af92c8972b503c30888350702286639291cd0bd528565e48b95142a286255ed555157a40425cdc151246e1a82423c089108d2bc623486a095db163caaf8f09050a1d14318927906be493a56cc37d2459287e70286a08f5b1d1437487ad23bd22f62b58dcc9113))) (q (ReplayFast.packedGroup 6 0x3a440ba843880df0fa40978a3b016e40dc0b2813102a60dfc1bd8a3300de3ebc1418a1e80df40dc09895a72caa451c1ca806f0f2e183a037c38d13ea40cc0374165947604bc05b86fd06b648643a392f304b2099ca7281e10136059237eca3b025e595405b85af0dfa15ec21c435d870200941af835d0d412ab634a948694771a4451d4165818a087c0b24a3b8d2e40724b8c269030702dc40b412f825e0dec097940f0305208e81b8672867b529c9e484352321060e09780b707d20cf41ad8823025e0d7c1ad8727016e0fa43b39403067a0d840ba872b20b61ae41e48183017240dc4908e5b218e45ac7fb9106867b04bc1af8d3d067920a60648e1a867b04bc1bd812f06be1cac393872d016e0fa43b3837923421ae401286ef0f6504be05b9037025e0cf441491d50ce520a619e812f19ae0cf4718812e8907099c89e8483005e338a19ec12f016e0fa4784833d0262052c0a98a3b187a1cfc85c852b159a2ab48838e3323a10cf6097858f2abe02dc1c091cf245104be05b812f02620cf441490370e8e28cc7554829825e0cf48d99035016e0fa48a895a70262451c81b8921218e45ac56a8838867b04bc09880b70296054c67f833d0e8e33dc61e90b113d600b404c80c5019e412c519869f053e0adcac68970867b02dc81b812f06fe04bc0a58153026228cc33880b707d220a436e954b067a1ada414c12f026228cc1f4839519fe20a46a28a008ac3158404384c89a8b1c9435084c10b4d33fe09783e902621a5434b86911cea0e5480e88298a5647a4556412f816e0e041228269025e20a41d88ad9924248ecacb488fa2c62772414c0b7025e0e041338259052a42c40158d44825f02dc1f48381025e208e81b8a5904d209147038e5b291a33fc883820515b104be05b8381052a0a9c1348245227e088c927873f229636fc7b0812f2bda20a4411888f105504be1c0826704b20fa4a68812f191d493e05b848b82fe493c32184470c362434245513fa27e419c4f590370d4144fe2d784c18982183a863c9a713ae3b9c4d74f25a18e2742753c42315b23c9267fccff13ad396e89f898e911b4a344464165818a03441a28164911b57b442b88a5111e2232003ce5b1d4e001a94acb9f17ea2aa45ef929d17fd4a065e98d4715be4d3c617527d8b9231ca927c64702fd49064d389bb138e2b3c4ed4f9b851a3e6cad5523f8b9a29ea906caad131d2b365668aa8a3d320e48838e33841e4b9a6d5c455030e4b745464187840a028c71981871b55134e4ad948f09a5475619c85958c223b7c2ca889d0bd23f367e691caa1c344fc1028ff721c2349c68290b7185d3fde09b8007072a028c7fb51d1985225445e351cd9472319c6088c81216e32828dcc205220d46964fc8a8d1516518c5425163951e081494a515587de2ac289fcab91472319ca058c72955b24fc4d38929155a271a7a3ca85192a356c7a38c42a20f28844a88a2aa1d3368468f8a8f1aca42dc62650d1806e57b448f40b786fa02da863cd390ba635ba168cca118ce322c5678c8080df27d4168806e910f328c64a8887193541b66d092dd1b2941a658292dd15f902de05b869d07720eeca4380b70d3a0ee41dd8f5b07ca02dc1d6828520ce52449e68612a03f407c8488760a0cf1c942d450659ab62a14621961317e902de1f480b6982b271c4948ed120dd2b1e0fc876282ef25fc49f896b131e4d3c4ed416581a2034c42b8837118221b448789130df609ea05bc3e5016e0eb414283b907760ddc0bb816511a748b433948b98d2e521a0b2c165182905fe5638c9482ef0abc14e82ab054a05dc15782ab054a5234a438697117200c400f82d30172562c0bf94b482ef05dca61945d245240b4904846722aa4f8499e417782ee1a842d485af0e5216442c9847111a505de34b953b0c9253cc23c88d320ca05dc2c9812e82ef05dc0fb9068a0cb071c0fa906891a74b1c0ba81c920ca090c01b95ed11a5419680f90910ec902de1f480b6a0c7181c645452b8a562ae26d6cdad0fa540ee5698adf1dce2bf23e9d2670fa540d6a5386972a5905960b28ea1931e3a762e68c8a82cb0594723c93f0b9a2bca0b2c165202538fe3838d0d0f01377e62689dd194625446014767859a419437887669b5b2b641078ed0917305d4a468d1102ff2b6445c8201083e05fa45cd267117224fc4a88aa882ff05fc7684d119c8e325256cc42310422ac41f78aa89467215c41b88a511823d1c478452b9472319c51992e6872b2ae4558893f13f23d1c5754165abb6083c41040b7853a0ee41dd83ad07ca0df405b80c5019e4a34af68857114a223410f888e816f0df41f282af053a0aac15283ad050a0ee41dd8165072a2b6468883ad050a1d7c6888165075a0ee41f2828507760a94155829d055e0df41ca802106ee1bc41668dad0e52163c35e8e1b019202dc030852b292e19ca6d6d2f10e5d34460b282a506fa0abc1f28723075a0eec1dc828505560a7400f83951a221ae43928ea09a231c9436e8dad0bd602dc06481c2872b008c0108d111c7e1d7c71f86f103061ca41ca8ddf00420b3400f81c91d3a104c06480b700c211c4755ca010ce53a7646992c71ef638842d694a89c9b3c9481d4e479936319c7738c729c7f1c8c74e81838046008437886ef059a13bc35e4165875a0a140c189eb02c92b6634e8ad9290d) (q (ReplayFast.packedGroup 6 0x208c71f86c314c2351a11dd5030c9a025c62841a38e4a1c8c32685e928362d5a0b4c13702d21d1caf88183140105a609b8025025e05440b48697177219920b4c137004a04bc0a8890921d24734149960506f61b0c6238a8b1abe42dc68d413787d204dc012812f029a08ec0d1823b067208ec012812f02a20ef434b8bb90f2e208c91d8245028e05340a88697177205943388089016e1d7431b8a131c7e1b0444a86b7201e05a43fb82b102161322411cd410b8a35da3cbd3d91a711d76a7884372abd0ef611d8025025e05444849414847700940978151028e053411d83bd06b61d1c0b28cc0877b1d7434e8823004a1d74044812f02a205340a3823b016e18dc3cb8a1310be48ec71f86c1077a091444a900f2c850ef60a3814d0c720ef242fcc471516357cb098bfa90471d74012812f02a205340a3823b026202dc3cb8823048a20a62ca8828908732fc68f48399aca2a3c68f8b07189a028c0d88e489053191438d861b0b463502411c69d028e0534044857302d2225437886ef277a00b48a241698132403c33881688f2f419464a475d804a04bc0a68151028e08ec35089eb0dba1c8c1dec6b70eba225219ed2d30a06346a11dc697294e0cf4a0d8ff4825f04bc11d95f107791d9e2ca963c89e736446ca8d8b088a50321dec3bd0d3a009411d8747016e0d6c67b83bd025e0fa434f818314024874987806c877b0094097823b06b61d1c80a80b7243209641de83e90172488467b903703061a84a0a841d8e8e4bcc8db8a5301c215d468043bda44202dc1f483bd0306078211dc0b7206e107434e823a8907120c64a4445943a364211dc0b7004a04bc11d844517260adc943847b07d23954a078381048a096413394e51b8a17a43fb967509e51bf62e3928089e736446218afd1b160ad42468fb0883b02dc012812f047611145c983e909e602245dc86371ffa4a0420e824509061164b1e448389062fd2279c025025e08ec350844584d2488439687270e5619342f4843509e2094e29d875e84770fa409782530d361a4411d84f30306009434e847b056e1114122967489e734546c88c43150a42dc6ad44458d3a02dc1f483810e5a1c9c395835f06c246dc7cd84f30936111401b808300c23b341584253825e02dc1f4823b04a640dc332d1cd21d24a048d28ffd252a120c22c92d3188e584c6af44839b22310c9a78afc84a708ec1f4812f0d2a1a5c8e690e9052658141bd86c3188e2c0c15a825286f7171c1bccd410c464a62149ccef1592508467a423b825e0fa401283bd030632ca0d1c33910f104be05b83e9025e1d1c0128e751786486412c901506b640641498c8f02cb23ac48688df1dce2412097c0b7206e0dec0b2812f016e00941bc94150112068c11d841d04ce4874964848319c640049878033226e12740848cc48c6f322c2e28c72883b0fa41c0872706be3bec70d423b804a04bc0b2837b016e0de4a0a808907d2344411d841d048a191c2cad23b1ea510761f483810e4e1cac1af8f9b105205a60b482b086f702dc1bc8bc5016e0094097903706f205943508089243a4b2410e821b251a05e40198361227a0e0470c837b0e4628021bdcccd0d6e1bc4685437987d221dc73f838082cb04bc05b83e9004a09a434b862b0d22529c910941b20ba1cb4393968502d25974156810710bd04be91680b7004a211c09783e902ca21dc01283bd025e1a8211dcd1518862a146b78d5b15fa028ca4f416587d20e0412c826702ca1d9c20e87290c6e11fc2d641658e4a1c8c2d68e9116ae1af435b86f124e504bea5395e704764882037d50915ee4822012c0b7206e01bc3398165004a04bc2c795090296054c904803516ae169a168c15f03fa44320b2c0b7206e0094469806f804a04bc2ca4025816e40dc0378673025e00941f4818302ca04c43a380b706b601bc0a5815321620a0c825914d12b62bdc88884450c5a0b4434e8f5a85a35954443820f247e391c0ee80a31a3e346c6148da71a39060e4878857114a21b446f889f11e1059605b802506b604bc90c826903050096012806f025e02dc81b813124820fa416891e90729009603780b7104602dc037812f02ca1a5434d869f0e7e58d415b85771052009412c82a717123a44ac683791955009639f869b07d20e041af8f9b004a39f415891c52601059605b83e90446473456689712caa441c10791d10146205c52c8e5680df01bc09bc0b7206d01be0378a3b025e02dc09b835b0e8e3ebc1418165030f46cc7d54165826e0d6c05b812f14760dea09bc06f147604bc09b813107d22484b2a91cd10722b549404137947601bc09783e9026e381ca464137a39a4a04b2a91a521c2081409b89fe80df28ec09780b7206e01bc1f496550d3a0adc0b2866506b61d1c7d78cf725e646dc607910305060d6c14f95a70dfa038410f884310ae21b40c388de8dfb03142ba914d22222e22332c165026228ec037869d056e02dc81b812f07d259547a3883908aa1994122963c8ccb05940988a3b016e40dc097806f07d2595434e8395239a569c33286ed206e04c441c8f47228e1a7415b94911b55199634e82b7206e1c94332813110723d1c8a3869d1b5627d42d39177051a10e615887130c1d059651d806f0d3a02dc097816506b60dee90c8183852a3eba0b2c183147602dc81b812f07d216bc05b82a72caa) (ReplayFast.packedGroup 6 0x1a741ce43938e4a070c2f5433d816e00940069219052a02dc012812f067a0e4c8eb800d2432099c12c83b10bd50e4e006921904ce09641ad83a7074a0a1c7d6433d816e00940069219025e099c12c87250e460cf49548d16867b3eb472595dc84773c2420041a3801a163c784955f02962cdc78a4081816e009400692e3004a04bc05b800d07d2020480a80b9073e068c27783930476091412c83ae84770e4c040823b028e04c41cf80b7004a003409781a309de0fa480a835b088a0a0c1438fad067a0e948eb95671cd61cbc47585830b450cf6776828705061a8405c87250bd2547c26587f7006e0e6c2748701223614fc277833c888b02dc012800d025e02041cf81a309de0e4c35083e9202a02e469187250bd2132c3fb84450b2b4aa41d044459d760c74192831707361c5429f833c8727020411d8147016e009400683e9025e0e7c0d19015088a091412c8393180e1b0437092731d5e236c48689051ed256d2222c0810476051c05b8025001a04bc1cf81a3202a0d6c76286a088733cac1d0423b816e009400683e9025e02041cf81a309de405405c9219048a09641c9823b075f539414a83af1f690ec66e290f719390ebe3fb963d073508ee006921904b240541ad8bf119c63714899816b04761c8ca86951506cd08ee0068bf124324054671816b052a00347a183a10dc2392c35c41a3a02a0d6c1349221028e08ec0d191bc873f2e4c0974081a90e04bc04081372ccd0e6e68a8a8515fa362c2228ce70146123473443799b22362c2228fc6826f054c0a5812f016e009400683e904d239d4a84846704750206097858f016e00940069219026e16b413480808483311c545907b1abd07861ad921904b209a413381e0825f02dc012800d25c604ba0c3ce23030d04be012839b048209a40978a9b048a16541d74241825e009412083790d3a009405b83e9025e0e6c1208a9b0dee4314688839f1fba210c71f91fb0e0d0e7e54d837b888e34d21bcc37b1a6a2a6a120c6970d2202dc012800d073604bc1f48183048204c41bc84470c9a2ab480a93a886f34314b02887b06f10e6e09783e9030609040a9839b04b23814012812f073609a4122837b075d0e6e1d8869d048205447ad8025016e00341f4812f030609041d8839b073e0a0c056439f848205440a980b7004a04bc53f808b08710dee54d85d324c60dec22a8d1b154a34721bdd26314820dea1cdc24102a23d6c05b8025001a04bc1f4818304820ec4348917706b605446c684472caa1bb43078fef073e0e6c7838d3505a1174e6908cfd24b2367a230cda319420fd462543b1816e0094006824102a605440a5812f07d2060c1ad83b10d42373470243b182a21a5c80e8f5a848302dc012800d076204bc05b8025001a4864134824108c21a7412283af09df4a1c4554461816e0094006812f24320fa40c1826904ce0964122801b088e0ebeb1e8a9a848304bc05b8025001a4864134824504820e763b38d02848302dc012800d07d24864134812f0306099c12c8a1e825f04bc34f812f073a04c412080b7004a00341f48e75075e09141dec69d1052340a1d7c12f0d3a02dc012800d07d239d41208461025e0e741d79015028e19c40b48ce519be2ff45099677263e208a1d7cd111136223cacb94950d923434558412f873a0dfc05b8025001a0fa41ce8131048239d41ad83bd0042007c01183af009e32441d892ad08f6226c931812f1dee3ca4360870f17160dea097c12f1a210ef605b8025001a0ec405b8025001a0fa4120839d077a521c0a384ef192222548b0941489df0034141835b08c2521c0a38671048613bc79582ad010a0e849bd8abb2a0a5052277c00d006a1184a4381471fe610763079414877b02dc012800d07d239d4350412fa03a04ba1cec41d0d3a009405b800d06b6486413383bd04821184a43839d0e521c8c338816b06ce545c8994461923222944608a6511e10e7620e80b7004a003490c825906b60fa4733839d15ee13bc70986df11890e7605b8025001a0fa490c8259083a399c120835b04ce0ef4a438725073a00cc89984ef01ba071a1cec0b7004a00341f4921904b2107473a824106b6099c1de8c25048a521c15381ad035207dc1ce94150cc20874b3582b325661184943829b0c8e0b42230cce71762317a20ec241016e009400683e91cea0d6c90c8267077a09141c943bd8e860a541d383a31c9607fc20c80df064a225432a86ba872735347a9923b1a050906120869d016e0094006839302a2054c0a58e030ce209041de82591c090ef60a8814b016e00341f48e7506b611821c9c0b7004a0034149d21904b2099c4cb4241816e0094006835b026e052c0a881531c0619c412094cb0e5e0a0c4954241816e009400683e91cea090409b815302a2052c70186710e4a0a4c1c985a686f733f49f98cd085a32fdc6cc4293a2ee169a120c025026e054c05b800d02a2052c701867107d239d4006835b07d205a4a6587430d4105a61418287254104de05b800d07d239d490c825904ce1bac6a48240825f48346138f2519e640ec30d9013299e174c9588d0e804b02dc81b83e9004a04bc0a881692b8e05a409795a7026e00940a880b70d220a4c1ad8cf72be2060c20e42938d3a0adc09882930c1e158c168889c85274a1c8e6887b250105a609b8025025e05440b486371426)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4864006835b07d237740b484e5166e05ac7bc416580de0a141d6921904d2003457883ca816f05bcafb951a80df0fa403740818dba4a5c2af955c80df059404080b706b633dc3a3800d00de05c40bf8187267246dc1bf81b70336051c0a681e10ace294c01b82831979066e3a3930300ba01549ed851b0a3210442b78cac830f020403780b70e8e0594006817102fe0d6c3d581b7030e051c0a6837f033507863a393de83371d1c1ad85670d3a46540f0803715ee066c70f41e1806a0a0c7598242836f1a44037417f86b600340a8814b06fe452453c828308c505c61ad8cf70e8e1b7494b87ed082205fc2af8ea52236440c1d34165810202dc1ad8747001a01bc90c869104b2099c0b8816482ff1b7494b855f118905c6422933918de18ec2b38e6a82cb02dc040921904ce096403786910e8e0d6c0068dbf1ce6059434e9195056e303ca628171277e2bdc28c41658d221d1c1ad869d056e303c0b281e1012a215c4868dc1142105963489219001a15ac7f886dd118902de05b81b72b8e01ba05bc0b7001a4f14040806f02a205941e584471a6a120a0b2c00d1cf6207205bc1b70ce601bc348817f001a02dc422837b121502de1079147026206dc037800d0d3a020434882b702fe088c05b8a331e1a00d424c81650476111c7b7838d125225acb0989ba84774b4c42f420f836e088c04088170b52096439294d11f3622320dbc06f274e00320b2cc47173e3f144bf406f87d201bc0b2901510f205943a3806f047a051c0a8835f036e01bc11e815102ca1d1c0a3835f02624054040835b06c20de411d833d06ba0b4416e860711f6284c5798cc1041d0de60a8813106b61d1c1bc844710f623ac5004379801a56a43504361914a2804120435fa02a0d6c134835f0c563144487886d121a2304a10891286bf3724326423d810205941ad874700de486491081b7848a08f40db823b24760cf65458d5f11ee35da11dca851ab623dc6b741b7836e48ec4868a00836f24145004165847600340db933900de05940a38e55166d08f6623923b1885059611d826704b209140db816500de003472a8b931112371444385eb248a13cc940963d08ae4b2415b423b80de003404081a3036e08ec31b8241047a0cf42e28d80867b17146bb8af317d6508455e8d7c847b2f4c55e9280847702045ca41b7847a04c40db823b04820d74168833d20c60b721aeca630b8a29ea19ec2d105ba181c0d8955517d50b762e28d5685a3349c47b8d30848330bc2e28c3e847706dc0b28241056e08ec885424194ba003211dc85f056e20cc11d92d308ae30bc5e996131a4d08f60b28241048a08f4a338c94847b217c11e923b150909060b2806f01020e04393835f06c2524435080891df65a2a11ec85f247608ee6218bf52c26356a0dbc16500de2e6c00641a382a2205a0b2c06f0102003413493c50d2e05945ca941482cb01bc00693c50d2e09a40b2814d028e068c326952118a1068e0988447034621ec46a41a3888e06dc0d1813129fe343436092152a9e132c15994ad0b12168ca578a14836f352c2e38cf883472b242e38ade82cb00341349221245e1cb4393872b06be0d8423284771d864342037c165048a09a456c8165010201bc1ad8747001a09a457883cb029635d20b2c08100de0d6c67b800d243205940d18cd723661d1c821872f0c3219cc4908641088e5484979855d12421904223851b21ce52a20d1c06f01024864098800d18c63c245194165836e0032037c1650ce605940378081001a068c122825904764ce4784914d245908ee0bf86430916186c0988c9b138209020d1c00d00de068c91a86a0841f518c6be41a38102059440b8153001a01bc6ef81a30d4211a4750800d1a1a404c360853f0a26146c3bb92cb047602cc1588035047a033422984f682cb083c0b2423b8eee4b2c02a82b12cbe02ca107c06f001a08ec13386a1041e48da11dc06f010200341ae81530d42083e23495e926dd06de53c88b883472b3455c406f801a1a5c134806e81030fa4152808107720eb40068673274e0596a46948b026f3a9c3e991b91da104be60a8ea71b5a28da040c00d0772020434e93a71eb50206006808106fa48da040c0810d4102de2e7898e8103003434b83b900df29e4a434025aa621bea006c3e501021a7c11d8131004a020409780b7001a0d6c0d1813700de059412282690779059609781a3016e0094006835b047604dc037808107d2348c1418697036e1ca4107901502ca3362107c69d1136498c86289210eae431c2e494cc836f17a49f3872e826f009411d8131010204dc34b8245077a08ec09787250bd2068c0db8435121504de097823b0e4a17a40d181b709d200cc265951f010200941f481370d2e46cc107914501b60e4a107c3792cee208c5a78d47151a34749f78b04836f17a427880dd02be17aa09bc025047604bc39285e909961cc41f481a32b4e04c40408b93026e5174a848223241a00d4675852b05a6083c0db82d11e663d0472c875905ba4d645a78b0485a33aec06d94f4836f0b4423083f51a7e42520d1c23b06fe08ec05b8025001a0fa409781a3036e02046918287067a0d6c788872e867b1ca419e41b7816e0094097800d07d21c943918081036e165419ec69d02d106de3918725036e3aea11dc0b7004a003490c833d048a09a409780810476) (ReplayFast.packedGroup 6 0x4862097c00d015a04a41ad828b216200ac0a5840082530034371812f017302b4006812906b61d2414583a3026e02e40b1901506ce055c69190f704b23714af541579caa470c43586e92be102e609b800d02521d241ad80ad05160e8c50481ff02c640541b380b91a4643dc20c8b3719620c9421f8676817300340ab86850171055e0068129051602b41ad8a090e920e8c09b816306ce05a47158cf70cfe0fa455c8c95118230446408ca102ae4a7463340b9825202b41f4800d0e920d6c1458a09074604dc0b1836702d21eac7158cf7202a072c33f80b902ae031442b886d114a243c4788913238a06c415a83311e35055e0ff91b10aba529205cc28b0e92060c05c95eb1962166421b843d0d1619dc27782b70d8220e4686815715f905a631886e923264e6421e859882c704dc00681290e920d6c056828b074628240ff867f2996440c90c8245124218643214137815a04a41ad800d051628248eb8f1d02520034056867f026e32cc0a889050b5e456c90c4137825200343a4835b015a0a2c1d18a0903fe0fb433f83e92996452488187290c6a18c4851802b003e48642d684d3048a111c2548163299243f420c882f043e0c942b581371151058e3a4828b074628240ff8cf71c561a148d8806f01fa4bec32e81370c8e325209bc64720d241b45428d9104f62742094c129001a0a141f4867f026e23a43d68163157228e45d78c1119024bb465041638d0a1eb47268483250205a40b592df02c505ae4b38a8d2c26358a0b4cab10b8e0cc415b842704024ada09bc00d050a0fa43d68685015a04dc65981a310da22944608913121e0914ad74147868a391209bc00d050a1d144cc81290cfe0fa43d694c31b7e407c34280ad0906051c22383cb02620e5409b8a39131e2ebc6088c81194206c47654137826e39320b2c00d19621d14942872f04b23e72094c3e90251051e96e8ca11896259c4a889da8253003414294fd025238ac3a281468253003414294fd239a060c0948cb3016e1bf40b14129801a0a14342812882c71a2c15b40ad86ee02b20abc70725ba152468e40ad801a1a14056414d8d165052056c3ad015a0ee4142812f801a0fa43d6812f1d3a05da056c00d0d0a0a9400683ad050a23a400683ad050a0fa43d683b902ee02b4a46813724f902b61d68285001a1d146df814d07d21eb480f80b7077226643458da92c6e055c2d785a7015a1ca4a874157801a11d40ab814b1665055e2d48d672a1e256a0a6c00d075a0ee414283e9025338ac3a294fd0252051e44e94db1c3904a68e6813721d102de33f800d816e4b8c00640b7801a0eec81b828480df157428b400d87ca05940a38157016e01bc0b495c707d2003434e8129029a058a0b4c691016d05960a38157001a02dc037828507d20eb490c869104ce571c0b1ca7f1f7a1a743b9414782c60dfc0b18157001a02dc037828507d20d6c1d6869102ca051c0a68ec50ace3bbc33880350506090c1cc856b2b8d05960ab80b70d22058c1f4800d2b8e1a74094c1292add058e0ab800d016e01bc14283ad07d24864348825904ce1a74a4382951ead055e0b1837f02ae02dc0378285075a00341e5844702ca19a40378285001a097c05b83ad168234d4482416580de0a140b18157075a0a54006825904be516c31d835b20ce532a0b1c15700de0a141f480b7001a1a741ad83ad2432052c0a9815102fe1c8c0b1816502d20a1c0b593391e1245320b5c69d02d6446c2b58f5a82d75304380870f0fae037488b416985623fbc1a192cb0fae2d5c28d416585061aba0b1c15102a64b5a0abc06f050a0fa405b800d0d3a0d6c1d681570296054c0a88e031f2e19c412c82830486058c74f87130c1e3d6a0b1c70f0d6a1c4479f415780de0a141d68292828b123467e40b780de02dc0b2816b02d201bc05b86f7050a0d6c1d683e9001a058c0b7933902ae051c0a68145006e0b4c87b886d12322294460891326a6243a0abc93124c6431435088870eae055c1fa805d00aa4dbc120416f82d6058c037828502d202dc86286f707d20d6c1d6800d110e05bc0a3814d028a0b4c35081712b5215cc2b28b570fad05c65fe8fb3297a531a0b7d48d2b2e24c468694951561058e037828502d605a405b90c507d20d6c1d6800d0d2e05bc99c9487028e05340b1803710da2304686891282c70a0c317816304860ac4848843882af56840ab416f8d2e01bc142816b02d204c405b83e9290e051c1af87230c9a111c43d8adb155e352a0b5c00d04be05a405b8d9b00de05a40a880b7218a1bdc006816b14ba088c5fe8f652c5e498c3aa416b801a097c3504169816e01bc14283ad2432059612282692cae340a05bc00d00de0a141f483ad016e04c40b2816b02de051c0a682811bba05a42728b371dde33943508cdf01120ac4b3f902b0fc2111c99a824106ba21ec168416fa13e52344989597263e1b244ce90e31a1a49f20b5c06f016e0594006828506b60eb41f482690d2e529c31595e708ee521c0b4814713863bbc163941502d205ac06e8a8320e505ae2ae920f17760e820b2c00d050a0eb41f481510296054c70182811f2e096453c8c8c816f01bc14283ad07d2003490c825902ca02dc61884e72ce61ca4a8f8be2816f05940378285075a4864134826704b209141ad8ad902d61ca439186b3016e26520b5c285075a)) (q (ReplayFast.packedGroup 6 0x22a46c5947921b922a634888a91b3e2c0c64d8d9d24ce0fb41f78bfb11a722043c548a991a622a246ac3e711aa0fb464d8c4707de0fd45fd93db1b3d235646a8d4107ce23ec1f48b8491f7311c54590e5035e06c478e8d5e91ab2a2c0028b8527360f9c62348d395162e7464d41c183823aba462c2b3028e178a45cc6911b1522ae355871d06e522a60028b84913f1cd436293f29137142c812849322ee11ec74892f724591a3634682b6911f288409e8bd2911b001434c48898042563a443cd1b1a3e4c7c690487b8ad22a7243bc87719f121e61048e3c90ef58c467d887710f243bc66d487998ba316c43bd63119f64b8c5de83fb18b921ae33d8cec90bf49b46774857876a2d2a200c3210801211e6f284b3094e378a422ca4b1685210ea888b2090732cd41f1412f825e3412419c6530a5e4c323cac06b0126149c3ca482f86024d52138cdf71bf617746e740d59f1237c47e58e7101aa3f4a0ffc237000a09c20cdc1ff033520a68298b9e86ff1c741bf8eda8eb71b149ea875b0bba512a40bc24d102d208e38394290d5120767ac8494902f001458c47e18aca3a6220bc5012062105a3e9c0cb0192104a074c0e92c2d1f3e28f84fb21850f761ee92528f571fe477f477383f24c023b3ce390ece06040c58dc28ecf38e46dc8dbc887f10fca0341a5a97606923aec49b2b224cf2389c01f2c911c4606591a28e03126c24c80cd22591016070913703f2101237ec9a3091a276237ac79102aa2d1c84d46ef9d923d6a376d2750ebd1bae29b86fe8dbf56fc49f423180d208c236dc08b1cfa496a183c25d0d66169a118c231060e38d2012c02513c51b6653e8f1314fa393c751462f8b4e119c667425d8c5e097432646b38e524da44ad46af8fca0bea33bd1d912b6119c2d34669a02e02ec2d4466588de169a330c7f72b2251d4289465d99de2c0c6ce95391a3519568628d9f1b4605147b486230cad190e22386368c77440c2d74637848a0f2202bc05725f518d617c865127625692303c62b2669174e22390828b331b246c945958ad64bba2bec5830b3d15be6a0813d151515a656f813d13f1159e3c891b48ab727e409a893e8a5706c45b344f383624392274c79128b5095e1b2825689cb48dc4b683ba89a741248c2851889532dcc245c5c516b5120e2b1860e88c73c9c6c0960f19f1095e12b9624828b05146cf4461a5ba191c9698699049a2c02229c56526de027490181dc888b03342b4964c88732e0c34c433f8ada02bc19f8d00882310442af406181060182218c55d01c241e40578d0082db05b451a440f82da57140fc83a08803037c19284950ced0186058814f08ea0182178c2f10a310f2e9448698877b0264ae643bba0fa4d2491b43b992b62e021dbc00508d241f491b936f2b36479203fd11300fd0ec66b98fca875f3b5c35c82cb006d0eb60a995d8874f0accadb43a5816212021d1c56b0db64e020decea90ad6139c2c0851700b202bc17b82f30e2a3b4c65b81bd0fd50e7e4b38c00867b0da419e439d9f021c1a1cdd2f30e8e054c3af43998b1e46fc37a43958b0616a21c9c74713d50e363188c548703176c814437f856652aa1bec69d056d0dee12690b486f3186c364865886ef4c7c2da927a86cf186c53b4361958225221afc5a92356169c7488154867b18e48264335abce3ac217cc5910db104667548cba80cf019c08c42dd8c560be2008c04700210b4e07a87ce83d307a485f42d1852a535a15ad0a124590a5ea9993e085271b2495e42859e12163c62a428196ae4dd213fc1910c2109ee07590d284d34af4a1a86c12a81099e875950c84bf10249dc4259a9ba169a11ec585227108ee06f9080841f4824916890b086a54220ffc4e7052e41cc06e8a3c83c309fc1618bc883970c0c20f8334836f2c6c24689908347086c10e87ea8337139c99a90731ad614dc3eb4187845a1f0a0c1c22d00121f120bfc4cb0d8248520bbc0c90af905c66ad8d91144a34520b7c55b0a3505ae207876282d303742784165a11e433c4f441639c423dec30b4157937613444d341538de21bbc070414d886242ea0a5c2b3028f132c8c8413795be1714579412f8b8a343a006c00d17a504a639e873917f502e6a129060816f184450c8834815b35bc542820d192900362e28bea800b0f940068689001a02b400280b7050a0d6c3a4828b14120e8c0ff90f70832037c19280b91812325a05cc35b14121d241d181ff02e6539c2cb85ea816f02dc09480b9000a04dc006858f1e12325a05bc14707d2001491680050b1e00343a2812f15de3c2405b814b02a648240b28b4926721a2c78f412f800a2bb40064005815a00340978005050a0d6c3a4828b14123d7c0b690f70832325c06f832518110016006800501720532002c12f000a40541ad83e9017202b400681510d16486434282591882467c9498182800b00140a3c0b9026f05340064005815a04bc0a883e9001a02e43718005012e025406280d12bda215c4608dc1028d0016056812f0172211c0a88137016e36a400686e302ae52fc8748577200a00120abc12f02a202b4a68800d0e8a0e043978267196236fc7208e1a826f0fa41db800c825f02e4056800d02520a141ad8749051628241d1914921ee04742008672825302e4056800d0e8a04bc094835b05162824858867f2996047479286192c8a) (q (ReplayFast.packedGroup 6 0xafc0718f95038e3e1408381031e72379c1308f8f09fa154c0cc880484c33e540e38f850206379c0838f3900d60afc0858f910192098413d90bd100a09563be825484f7071c7c281071e72079c0818de702163e4429182bf01c6033436586cf082e3e2c0cc8805101e154c30084f90bb61eca0ccc2bf01921df42e0931b1dc605ec0cc42619e7202340858f91057e0324007877904c1071e046806b02163e4429182bf01c60c143828ed505a620144008f390efa204c3d1810103e23c5c6f38ee3263605eca734003867e042c7c88f930006071c7c7843b04f6399407c80fd1bce3e1418282ff06363e547c188050f4a1df4287841c84f73e4c00181c71f1e0afc1ef87890f1e1df4404831b1f0a041c0818f391bce4c6c13d81891d6d0f7e7c98003038e3e3c21d80c507be379c08181011f0a3ce418282ff1f2a3e0c3d286b509f2416492a91971ece3adcad0823728650f7e0e38f8f017e0afc07184311f0a041c79c83df1d6e06240e990d5263510c615f831b100a10ae3be92f887bf071c7c780bf02163e4429182bf01c63ce413d87790efe1e0c40687bb1012154c2ac84f92052176c30086cf0fee3e5433585e7229e073c78b427b80ea0afc064842b2635071e0858f910a460afc064827b100a200c3be87fb0f0e0f7c7c280fd020e040c7328f391bce13f48cb81c7263510ae0bd9103205d0f7e15f810b1f220c0c17f8f891f0610ac73283df1f164be488c8de687bf3bfc2ed85dd07be3c5a215c2bf01f203ec6f38f39225258b40bd902f23123ada20ec1bb1f1509ee15f810b1f22038c2a984fd09f639947c580fd1f0a0c1413d400382163e447c982bf0016399407c80fd01f6379c7c280031daa0c6c7ca8f8f07521f3c7c540039bce019479c810b1f22148c15f80e31002000c3d1817b205e539c78b400380ca2014400877d001e000c03c431b857e042c7c88ed5181a3e52005cf93001601ee2dc8ee28017042c7c88f930a460afc07180cd019603140058f39020258846f38f85007201ec8b387830a0220247c58ed504f70ea47ca41159bce00e40858f910a460afcae4400b811a042c7c88f930a460afc06581150ff2003c03280010016379c0818f8506363e3c27e827b09b20b5c16f82db0d463d9c8fa8f82863701946f380872091045615f810b1f22038c3bc88010aa6140427e8f8b1f1e412425c8de70072045215fc10b1f22033424f84ad094e3e2c8bc8f8c8217042c7ca81051bce0c6c15f440f83fe3e0a18dc4b109563e2c1d48f8c857f0afc18d833f85ba3e3218dc10b1f2a10ec25d8efc857f0b747c684bb05ba0afc7c642dd8b6a3e4a15fcf8f02163e540828de701fe39941d4870f0cc63e2c6b5932b0c7a0ada130cde71e72095698d817b205e06660c48198821709547c5810b1f0a0c140828de700ca03fc7328039011a042479c80e3096209dc3bc8f930a62079c409425582163e1418281051bce019407f8e65007202340848f3901c655ec7c6852f095609dc3bc8813044f079c7c941c782f640bc0ccd1031d6d05b679c8de7205e06248af8eb681a71dcc113406d80da09940b695930c321a5434b867f000a034c360841d0036066439c865681a701b4391875f01a50666246801a81a70f9c132816d0d2a19fc03686490c5a18ac391872b0d2e1a4427c82d70c7a431437b951d0caa498c3ab83ed1d1e449c1c183b32632034a0c3c3f50eb505b634a869704ca1944a4340d39fba3ea47bb8fe3045e012c21582550f7e1f1c85587f1211e117c7ca829f1bf901b6132806d242e1a5c16e867f0d2a1a44002841d2c0a006c2e3854d1a9501b62b780d30d2a19740b6806d000a099432683c1067e19fc17d900f07ce0ef4232936b0d2213e431e86110436067c0cc8ac101c20b0415f803704c2071ca89818684c3086c5418a3c80db19fc13280d305f605b4807865d0c9a0ac42bd867f04ca034c17d816d0cba15bc1f383bd0d2a1a4427c863d04c201b41609505086101b68078187063a01b420a41878ec61bdc74790c51efa3f0474081871f31098632e833f0cfe099406982fb02da15bc34a874b06360bec1de950504c2038218dd505157505b632e826501a60bec2b7864d077a119490b936b0d2a1a5c002948707660cfc0b695fb0062103c158831b1e95103e0ce861082db0ecc1de816d053e103c55d80e107420afc83a416d87660ac40b692648cbb099445c456f84ca034c1de92170d2a1a5ca0a80dd01be1574307441d87ce16c45a18cc32736308219dd367171d034e132833b083a197406980dd0ade22e690b869511531a5ca0a465d86521a54348865d20f24b1429f870d1225197634b8265242e1a54a0a8265242e1a5434b9505290d15be17b806e883b099432692170d2a1a5c285841c84bf1d4c306401b9152311c1f38b031516006c6a08005170a15bc50b8d8b193622a4623865d25562fec348825f1b3a4314686465d95162c0c00d8d41000a2e142b78a171b16190e941864326b5006e64d8b0300360cc46ce88b9000a2e14a3c9440803700145c28b0319362a2c00d8d8b28f2294200dc65d1a3600145c2890d08e65044484824504d651fc00d49098cba346c0028b851606326c545959326ba275c09888fb840a240a32ec0051606326c54584f9216a51e46c586970d22197246ac58324d522a646a8005170a) (ReplayFast.packedGroup 6 0x12b42598f8b1bce16940c986da820701147c880fd05ba3e347c9860520923e3c7c99209198e4e54aad40fd808a3e4407e8f8b12160cfc00584bf1bce54dc3c1880901d21f3c7c787f72052198c27c8f950a4a430a07ec4b7067d03e66228e6481d318147c940e3a0923e3a055d53709f610b4991877a808b0004055804522fa0cfa063c5b51f1901160638f8b01c63e3c21680ab0b36002c000849f01d205446228e65008a13fc22e87f10f064c6c6f384bd20ae01447c640e9818e038c7c7890b1f1602ac00580e9206e03e473284ff134d03e60558001188903a600594a31f25038e0558533018e242c22085a6818f02ac00084b5067d02ae16e8f8d05f25832028c5bb1dc5007e3bd87c1018d002e0058f39015601447c884c700a23e440058f3902f60004a97808b1d6e007c0c095ff1dc503068dd808a817705640aa81230b4d01460bd800100163ce4060821f00a205ec05d804d1e5a1ddc34f83b7000a55e40ac8eb68177002c79c81f7017503060058f3902f6088a05dd6411bcd01460288f8b02f6000473e80ba817f03acafa80a68177002c79c80ab9bce59040c681911d6d014673280eb02f600042808051093e12842578f8d1bce0a9c04582ad1ece008c7c282df24aa3bf43c68f950fce0c1419b40519cca014405583291bce0194280804501d602340058f3902f600e40dd91670ef61e0c3be86030f0e202440c855505ae1c0c110943103be3e241548708815701446f38f851cca10ac28087890ffa201440c92551c2e0b5c16d8f671f2a3e0c11b8e09063e0b3c7c786a32c3d014673280bf004601447b3850101760ab47c292550f1e202470b8f951dfa02aa05fce6502f6000404580bb897e02ae7438f8c8073148c7c9400b80160614771400f8a0229d2005c00b03163ada005c11d02f6063c6f3804f000200140ad808b231205d464e84c4800700140ac4001818a03240018727017e3ce40008e6501f2379c005817b031205b475b835b00aa1bd2005c0011cca03e46f3806501fa3e147c980bf1e72079c0858f910c12002c2918003057e038c06480391f06003c16b910f03961de43bf87831f121eec40483dd043242f478b832d0f4500e603281e70a46585c3be910e801f000473280f91bce019407e8f851f2602fc79c81e702163e44304852300061cac393872d01c6032c11f82cd24e20f6c78b8f89011e107c85240019f2602fc79c810b1f22182429182bf01c6023406085531006200440387870f7602ec10b80a70002010c01c800f1ece379c1508f85065602aa05dc0e91d6e02fc79c800b0192073c05d40c182163e4428080c11f1503a60858f911f2602fc79c86090a460afc071804103a605cc7c580c1289e029a060c00b02163e4406684f909fa1ecc7c740bf9f26000c06680c901961edc0838e651f0a02fc75b80c10f5e03a416b82db04c23e0c78b81ed047e0b340e8811322d103a606087890192032c06687b71cca04046f380390016042c7c880e323923a5c0548f8b1f1e13e43d940c1817e3adc06480cb019a1edc73281011bce0afc3be818d263502fe0058f9318923c5c0f68003017e08e406480cb019a1edc732808d0202379c01c81071f0a042c7c88f930a460afc97c899f0ef60c0c18282ff0f0e3e247ca8f83231e0f6c16686b505ae3a5c7c740bf8192032c06687b71cca02340808de70072041c7c2810b1f223e4c29182bf01c63d9c97c899f05be1dec18282ff0f0e3e547c18e97015209547c7400b80061cb42ed85eb02163e447c9852300060324095879f03863e241f0836303e63e0c0058e6501f203f407d8de71f0a3ce49978609083e1eecb1d817b02d9002e001879f1f1204ac06481c307c23e0c7c981f302163e4429180e300163e1408381031e72379c03281c70181002e001800b025603240e183e11f0602443cf8f8929623e4c0f9810b1f22038c05f8de702023ce4304822b083e074c10c8eb702f6013c1b540bf82163e447c98523057e00e4b14400b82163e447c98605024e3ce4080810f1cca3e4c0f880bf001604547c680e91f1d07c60858f911f26148c0878e65024e3ce408081071f0a000c10a8ee3072e3e2418181f0824f000c0938f89072e09ee77182158b723e4a0b9c501289e460a093cf9303ce042c7c886090402043c732800301c603241158215042e05ec20f8f85020640bc093817284573e4c0f3810b1f2218240468523057e038c3da87bd101a202430090bd0aa61d443a9870309fa3e54a938f8f0d6a52c4005881300d63e32087c10b1f223e4c00180e301f203f407d8de71f0a3ce4032860904560e5c7c4841f0606085c3da810f0c2a22d2115c10b1f223e4c07d8f390c1203e40718ee3205e394c3dc877d045506e60dc8f1684c3000c39587270e5a032c16b82db24e23e0a115cde7057e443a0f8cde70072023415f80e32229066625b8494824b147c7c740bb81763c5a001c10b1f223e4c302800281d304046f380390332042c7c88523057e459c0838f850202379c046806b02163e4429182bf01c6033406484f90a0209547c58f83086a0bfc27886a301d21f6486687dd0efa1e4c97e931b03da3b8c0bd96071e2d03a616d82ff00d60aec923822b1ece32a421580e903da07c478b81251dc5095627c85010f4a10d47c541c780ea080415f80c904a906660858f910a46)))) (q (q (ReplayFast.packedGroup 6 0x540248f8b008a3e4c7c8860904020144032806b1bce3e3430a82ad07523e147ca870511e61a14a3a40519f2600547c8860901ea00e47c7852903ce024c0018eb7001601dc8538775039a3c5c00a800f1cca01247c5800100b202cc7c880bf1dc601d47ca870500a102fe0008015001e39940248f8b00b204740594077802a003c73280491f16011419f920b1f2a0c141858f851d2a3e0a03ac0491f163e4c1d485c11f19012600a800f1cca3e4c7c8860900723e3c005807f1bce111c8a040459f2600547c8860901ea00e47c7852900063adc24f80451f16012421684fb0aa620143f79552808b0b747c68015001e39947c98f910c12000402291e2802b00e47c78093002a3e2c7c9852903ce01d40318de7017e000c75b80391f1e3e4c00a8f8b01823c5c049852903ce01d40318de700ee07ec01c85b5248a3e3429a917f093610f492585e909b5030608981cd0bba38bc9b0927680eb00547c58f9300723e3c0018eb700020bf403a8de7017e0b747c6853522fe126c017843d01c201dc98286890b4207ec78b85f10bba349a05fc4bd018d01d67c980750976031a03ac01500ea379c7c5820100063adc00581ad0b4212c42d78992802b3e4c2da801480ef000c75b85a1040200e47c7800b1dc6069c088804d00ee399203dc065211209da03bc4ff2319018e03284b101da4224087405fa15a4cdc3ef400f80063adc0e9800e8083176c27b40399f26010473284cb00be3e4401c86050a46000c75b800b1e5a13e42878f8b0b4212b40318553100a202c2ec406380be3e44265803901ea3ce4031807a8073379c078803880bf010473284cb0a1a3e4c7968f7b1bce00e4077805185ee3e12020c0411e72017c7c94041899601440208f9280a3014421d902300c609ea028cf8d00ee014400081f7032e030203bc4c71f1a0144031c60f2079017e265804100063adc0e9800f0b6a038a020cde701ca00e67c7809b00063adc6f3803b00ca002c00080411f2212cc302852300f21de43c18811101216e42a98ee309f201dc0318f8b0b4216d47c693d720521fdc35185db245a193c331805f1f2a038417e956d0bfe00e4472881280ef3e3c29c80c680c7018c82480c680c712dc063405f80063adc0fb81fb03723ce2020c5b50cda3e3200ad57b1f19003e0318f850082379c007801500be002c3258077103e0b5c16d840e80ef379c2598f9080c70a8c00a4041854e00560318f6700063adc00a81111dc6003c7c88041001600041568e7d1f0a065c16f8f390c16089c8e9406380c6379c0058ee480c7048c6f380031d6e00540888ee302263c5c0fd8f9101d6010404e800b000258fc55f80770ef61e1c92f8f8f0a720cfa00ac00f00c63e440018eb7008202740058001002a02fc0748de702064c6c40f84f90ef60b5c84c81430282166c1b78125024658fc1898344824b192c89a40e9801e0054092833e817f129c18a8f8c802b003c7c880eb00063adc020800b1f1e13f405387890f1e1e844048143002a379c05f84a70ba23e3482082ad07523e143828f94817f000c75b80411f223e3c27e80eb014e1e3c404851f0b8a154a00ac4b30205003e7c88f8b095a3e447c5800b00063adc8c187890f4203ac2d09173002a003a031cf9101d6000c75b80410016018c7c584ad0b42460c0078789002a0b12031c7031f2203ac0018eb70082018c7c784fd0a3e029c3c7880901d2155a031c33f08661c0c7c880031d6e010400583151f26181429180bf2bf213e46f3902900a612e4031412589724122091cde71ece002ca418f84823b0f9c8eb40e3ac163e3201cc0390866038c02984b9090203f633f947481c73e4401c8433096e41247c780e31bce03c40018eb70076180c00580fd2082448c40240fd80723e4421984b720923e3c0718efd1f2a51d424a8e2b01ba000407e84d308f60cd433d889881fb10cc02c934081c713e427e847d00b2399203fd53722261f3a01ccf8b1f22180c0058039097e3e2c7c884ad00063adc2d090491f1e13ec2898ca68073379ca9b80e30f0620243e796031f1d000e00182151dc62eec16e8f8d0a6a03f424a82dd1f1a00e421e85a700fd0456027819d000a0552087c03f04ed00e601c833e80ff0014aca403980ba000401c8de70972022c0c9827a807300e4abd8f90807301fc7328433007213f47c78539033100e600584b326361e0c40480e50006180c01c855280ff002c92e8f91022a379c07884b300fe043a08ad25d000612e41e9410fa4ba3e440008c450006180c07884b3021d0116005849f0972379c0788044821f13e428781250aa5040e98d80e5235d000e001810301fb12ec19f40f9896e3e2a001c0031f25011627c850f1f1e147c8c5400381f23e2c02e804500063ce4114807a8007040c02280fd0006080495a40fd81f23e2c022811d01f903e67c8804500163e4c30285230b723b8c7958de72a6e1e0c40490c3000213e428080f882070114a0a8f93206e043c0818f38821f064403d410382063e2c00580010b6a3e348248f8f085a14a40878de7007e12c4076807917421de42ed87f91ffe135c7c884f922f9043e02289a9032601ea081c103067d042e324812082070174022911d01fa51d431481210e82505207ec0052bf50116022827a81c7002ca9b878310121f3c071404581fa01147c880010206) (q (ReplayFast.packedGroup 6 0x42e02e879102aa042c57f416d87f6281c211833302d9063e29a90f2831b11bc183418ba576560a0c4d2bb0c6901c62a0807082df54840b741859ff213d20c0c25d04d905f616f938882e705cc0ad417598be0cc456441738d2a05cc3488cfd02fa21dc1f38175159105f633f885e82eb343462f41738d2a33f46108a4d02d70d2c70a9053026248b484e8cd082b7339c34d8c5719ce24440ad8ce9176e4d1443b415b800a2cec674815b18322e74522415b82d60fb4674887726ca056c670416d86924e94989923120be14c40f3933282d7339c62b8ce910ee0f9c5618d0d0d92215c670415b8d12339a0accbe51af20fec6424157a5b6115430c8268822b04540ac8b6c82a30f9c05e4115822a055c5b541158c36054405e815b16724b4c223845700722dcc39c890b16be162408a8b130e4105461f3815082b71a7c5b94151964e05445b8815916da2a5c0ad816b183a2dd20b5d19d16e5056e593815116e22a5c502882082b31a245b941578d2a2dca0a8c69b16e5046680382d91a19045680c80ed876a1a7c37740e3849a0cc4173837503a6208205ecc3f0d3e30fc05e83b520321bba05ec6890d2a30e434f8c171876001458e8b9925a6111c22b8039016f517c2d740579b4a0fd4651400391d2000a024caa922aa2ae2001c611000602dc00180052b42045472a8a89106a1c942f485eb2352183c787819f1826102c3b2804902a61dac8b78f6d0561000e46c80570672000c39f937d26021dcc70d807907ae2272001c0570672001400181f9017a1d7c39285e90bd600a43e9841301be038c10f40bd800602f402b40e3805204647e640bd83f2001419c832508260f5c5d44003800a015c19c80030ec61d9402487250dca1b9c2f485eb1ca2304c01487f7043a040407d930723960f0401984f10a360fac26082fb0b620adc122932501c64a245be813513a1015e0018e5500ae1d8c3b287250bd217ac0fa952b02a6183c98081f50eca132c36086a10aca03b41f38e3b1b422c146868ca080af3c3c72a80571992183a02bc1f90ebe1c942f5924300ae037c205875f0e4a17ac2f4872313c6000c8e580330c1e1ae427885650d41015e3af87251caa4f0c0704049820e1d8c3b28725063217a429d80568007000c2f685e903ea1c943b183d71c35000e001875f0eca1c942f592432a9e01241eb8ee88093001406f840b239600cc02484f0800714ec0018f0f00af395472880bd1501000e29d80030de21c942f5805707ce472c019806d09e1015e29d80030de21c8c39383230d221fcc02b860f0d221a5c8824057800a395427183eb27c6015c0a8937326c6193202bc057224219320a8ce550a3611dc140825b2811035e06b8b8e828748ec0954141a5562faa095c68b003502ae0558aa8824f04d453d41258d4626ec074900c81fb55c457f404980da0faa01dc0fd12aa00ec02441238e4a043e03985a681fb255407e868925c6250c4a7895312ae4d144a340fd8d36255201dc0fd12aa251c0918331125a0f9c4a2810f12ae525401d41238e1a14fc08ed203084d043e4138cd512a903f64aa894d128e03f44a283e7125a0cc4386869f282d03f64a680fd1286251c1f7906f1239014696a858f24520144ab441039e0a47b207ec74725c2255207cc5470a1103c639f94910c2103b614b91c681d72a7456f887b250503a60ab89da81c71a6486e8c4a818f00145a140c1911e2c6205fcfcb095637c2059c62d0c99022e16483ea80ff269cab9892880fb2ac458583f5157101e6348807900fa139c5f88ed310361aec0e081bf0dc21fac2af88d080fb01f404585170a260164962869d00fe12043898035050102ae40b8bf4811715ac34d869d282a01fe1f282b880f301e4273807d87ca00a203cc3d90bd901de6528d85041a2a4a03ac005162d019612290b480a74efc05993c70511014602a93ba80931a6c4a94045a76e1c54208878a80771a244a74039808a34c401d8d2d000a00e45a840458d1234c201dc6951a5500e601c8d2f0d3634c201ccc6928824b4c1268ad714aa34c401c803b07ce30aa01dc2510496186c47188e520a61a7c65c844b14b604cc3b687cb26aa1ce432d4039a882094412683490e764aac01c8c2b07de45ec210842307120ccc0e6817c80730f9c56b401582f626a2007d4410795002e0b58e1a80071d7c19287628003003c19f80f900063adc2d0800b0002379c01c8f8f067e003c01d849f015612ec7c8400f802a003c7c94015802a3e2c00084b11bcd003e0018eb70002379c01d800b00fa00e47c78529008a0cfc0248495006600547c5842d001e3ce43bc87f909ae37a42ed81c51e2d01160228f91067e012424a8023002a3e2c01c8f8f09f213fc8ab8e64808b00e47c780151f1600046f3800b0089012600a8f8b0002379c19f80391f1e002c29a8f91008b3e4ca9b807f0ef217cc3d540158002379c19f84332af612547c8851d1f2612cc302801480030cfc02284b9001e3ce400080530116065c13d4045867e12fc0018eb71f1600e47c780451f2213ec2d084ad0092329c8a085148093000c2d74045867e12f429a800f1e72085477181f7032e466200ac00f1e7200e47c780031d6e002c01d80f100fe01e47c587831012154c27c84fd235a3992007c33f002a003c73280491f16014427c8059008a10cc07e847e80a3) (ReplayFast.packedGroup 6 0x2fc1f392e3034d035601583e90322088c76f80bf01620f9c06a81f90c1e1dcc15a90250b4e1c943a783b5034f084c0d240d5844654ac10f402b87d23b7c05f80b1044600ac3b995848057088c2d487290b5e48b401589f50c1e409435b86890e1e1baa05fc567092902c611180b1274e088c30780bf01621c3c348802b07d21adc394835e81630354036802b017e237405840d59dbe0352058c2230c1e27d41f3949b017e00ac76f822307d24414ac284e9019e07dc0d380b108ea409c350821705160852058c0bb016214620d3c9070ca102fe05f86911dbe01b406ad10503e902fe1118edf13ea00ac06a86b505e6069c17582c3017e026c1f381ed053a082c14594fd293607ea105c9f51dbe088c1f486a1051a28b49ce840506bd07b61118edf00561ad417981a705d60ac40d681f10d4222f478f81ec83e31d2426f41ed80561ad476f822307d222f4220835e834f040436d829f1cfa1c942c7844109be54fc35040d583ea02fc04d89f51dbe088c1f3810925b255448129585226e0bec2d381f9055a0d0414c8831042d02fe1f383e924de098c15280bf25b2409405d40bf848a4c44422402b817e00ac2d485910b26088cac280cf0fc900ae0d380bf22b227d476f822307d2064402d80bb03da409cabd958503f207c4ac283e900b6055401580bb07ce0994748859501aa3354979821681ab0994ac283e72a4a082c34492e3046a0a9406a420b854a0a541d0821683e30fa402d84c1017507b61f480bf00b602ec76f81a702624564122820103da0f9c1f4869f0b620dd45b3907b163d07b61f4879109ee145c1328afe834f0f9c96c40bf93ea3b7c1f381ed1e3a02fa0c7c2ad05562e2205fc1f5034e07c44fa822307ce0fa408480bb0b5e169cac28021003a013c0c895190e4a07e416a8a0105f60864abb9525041620c434f818f05563a3c05f421987ce0b546f541a783e20f9c4fa822303ea56140fb81f90982082c0d38691274e0d048bb94d8834f0f9c2609585019e55ec81383e92aee13a42398475042a085c66a82190426069a10cd585019e3354a9283e701ab084c05fc0bf01a9085e35081ad1c3a07ea10ac3a1168e0eac1da86a08427005c2e78b1a84170f9c16841fb9b523a3c05f41f58c1e088a0f8c1f101f631148f185ae83e3088c05881f124ba183a0f8c3e9017507b67289559020e5272029d1fd00a507a610e95ce80a70be405c8473029e242c02941dfa8aa4b720e3c005171d066e82980bc829b001408a411b8be629c208bcac70c2501ee5d980e10ec20c5c38a406382724a0a009c5f70e6a066c2a594891f7e1b2436686cf213a1d645c6860d0b9a172c20183f5041647cc00981af078a073c0f4814d23e2160c2c584cb09ba17c43ff88af0f35004e2fb819b0a96180c39a94891f7e1b343678759171a18342e68403041647cc38186c90b96045c2e2909d0786004c8f8850903b6132c22380631d0a10b409895fd0b86077c26e858323ae1ffc2d585f111c21e6a009c5f70336152c301873529123efc36686cf0eb22e3430685cd0806082c8f987030d92172c08b83f507860284051821300f6004c08d81c7029a16cc0ef91d71ba209bc79741df9e0209bc6e5414d8b86053439041c78bee172c36786c90e6a1c7c1ab85c31d0a375440a411b8b1a0d6408d41178786071c05181cf1e62475c78180139c1a413c3ee8013022e0aec1e841c789f2142474580631e5a38420cdd46b038e066c749909d18f9071e0ef819b038e1c0c2fb87350ea239543aa8b8d0d8a17340f686890b1e06ac5ff91bf240907b62fb87350eaa1b140cd81ed0b8a351a0f6c68903bf3a4c0cd87030bee1cd43aa86c51931066e06c81c7033607b474981df246a171463641ed83da1a1c0cdc1ed03361a2406c8e9303bf427463d419b83da071c0ef870307861d4430181f1185a066a0f8c4e70e82484c396858f1c3e1b1c51e41ed838e036400d81ed03e258543608fbe83e342742e58cd083db036409541df8d2e172c0e387030bee1cd43a880d90eaa51ac36081df0c0e23dc668867b1995077e4358cf4839743940e69052838f071c06c81cb1d261a1c63241c7838e1a240e5c0d9171a427400d8bc71a1217344d385c51a0a0e642e58cb4838f172c06c8cae838b00145aa41c3a3b637b20dfc0310056481438941b985fe08bc93040ed92de06e44bf81bf01da25620dfc1b9017a06fc5078980837325fc34f81b8838311cc05c865100b602ea0dcc1c1037225da0e0c1c1000a00ec0c981c3049a4c743238131088e115c2d78974838725fc34d819912f907064b98193038625dc0e0897f0d36055c4be41c3832625cc0df898112fe1a444be854927f219ec4bc41c192e606fc4c0897b287625dc348897d0d8a4af20dfc1bf017a25fc4158cd4837f25fc34f85cb032506ee4f9803a83731a544bf41ad800a0f0205dc0bb0b5d06660cc81ad07ce03c4971841481e30f9c81b83b501e106b60cc81ad206e0f9c34486611d92005c0c98fcb0dfa4d5c9b2896510ca05b20d6c19907ce0ed4980801703260abc344875d0536111c00b92dd25a619044bc898b13b20dfc4ea41a7ab1606920ccc1930d3624f434492e3127624bc1a487390c360d9c4a0800327a624d20c9c199032621da0ccc9a113060664b1889a30d124d144cd4199a5c625720c9c69b1341))) (q (ReplayFast.packedGroup 6 0x496434489b6845708a410380bf126a0934344923b136d08a610380b7000a467401d42218b9601ba103c5cf00dd075603780bf0b9e26e205fd19d016d01be03781d5017e35920eac0b706fa1a3c3468cd08287028c9c5406f816e07546688143040e08841f38c3706960dcc64088f104560b0c2d88229026a04f40378d2708e20ee2115c6971ab656dc00d92d3088e08a609885b1027a16bc6934221816e050c0ea820719a208846ad8d630c3a1a2c00d92d30d864b3438384471d6a132c29f85131a11088611083e7186d08861a590dd06e609140988a6f2736113c6934143816e081c0ea8cd10d2e356c575824d0285081e0ea800516cd075634f9630816f35a405b869f19a502de05b94011ab902de05b85cf137902de0ea80b717c1075680c8d68816f35a40028b690d1207546b08d2925a6111c05b41d59ad21a7c0ea800516d107566698457117629c20dfc6b527b644c20ddc31d01322b048c341ab91ee356a0bfc69f035904965478a8d0d8a2a4a076c4472a0d03a61a593e501ab152c1e48447102a05fc38340afaa7a006a03fc98f00df01fc4dd806f13b602bc4e8861d01aa24a4002803b07ce03b484e8589223e06c44f0896b165a4392057c0af0249035605789dd044201bc4ed893f000a06ea057c005007602bc4e880e901aa24fc071892881d302bc4e8870300de276c03f80e9212a1b040d581a78d864b9400d40d580de276c05789d10c3a01fc4dd800500760f9c0768929036247dc96e8589088e178c3538822815f001406a80af034e06fc1f380d4834f04c40c59578815f01bc4ed807f01d202ba06ac93f00de276c33f9421003502be966822680df069c00d8005015e25fc03789d124760f9c36f406f80de269c06a89dd015e25fc1f38697127e54e40c941a7845601bc06a89dd134e1a2c0ab819281ab1a1400d80af12fe0f9c348893f000a00eca9e89d0815f0354002803b015e437436f85b1000a01fc01d89bb03622e748fb83a713c10356002803b00de269c05789d120a604c400d92d31dce111c2d789ae815f01bc4d3862b040e09141e484470d2227741348697134101be49481a701da01fc4dd8005007601bc05290d720f626bc09892371eb501be0d380ed015e3b44002806f07d502be03f89bb125206c400290e5007501be0d380ed03aa27844948005007620dc1cd92f32736032c057856d00de26bc3f080d50c25081e0028206834f001401d8929045227740d3823f13a1069e11489dd034e26bc31583e7242e24fc12ac245023108ae33f89d08453001401d83e70d22274436f9440834f24a4002803b034e274450b822a834f001401d813d0c85049634889dc80ff08a44f081a7024a01fcb0d89d0824b08a44f0825504b6000c002812484ab095412dc229034e278212ac25512fe01fc4e8862b000a20dc2c788cf04ba2cd493c8a5f04b509763c894f284b708a44f0800500761d1c955896a84ab001401d9393000a00ec8298235800a55e20d3c0030ce501fe11489e10006271c3378929046a08a44f08003138e001401d922d02624e2403f83e7034d08d6002803b046a09549c980ec84ab163c31e8837246a242c17c91ab088e0a44aba4235800a00ec4d789292af2285c11581be8453001401d81d512fe08a44ee823513a224a411fc0e3045508e68b69094846b07544bf83e70452277411a89a70cfe1a5c00d8293032508d611489dd127e001401d89290ea2586c4d7957926b64a0c12284471a1a0f240d542298d2207544bf822904570f9c49f422993a2001401d824d06ea001401d824d2af2163ca2b42278cfe006a110c69113a10756002803b173a24a20a8c2e3283a1ab2092c9c713b60ad40924093969a28340518a9c812332d46688cf5159e3372047c72d068e0dcc098945b0fb62cd2046c08f0126217411f808d0122001443a8485044d023e0498221011e001442c408f8442024c047825b10cd023e11081510126023c0468229104a081409a81d484530884049823f2032216c8ce868910de4d144324221845208fc0468091244a12141104229800a08a411f415184aa2104049883b02a2024c41d808d01221a44242884c82a348944274093812605441158235109240344254235845605448fc88ed23de22c2115c005047e0f9c047808d046a08ac8809555107a21c40ec9019040a00ea115c08f011a20fc90381d882a308e40a8822b07ce229a0a8c22b0006054412e822b07ce47bc448425d84560f9c41f422b84560014880883c845708e4115825d22020fa4442425d800a000c8808114845747bc002822a84ab001441e423984720f9c12a423987ce08e441f83e910e6023c04691ff112e297c0ed425b8d3608fa12ac89122020fa443a423f90aa22fc047808d03b247bc90388f88473023c0489226846b2244115d10110e908a6912869b10f9089e34a88b684431a6c34a88fe803b0074ad6419b833604520b9c173168505060a081148433295c633820d1a1d085e2958b1e842b00d431c82c30d72580435e40ef81de0c0482a882e840f437401d40a5840e0292105cfb71f96107c7a641fb8ab62a7208dca670bee046a027c5af009e02ea0fbd1430c2107b60f685cf12c107b60c985cd176906fe01d81a7a0a603b205fc69f10ed02c60df8e9080570fa476f80bf01624c041f48edf017e02c4015819107d2) (q (ReplayFast.packedGroup 6 0x232048c17302d605cc15b809119ea02e466e800319a204b62c4827681730adc0488cf50c5605cc62f812d10ee236c9d78ac9017203a465a936b03c102e6096887718be4ebc564820d012233d415b817319a24e6c83d8cc30262062c1204091856e05cc1a586a3253e330c1b98131017205d4916809082eb05cc1a5929f19861a8c15b8373026202e465a80030b52235466841739842290c62f812d10ee038c0ba8bbf06de05cc20488d282eb04b443b83e7159205d49f5812d10ee317c9d78cdd06924a7c66180e302b6194412c8cb5088e4fb4503818513ee000c67e424181d232d2096c00516861a440ad8241159209345268a1706ea330c09883710e3a511c2d74071841a0934837860d06ea0dc41ff83fd027604cc38e8719069a109c322875500e204b2120c0c707ce29346108691056e05ae0b58cfc822f34e48ce8d390d3e0adc2e789aa815f03dc149407b8dba15ac8788117068601ea045c6270c4a1da400c4043800a1cfc045826900862df42e386971685010e04580050e7e010c5a6874500363b9c1344043811602bc134800d00061cfc3918e8d29a6010c36e856b0d6e43c42708613147e43e2021c73f0e8a006c002804316fa186c3a38b1910fe1a8c3988b8f0b8e2d0c2b28b310e424b4c1aa835106a6111c22d845114aa006458f851b0fba0f9c04e82bd24022a72021c73f0d2200145988005171e01b434b8a9d16860954021408b811602bc12083c9088e1a5c39f800d0006534c13489170b6d090604586970e7e0914134935b0b6d022e045869d0481022e816873f0e8a006c134800d0e8e022c5fa92d30b923b9c223807f2b362f1a045c269001a000c39f94d30e8a006c05787310e46001416d8e8d287201fca8285730522022a16dc34905b63b9c94f8a8485b74e3c68a4241856e171c13440af8e8e0b7400680030e7e534c3a2801b000a1cc4057870305b62c645be8b3101ae343454e83e704810b6e00d82db05e639bc5fa42f380360b6c9c780030ea20e7c5ef86c328464b4c5e38447104502be39f874705ba09a405782f307ce16c409e92ab10510bce39f87450e8e09a416e80af00360b6c17982b70d062fd49b68a8485e709a439f874705ba02bc34e82f2815f00145be80af171d0bce6ca8c0315a22c1a16ec6910e7e1d1400d82dd1b42188c39f800d0d22000c0028b8f0e8a006ca6987472706300a16ec2f305ba0bdc006873f0e8a006c96684cb08d601b42a68ac885ef1cfc0368b0485bb1cfc1348747000a0bdc4b3869906920b7217bc73f001a000ca69874500361d1c398800305ee0bf45ef9423178d0bf63118e6e85ef1b0c001800505fa2d9a179c73f0e8a006c348800505e6035c17b42fd91662d3217bc0051a1a2cc2179c73f0e8a006c3a3875105e60e7c3618d0d175d0bce00680030e7e534c3a2801b04d20d2496182dda53e2a32134c73f0e8a0bcc348801b1a9609a46a3854d05b909a6179873f0e8e2f4c1348adf0d22352c167800516b648c412286970086330a134c73f000a2d6c00682f30e8e2f4c1a480030d22352ca69874500361c8c9a8806d088e341434b8cc3258609a46a342f3801a000c002873f0e8e1d14398801b29a62d6c5e9938f1a71022e0a980e10d720b0404542eb8d22368216ec69719850b6e30d86231b2109066e98b1e815f2aac34c400d8e7e02bc09b8747001a0b6c167803907ce09041f7906f0b610b6e39f82db0f2e1d1400d92d30e7e0b6c3cb800509521d1c00683490e8a006c398859d247902be39f82db0f2e00142548745015d0b6e39f88a8824f049c08a42c7858e225216cd42f14190b36621824d163d0a4606e83ac830b0f241988703059a343438686c1242a19fc00d86c90d2e10d467e829108c60fb40018184859b010c16c81199a1a1b241134043866218ac16684f9242e343438686c10a4a553c99a811905660b8c02183310d82553c15982e3242a132ca6985c711ce349c93388210bc60c4485942cd86620b34a4985c71a090b3619882cd1a1a1c343609005242a000c93383ed03090b6619882d92926348216cc3c9088e0cc431592171a9e343436092152a9e4cd426582b31ad2479c171950703a22a4a16ace5d06e905f60be8374847b1ce411e4045877a011212fc25f0e0d0a869d293130a620fec1a48421084648c482f80f303ce0a82169c0f70a460a62167cc7325c60b3a168c7330d92186c91d882f0cb10b3e5d182d518d60b3c1f38ab5000a2b4459142cf98e60b4c63682d118e20b6463a919d059d0b6668c936485ab1a5463942d38d1231ca168c69b18e50b3e34f8984859b119c059416d81ea0afa046c08d02d9017e046805e85930234afe42c5811a20ca038c08d00e10afe04690a6857702347064011811a0042096c08d0259019e04680668573023487a42b5811a42a2154c08d21190a8e046925085430234999429b811a1db2061c08d01850a6604687988033023400c4297811a1dba14ac08d21250a4e046908a8523108462f428d949e04d482983e718450a0623a895a84f735ac37b86eb0a6e124c7674277836223148fb426fa7d60352136c6b30c5e16a2131cbeb0b962efa130d5b9003507f60fe930084b71d4434d8206847f081c63c422b8d2a26d2114c6891aa5081e05b919d03aa081c114822b05ae08fc11089b2847f01bc24f8199134a) (ReplayFast.packedGroup 6 0xa1c4188abb2bb900be01a802f0ced085626985352809081e29882be83ab0d9c04841858d8a1a6206cc005007502feaea8644816f11540c9406f8b8e0242032c6c10d920982009c1d50442036405f8d6500ca2f7c009808d04b201ba009c0bf040e004c6ad9557030a02fc0098d5b00ca2f7c1108d6511e203640ea8207000a023405b821507d6233411f867708f2053c1359580847f00d416593c88027061405f806517be08846b28a6f01b207540718aeb00263424046815700dd004e05f806517be004c39e8185040e23c4902824113ca02dc9af92ae830b036405f806517be0d245378d63253e349c0c28d5b0e7a4aac2be946e830b081c05f822114de03640328bdf06924a7c6938d631aca07540298d09011a4aac03781310b5216bc2c18447223e50d435292bc80cb02fc0ea823f14de0364110825b173a30dc6b28d0904be356c13c8d6307ce2bac1988065030909e605f81d5047e29bc06c8221173a30dc6b286c507ce343457542738a92024212fc0bf03aa08fc53780d904422e7461b825f1ac9096e11f8221017e35944788a6f01b20754103825b05f24814aab803106ca0a0c6ad80e30e6a2bac3f2961907ce358c61b83f52471096e11f8221017e359453780d903aa2e7461b825b1ab6097e07182c684b71a5c0488259817e09e211fc0b70e8e004c05f88f1140102fe10380bf03aa081c80c8221047e2f7450d80d90d2a2f6434480e317b62a84a4a83e7172d08fe10380d904420d2411f8a6d253e349495581311d7216a211fc1d5047e023406c423f817e081a06cc005040e2d9c80c8b1101b20886009869b0d0a006c3488d5b0d3a0884048422b8d160242110d259274e34220eac005164a07546404207840e01fc1158207044226e434d807e84430014103803b130e08fc4af807f04b6088211fc20725c601fa11dc4570121088604680b6842b08541364207840e173c16d4207840e173c0488a5d0025081e0028b670b9e01bc6408a6f026a0814a6a8c37058e4b9c68441d58d1231ec457869b0d2a4b8c63f823f18f22e94568825882371f0c0ee40d9964a2d9434a868916c22d8c9a2820680e30af4150401380e21a6c00940719902355c00986911ab601c461b82c7000a510c5b34071800a2d9c5378b9d0441004e03880d90026359461a8c7f14da0834a6a81d48027046c009828d1901004e038811b01b2302c0098a3082370364038825f145209cc3a88a6f0476105450d83f50ea2046c4a88fd1077e248a11dc07101b2097c5378a2904e60fd43a8811b05321a7c7e88091047653242a8931484e701c406c825f14de02dc03880d905a2097e12f8221041a0a4410694d50d2a30ca12fc20d04e6081c21182db0aa2097a139c20d04e60a46a6a8c3684e7083405b806f0aa230dc94782290e8e2f7a114c20d073a108a06cc07118ee02f406c8d511aae355410394950451036634a8d5680e3036414882b701b20a440388d5518ee001408a808d040d0366139807101b20a42146c2070519036600280d905a62c9206cc2d318fe4aac09a89870d12467463d80d9016d0b4e83783ed07f64c0405b407184e601c45d28bd705a62f72148c2731aca0a4464042d3a75e0f9c55042c787ce2baa148cd57041a0f9c4108aea84e729bc0388a6d04e6081c1634273800a280c50d808d146101c614880b700e209cc5378a3105a60f9c4f88857183a29aa169c3ed04e628c403883e724ce27c2139c07105220b7413983e7156d09ce038827305220b741f38ae284e70a4403882dd04e60f9c575863d05a509ce10680b707ce2bac572874308460fb41da88571f862b9c139873306f10b7605b800505ba04549d78b2485bb0b74a21828d275e30749ff8d5085bb32049d78d5680e30f9c5748d551aca0a4412a867511de29b40028b651aaa31fc05b849f00e21a4c6ac42db8d3e0242148c751052207546b242918522355c12d82b78d2a3542148c2b705210b4e34a8ae485a3096c163c69514d10ade3a8806f0aa210241f382b7041a29bc4f8906b06621b0438542b790424c045754299876a29ba148cc8104b60a3634a8c7884f3171c6934269a4b2064a12ac5cb01210906902863900620084a8281e9075a054c16380e083c312b404841938d3a02420b9c109158105ae6278c4d0d8a312a063c0c70da21b0c6cb415b9b0e344c6c440c78b32363a048c00502e605ac62c816b148e02440c9816b018e056ca218ac507ce2e7460d4091812205ac34a8689056e33c20c9c16b02e62cf20b5c16b048209540f08005168a02441469019032509560b58241178231840f08005168a0f9c5278c23161a05d60e5928e82d705d40b588770d921ccc0f080050eae0f9c421417582d605d443b86c90e66078416b923b27f21d5c3aa824b03e6307c3848069061a0964169808d212e09e20f0c0c702b6090413481e12a7a2b2a0f0c15b05222184134825501220af434d887703c21b24384936514aa0ccc16883ff212e0a6215ec7330c3639bc90d85bf26250a460ad953d04d309540028241168a2a54048869b183a21da12cc6c90e661d5c383875503e6307c384830d0551095655980c702b60014a9e8b20848358c404841e18c361b2439986570a5a4c7a0bac0c702b505ce344809082d71a6c04840c78d2a024205cd049199a18c45b74091818e0244526408da68a))))) (q (q (q (ReplayFast.packedGroup 6 0x882141c69104fb510c0474267a6ca089a130c3e71895097e12f8ca081f3115407c425f84be0984204826720fe006c348808f0f161b04b0e819284cf098412f84090f161b046d083e71a1a2c12130cbff04ce35f413083e704bd09860028699160a09e41308b0484f30d24a1e808e84cf2ffc13c808f000a1a6412f8ad104cd09e612f86911b42096c133c3e71609098654693af05d5097e12f8d7d151a000c0098c4b0362001434c834b2aaa0f345968bfe84bf097c546820d18964a3c5ff425f944e2a320c2cb07160a1b14585415b972206145c740b388ca02ca063c0c702b509662859222843f163c009421786c61cba0e9cc53002505b62fe816c838748a400941ab8a2e0e9428941998e46099a0b7c5e90025058e78e801281870cb4aa240ad852e1f62047cc9502e2030c10080ad011e34e454281c31546097a061ca85011e34e409e821702dd023e04780ad838606640c9408f815a36640478bf507f6316a047c0ad01864cec0d58a8515fa06ec4e883b3011e058c68a80a31cf1070e0568d99150a030c0d58afd037627440b78d95011a499c5fa83ed06c6070a047c0ad1b322a1406181ab15fa06ec4e8816f120a023c9d38d95011a499c5fa83ed038727b499d931f003506ee1028135120506ae1f3816f838602b6056807f000a2df45428135037602b403f800516fa2a1409a8c95040a085a056c21f192a02b462181ab07da0fbc0b7874717e906ae5428d6f20de32520b7ca8504b2087c6b7800503a602b462181ab16fa1fb40b740ad843e35bc0568d950b96064a056c1d31a2a087c6b7854b015a2a1412c8c951f3e004c916813107ce2a1c9c442598f2e087e5428259043d097e45d869d09dd087e0028b7d043e310c69c813d25564f745fa425984b22bf40028b7d192a241412d8d95071e2fd41f592ab026228ba12dd207104109660018013150a325448283e7188606c412c8d912aaa3c3c1cd8bf484b32a1400180130b12074c9358d1483a7325454281d30086087c62183e715fa09646ca88c324cd096612c8a8503a6087c6218043120a27f20e9c25903a6310c5428003002606c464a8611040255542118b2d17e9074e12c80032a0a19a44829205150a00145be8c9507ce0da49d38afd1b2a0cc49338ef907da2fd41f192ab084e0acc0e982e284b335bc3cb823f803e0952110caa72711087e0028b7d273634e2061cd99150a070c10f8201040a27441f38afd018634e42e380910d3a1a2c6ca817f983a006a061c3e715fa030c0bf890b088e2a1403c8d151c5a185a0bfc00516fa05fc4828373068e163c8d5922d02924aac5fa95eb00360f9c57e8c1d1b29087e0b881c3150a05fc10bc1dd154e0f9c57e40c387862a144808d6f015a085c1ff83fd000a2df42fb87350bb618343aa87970a4a109c91695e101ee04c40618daf267d085e6b7906f1509070e6cc8c43150a00145ce8b7c8357365468a81ab22da00145be8815088e56f491441bba0a6310a0ccc5cb1add05fe5428131027a48b469c4171800a2df20b7cc4320a604c491681710be6004a078c5a510c503967ed8fd70bba3c8a043c087233a40dc07881bb0d3e024434d82ab01ca05bc2e7893c82df05fc0b78199012a33520ddd42d1d3605fc0a980e58d3e03920ccc1c3033206ec6f082df1b6506ee0dd82df094636d20ddc4a31bc5066625884ab1efe0b7c741417f855e40da0b7c2a5206d054e5c584c9012103963449634810f40dc1da83bf0e7e18443b980871c35029600283ea810f184481b817f000a1a24a3a8773043e042415282af0122211c34d8695010e0f9c2e7803b014a273c126893c814b40dc0bf800500761a54052824d287e2622052c1991271021e308903702fe1a24a3a8773043e042415282af0122211c2e7903702fe024400286890d361a5401d83e7014a093404340a5927224ec92c8932811324e40cc893c810f2624a1f89ce80b72494969892680ab000c0094051a1ca02f200fc69f000a007a01fc115141a23dc58f401f807e48d400f8051141a2cc458f8b19042e5552028c03f246e04c400f92332b7a48da027cb910696313a01fca5d246a00fc009801f08d22ff40279237029e169c1f3858308860a22027c1ad014a088c7a8403f807e001400f923702621a5c57c8b7c807f48d4234923705f20f9c1108469007e169c392807f0e520be491b814f029237741d7808702a610343b1403f800a05ec272868b07ce006c002863d003e00fc2e68af315a2045201fc0ab24762fd200fc259000a11a404484e500a21a7c12c8469011248dc02a80a50446007c5fe85a725e605ba00fc00508d2013c234859b093e376c11f8f5d007e13e428c8e610fee4be400f8f6280ab001412c8089246e222427484692a421a7c1c1849f0c9e18c43a488c70516495c1478a5d17fa016c02a80a50446376c79e8f371cc2039413e408988d2548404483b3246e0bd40a792050b4e0be4043828304ae327464f908705123a64270915303761ae212cc4692a42096404483b3121648dc0a78149240a169c17c8087277e2d1c1418729210e0bb43f282b084b311a42d78005246a11a427493bf047f015405d4221810e421c9df416f8b1e1644002816f08d20eec02a93be810f11a4043868b088905be3948725000a05bc236958682df1ca4234863b000a0eec02a816f01be) (q (ReplayFast.packedGroup 6 0x129404842a989560242150c4b101210a4e2258090850b175404842758aa20242134c4a30121099e259809084c7173c048425f891a024212ec5d1012107262ed81c8802717ac00942398bda004a115c5ef002508662738012841f13ac009420389da004a0dfc597002506f629d81be81e3000c48f402380460972069c08701a500960018024805f10dc0784023804600ba08bc1171a75002e06d800a835737741d74193841a55320abc3e717222cc458f8157022a06ac1fa90ec82af2c7c0ab8b8f04c62e440c98b3107ea023c9e08013037a2d3415b81570d0a2e3a0c9c157171e2cc45c88b1f04c6023c029861d04be004c0c994d504022a8c1078b4d25622d6a0c9cb9102ae064c36a86d316620fd416b887f022a5354210821104060a4a0d5c7351721064e59882191721055e131808f17221c0c134815700a6056c0c9801b25a606ac11c95d68327064c11541aba12a132c96e85d327f5064e5c8870302ae056c131808f00a6425426592bd25ba4fec2e98b4c82af2e441318269011e064c31882750122055c5a6826707ce139c99c8707163e14fcadd85810a2e06ac58c8059050909d634581939722098c04782d710fe006c399861b0d924fe432c931f210a064c384426984ea004c5c882a100a609a4364801b23be132c9c642a19722227c00942758d8209a600993fd1721099e3818b910d821b240ad96150035064e18681f303260aa2131c3e7163e2e443488b8f16620fd4133425f9722299459842198e6a064c3ab42178c521d2410b41f1822a095400f84a883270fd41f38b1e831f0a2c34581f082e7404c4fc41718282570c08a40f98d2e023a03cc24d1a1a1b04adc82b3200d01260028b90808b477c00d400d93f2083455c400382e600340248079031e011407c8003032503e634d869102e10116002869b1699000e0028003031e04540b9800d009201e402280f90d36024a0c7c691008a05cc006804900f21a6c047818f04d22b4c5688bc6831f1a1434d801a80931a6c348818f088e023c0d6804902e600344f5872304bd063e0248173001a08643af8723031e097e1ea954a843300140b9800d0dba00a436086dd0e1e014c001804907da004c3488513011e224c10c425988aa0242024c045000a000c87c93010d2201220c7c691008a0014001804980a6023c944869d01220124047824d0b962bca0b9c045000a4f741f54045808a05cc4f54045808a05ce3a38172808b01140b9c3e700190116348869b011e1a1400d80730d22063c34d808f02e6011438786c1167e4252022c18f0d221a6c0478173251209141a08044831f1a4434d808f0d0a006c9698447279a1a140c7869d0dda054a0c7c69b02e61a140c784bf0dd9063e7968691011e4a2412281930d0a006c0c782fb0e2a0acc360946082e71a6c02940498b960452006c69b014a0124029800306824a2c34e817313d61c94391800d04b2169a0b9c0030af21c4420990f88253242c009406788ae064a024c12904be1a44047817306960124a1e8aa88093097c0b98691011e04a4342801b0c46000c381827900922ae4579873b06960a8473790dd2b624a3c13a825104220e2480885bd00ce1f8a0b9c005025205ca12fc129000a2c7c55889f304bd04a60c9868502521a44047801b093e001400182c704c6023c342801b000a188c1a8868305a22d6c96992c3088e160c2d342d18d0a006c3119383011e1a1400d85b10006160c311868305a244ac01c42d18c46235c89582ce858f188c58f8b9f25be4b4c73793f1185d0a86558834b155201241c3417396322c7c54e934f166101ee9c38a9c80a3014408a4003a74e000c0438691011e0a840028b4d15a601ec9538c2880f7021c150800315a600145a68691011e2b449ee8bc68007021c00181730c21000e04386e30036000c9d382a1000a2d3403d805300264f6c5e38589265901ee15080030026021c348808f000a01ec5a683930b122f1c4f580870e8a02069c2801a80f71b742b5807b0e461adca7d84e10102184c0fc876480f74a5c8db807a857b1a14048925900350ade134801a8543021c342869d00361a440478299a4b20242148cf0b00350a3e5a6824d15a5097e348808e844b00e4167906f14c5086610c842318cd06b696e805282e70d041f38173044a10540d69491033e1c942d48042844b08941f3817307220ecc8e080c514025322112c17307ce088c1d98dc682e71a440fc825f07ce05cc0479001044a106407d81012516014c944824505f6397c158425f82e607e483b417384be05cc1f381f9279e1c54192810103f21b94153836082e7097c2b1856b02e60a9c79682fa84bf1a4404781f907ce183c2b885630aea15ac0b9809123820fa43878ee10642097c763844708f6478c96c82fb1c4e0914130d26900a5097e358957b2c1a199c32f95230b4e565440e91930351014e029800504bd014e6508b05051e36845468053011e038c44640538d2e014c68e8b0519420a3c6d081c18662524c0484053951a0014130828f1b422c14650869901c6023c02981c0851f2c1400282830d310a36342801a84c300141468b0504bf097c6508a8d1b461a645ce8260851b351c12f8ca1151a001434c8a17011e1a4433f8da1218a2084a1382010a7e4ebc30a8d7c840f1cd421084230eb217243ab80f3065a079c1034221841a) (ReplayFast.packedGroup 6 0x21ec16e8eac87331b041cc839b81da0d24001837302620e6c4368312873704c42d7844715a24b440478343243e09ca1ccc0ed0006347c56982dd18cd0c4e2d4872514010c2e0a5831b1e310b361858c2901da2ac40028003189a28ac18983990d2e0b3485a833118210e6613992d10a0a111c12c84cb09a2023c029919107924ddc90a430b81da000c02a8c4d156202f451593af182109961068a2a825348c455440ed81da0f9c614800300a60c2c05e8c4d0a960994029830b017a014c33f808f159e4b742238459025230ba185c003189a015426892cd00361d1433f89ef011d09961c5801a8327000c185418185e6134417b41718a963e7c1794147800a05c2090c37f153103b61f381211852000c6268c1101da02f42f98193145503b607680031852001458f88a5189a16c4132808f0c564da40c6802304e6051c9558b9f06b2095c3594147826204d40c0807f088e09b428182c3028d09966148265026216bc22394fd02c909960028b1f114a4aac5cf874725e60e6c46383730196006c1a392d3087e111c2b0825881db30a40028b1f024230bc2c3835b01da2b7404741218006015409083e704ca313461480d50179048604783e700aa02f40908399118e006a1ccc36d0b8a30ba1b6c21f021d048604783e70242006c1b68c2f000a2c7c10f8b9f25a6111ca2f85ac86db01542e280bc8243023c1f38c2900aa02f40018c4d0dd21d14318960913ca132c0908c2f08b22052090c005043e1cbc1b681210b510e5e6ec82c71bad08568248513042a15da1cac00502ad0e461c88a8e87270dd49fb88aa87232a4c510808d14710e3e1b792ab275e3ab21c4d3f900350e1e1e4808e86ff341409e8a5686fb0acc4554379960e09d45794169994a0cc4585415f800a2c645c893131661047e08f8e2902d2057a1a9c00506a50d0e68f813106de244c19d80230b5216bc2c187290b26087c223847927da134402982770686313205fcb071a3e028c1b7891326b60dd49188d4b02621b5c60185a90b5e0ecc2c98591088e4b1c73180bf26c6023a1b5c36b011e510c583436b951e347c58380a3119a0dac157869708c615dc6db82a125a1050e0a18d4a86d7347c051869708c615dc73b436987ce0d9e5478ca31b4a2e7462642e396622a745c782e31a190d960148b3086c327e45058ade829703541228f1902960b9218cca2117d6030418c938886bf17cc0c9435b945604f461740ed86ea09141f383c901da30ba1acc7471e9103a653d8a5701d22a3a1abc0390a96352a1aac8a31b490d4ea2c8b8e86a32c641fd8b30868b02dc05f4343806e0b2c44a86bd004f14ec013433f82fe2e3a19cc00516610cde0028a9c866b1b0436484cb00890cbe8068c8a865b17cc5f5432b8c62360417b84cb0d6e58243608fbf1b490c8e90a80528643010c3b0431b89a2014a18ccaa901462f1a18bcadd01f10c5651084f3173d0c4e55880a318510c469558a2086174aac6014307972204f45494305971e09cc5a642ffa1be347a17ecb91026a2a4a16fce771f720b7c7b942fb843e167a17bd00d1b010a3e17b8503051d0bde05f8b4d153a4b4450642f5a8f64afc2bf42f3843e16a2175c109105a058a114c5fb0be636120dec00501ae056e12c864081af2d34a218ad2813b2e4439a93c104521d5a039c21f02dd00a606b9207005202745c74029807e00a40498b4d153a283443f80030d222e44047807303b2077421181af02260fb40f583f507f60ff458f8b190d02109c159832f05ca1a74023824904b24fb426592a3047101ce01f80d70d22023c0148093169a080452482590f521422014c0d7005206bc0ad8b8f00062a8c5c8820100e62c641fd93a5084a1b0419490f080e7000c55182010d22023c5c8856b0846109ca6a83ed06522c7c34090f10d0a006c0de80730a25056e06b803f153a056c16e82e38d8251243b2415b807e2a7419887030052035c5068b9105ba056c03282b305c6073c41042dda84e14fc901882084532e445c786c102b61b2400d821923bd00a606b8029171e481c04ec03f10422a72014c0d7007e28340018aa30ad62e4410081d9013a145c26583eb0bca00a206bca0d022a035c58f822905d64cfc09882f3038e000c5c882dd0bea4a442f0839516b50b7601482dd02dd00a610c802885e70454506803f275e2a72175ca0d022a00fc54e91e1169908a60d782eb007e2a745068115041a08a44108b8e845328341068003172240fc348869d0d0a023c0f08165a5a6006a06bca0d022a083401f8a9d01ae53545c840d7822a083400181f1171e2d34a94833111920f1c8f0403f941a0b5c1f38157163e2cc406b8165007e0b7411482ed835e004a114cb3102ae000c5c7800b169a28341f38b1f05ae035c0b281150a96555458c874704510596351805529fa06c400d955516321d1c9ed875f07da1b041e683cf02ca1c7438c865881af28340058b4d0d32035c17683e7216e2c7a176c15700062e3c0058b4d00aa045433f808f05ba05bc2658815088e169caeb40d78d32055c0018b8f00162d3400d80d7116601543fa81148017002c0f842eb80260b7610f84a8807f0f9c01f400b82ae0f9c58f8a0d110601540d88b312aaa2c643a393db25e6002c1f6855d14450246243809085b7122404842d389420242168c54501210b1e2538090856f))) (q (ReplayFast.packedGroup 6 0xb3c6868ade814300fc02980a11a9e0b3c9d5812d07ce2b7c19894270a7e04741ab412d985e0014056c2cf14c62e745ad40a180a604b4362813f014222845158005163e4a7c1ad935b1176578438f834d015a22ac025844d052e1c2c3ec81b8814304b4029912f0286014c09686c5274a04fc1ff83fd000a00a41f38147035e161405085c5284e153c2a18821015a04f409c8851057d02b62d183730e3a0ba2050c86913f215a48ff83750b465784ad188ab0142493422680ac828f0fb401f83e7028e15a4554837d0d01051e1f6833102a20acc34083e307220d1c94f41438b0a53fc0028ead062d04fe096812f14724e6c19c412f80a60fd4897412d80a63294549812d189e22b4585939b072904b665283e716160cc405188c9056604b4602936d07ca2e42096c36324ce0fb41f283e327d22e4207ac119011d039e33f86970036295480980f504ea0b4415f40a783ca0dd417082e7027e0c2407380a7080e1fa43c24081800a0b8a033c05307de48c480892ab0186499c02382b3221256dc040403f807e001400180671a9e2d6c0978adf07ce04b2097c067000a04ba033c69d00dd00fe01f8c11000a2cc4167939b147100fe0028b31007e0f9c3488ab92662023a01fc03f00ce0b3a01fc067007e001456f812f85062d6a01fc00500060f9c01f80671a9e04b66178b9d14c5019e3488067011d04a613280bc81670b0419340378c564dac10c86bd016600dc0df816e823f43741ad83748167119417880b281d3570c0cd40a580fe521c2e4823520a630bc1f38adf06ea093407c4013823e004a03dc143014a04bc03d812d0be6289402988f70c06000c074808f14720294094812f0a96001403d83c3025a3e7c10890ff036606d480684cf099a23dc42882d921ba030c023824b0569050e09680a5025204bc2a58005166217cc306820d141904b6096821f0286132c0b74143825a02940978129043e169c2238814825f029412a807b000a2d3409680a50d2e04bc223834b14ae0dcc09888f7038504be047807b014a319c0978bc725a6006c46381ac825f235c52b412d814a180c096812e82830f24029412d814a180c0218129025a222c112412d814a04b403d860327360d72096c00509160292094c0a50c06000c5098129000a000c5c7807b06960bec1b94129814a180c0028003171e01ec68f82f711ee134402985b106d5049e1f983c7064102960528003000a360403d8b8f1226414c0988313067502960528053024e04a4047812d00aa134484a86c1034d04b60028b4d11be04b403d412980f6001409488df169a04b6829813106260dfa094c053044e508c02a41279a1e02940298003024e4b74ab2812b04b1049e047867f00361b0c34b8128824304544f98af2814b048403d8005022a414c05282fb2b85029603d8005024204541a580a5024e006c39c8589247a023c13b85b08253118c383412780f6322c37496092b720e04159927f20220a2c5f54121a9fa0294002803f0036029402a807b069616c4096808f153e0152076c69704e5029603d83c3014901ee00180ed059a073402a807b1b022bcc645833102824f449cf407b8632073402a80ed00060b7403d8b07151e0e64651817d02860dac098818100a503563a38409258203c203dc2cd024e035400d92c100f6014c0b8812080f7049c16680d500364b0407681cd06320b74002807a81ab0c642a580d50716014a06ac1cd00aa03b416e8003179e1fd43608147011e18ac06a95e7242a091413584cb04060c2c9b18331037e0d640944147aa7a0db41b04127828e01fc00280ed039a01540a5811515e629ec645812711f5052e0a385cd00fd051e0b9800501da073402a800307660c640a082dd06d601ee03d82fb111e21ec137827880f70c4403d83752556052c0554141839a0154002814105f6051a0b9c005059a073402a8053048e4f740b882fb028105c618c81cd00aa000c16e8171032604c40c0417181da0b7418c8173001a2aa4955813102e105ce0e682dd02e62ebc17d92aa82e70c642a580ed275e05ca18cc1cd00aa03b40018d1f15a6343c1bd8a568617328c51c8c8b18ce3c6455c4247839a015409083b30ce5048600280ed039a01540a382dd0242091c18c8bae848f001416e80ed00064aac19d887b1d5a152c1c78172839b001412381cd1419091e12381cd01da27e452b830b00a60c6c00d953d011e28e434b81c086371ba451c926707da50aa185c4d1259a28e400d90c924cd091e0e68003151d073616693dd0399073e07180f8839b03b400182470c060b740e7831b0692073455c835f15a507361988c6706163e7c87f808f039a4c721a4c60306921e0218dc0ed0006347c1b5831b05ed0d262a5833118cd073e30180ed00060e640e7854b06f61e020e7c60307320d247cf81cf21fd0e660018ca325fe109a1a4c0ed05ba1c2c360834915a60dee9d78c668693141426584d100a648547cf808f06f6003216ec00506c9091e002824706c9096e0028028848f03b4001824715522ebc601825b17d5091e00280ed00060b746c08d0f19162bcc47a814124ce0cc491883f90b1204ec09983f7084e091c0e6820906434a8c2f142dd85ba237c09092ab02620c4a16ec39b05ba0014076834900060c841f68373067621ec9338eac85bb0014076834900061b041cc83730676) (q (ReplayFast.packedGroup 6 0x187c0758ab916162c1c4fc83fd07fe039a075c08f25a6006c323800b288600fc0028b9106a22cc4440818e80c3030403040e984be0a32033c00517222cc41fa8b1e80c3003c0478061160e510c0e34061811e006400f800f00c20a4c005806b00ce2ae458589f907fa0ffc16d80e781020cda033c00b011e019c9fc93fb0e0e510c00d80530d821d4c0c7815e80cf002c8098ca480c3023c96e80530c82191c01f800b0e1a05a438d87070ea6010c26585df0431003e00583e70032007c0358067001e28ac16d800500c2055a007c06700160064047800502ae16c427981d3001e014a060c6850032007c12f801a817b072c21140678016006400f806b000a055c03380bd194a051454982db01221a1402bc3f107e6002c047808100ad02f6033800b003200140ab83f51472414c045d09d05f5019e0058019003e0f9c002815700d6023c6088c4f14560ff412f82db01220ffc00d806700a6020462683a32b3a02f45bc81d28103510412582510296578415a406780160f9c12f801b189e023c96e82d30d0a4fec626406180160f9c62782d72782002c62780190e6a304404781d300e6014c265928923d61d642108423049617fc43c402f82c60062005c003003201ec00f800b0d41003e10f8f6a801700bc00c807b003e023c045800b0f5a0204029800f03d20be403089f310d9003e002808f0242006411f807a8017023c045800f00f6006400f800b2011003e03d8019003e07a417c800f00a601849d1952080c338aca8287450de618cc07084012855003e8cf8240801701ec002800b005e006400f8003001e1a8cb0486e9099608640c7858901aa177c19580670659003e03d80030032007c949808f000a002c045802f00a6003c30e824501aa414c06081310c82111c03085ad042a208c4ad87290d823e8a06ac2550179030600c800b20a604c46c08a8f11ee0bca045c08b003102060018080805f0064017808b80fe01ec020c01f04c500be1f3808f005e00643a28123003500be00c80c1043e164c394800300f6007c0178ddd0482481401082cb03561af436084cb065e0bdc686808a805f0064047805303be0064060807b003e053c0178591043e0a241298040818301ec00c808f0b520be42d391ab0292111c0d6801900f6007c00180c1233e1a82060cb3510a502b612a8d808153132c053c04300a50296810805281430954687409f843e515a045c3790e0d01965838d1f01462a3a02ac44702c9012e2c885a68027087c00940458bee2bca021c6c10d92011201fc00528e500de00d90c52109006601f8019038e00dc16b803f00324d9c8299046806f00fc00c8d4b038e03e401f8019160e2a3c50b8d4a803300dc0218ab905ba28e416780191176285c9ad84470c6e023a021c2dd06de00dc7569053207100de16e804b006e0f9c08f40378096010c01b82dd00aa4d6c549405580960b7401b801926b60dd442889f90272208480385c50662499c0f282b305ce0ff416a8065013e0afc2a194268097010c01b82dd06de09140258055011e093458580eb00de18fc1bb812a80ab006416e803700860914025836f0792111c94180eb02320c1a025c5b105ba0f9c00c8037009604f494f939b25061c7c614844715ba0e1a025c2dd006e04f400c92830096111c1e4808f08a608ea025c3e706de171407440438086214416e80a502f601ec27c8751006e012c4fc833124ce20840f28055049a039c0474055a1ba48c4053404b8b62010e00c807b09f20b7401b836f027a22ec829844706ea4a7c122804b069e0d340a583c9011e038c11d845100860f9c45082970f1202a49c4812c8087047409b4037806e015404583e715be010c2108f811a19022e01b82dd14c6353c1f38adf01c603d202ac03706620f9c56f403785ba0dbc5318c2f20a600dc06083ef02e900de16e8a6306de30bc0568d4f01420cc456f801904ae0e0c03d804320a604ec09990dd069623ac47388c700361ce404585890b16015401b808f044a0fb415c8edd183d022e390923d0115028621095b107da4f6c5e9401980320284002802900a6035430e808f0c46089a06ac01900a60284021812514c6035401c8225041a4ebc1f6842715be0ca476e83e70d5630bc08f82b3078e040a06ac12514c6006405280550b12447c5e980d5185e2cb427940d581aa0062092c585024a04f488f888f027e28ac11e801b0d1601ba09fc019014a03561d980d4824b0064092835d023a01ba092c019000a168c223807b0b8a01bc092812d88a603a2092c019014201bc2e2811d039e0f9c579411d94ba01ea050c2cf008623042e28a011915006602980a1023a0064633800514722cc4652813f01f303e40374019823a049412d8053025a051c3628018828f4e6c6274019827a0dd40a383f507fa228494f88bb2bc2568c455871d00961aa42168771003242bc3ee924d0e3247fc924875482970ccc1048426828f1d5c38c929e825b014c5498a2b07ea512c0c393d5035e132c11c4125823a00fc1f3812d152621444fc81250b8a509c10385c90e6a20841ff83fd02da1d52096c005023a014c01f83e7014204b417f8ad3169a04f41c9412d800a0f9c08e8053025a023c014813f0287038c585413f9176111c36293fd212a132c11c81af0f9247fa096c11d0d2e01ba08ec0531a9e00fc9d5812d07ce) (ReplayFast.packedGroup 6 0x23c00c821f007e0f9c002825501d6045201fc0050082006410f808f007e2c7ca2c8ab0807f010400c821f0b4e111c00f8029005e023c96986410c8e006c38b80490d0a0fd43ac8463007e404c0224041801600140ab802f003e023c020868500360a646908a57173a30a2020c029003e023c00c84630142096428184cb00e500a60058019005201540338079008201de10f800e8083002c01780550b1201dc00f80410b62014c03c83f50362406c6904079803e010404780530c3a00a40ad8c288083006402080770b6200a402a809100163a3c1c183ed0e0600bc00683410d0a120c24d807900fe0ecc03e820a812300bc005891907ea229203ec21d04360d040d180e1050e02ca03cc2d702f608140158f4d1e8a0a9414e82af1e6a3cec0778dd680ef00a4005805500ce0104047807d049a1a14048405598b600ba014c005005e00a413e83e7003e010404782bd15a5010602083e7000a007c005808f003201845858b0715a62a744fc805504e6096409881bd0a120bcc38d81d1283d018600f802f011e02bc030809c80ab007c0478ad304b248aa020c005008200bc047807700aa02fc1fa8061017a27e203bc02f003e2a741829013171d015600f808f156230a412c93308083002c0ab800b003e00bc04780190b62578402089151a42313c6d2825921ba02f400782730186052c125825107e6087c9518502808300bc00f808f173a30a4626825925ba09cc0298707066a140a017c00b00f2023c05b8ab8803f010400583e700aa01dc00f8a9307ea28aa00fc00b07ce01dc02a801901c600bc00f80e71b0a23dc62740e787ea035203bc01901c6007c804405580160f9c01780e300aa108c03b8a65025100be0028019005e0f9c073821f01c6007c047825501d70064a2c8af281cf038c0f840c184aa0452017c0e30182002c00c802f003e038c12a8d84805f038c00c801f01aa0064071801f005e0fd4804402f805e06bc87240e381c603ac07340e381c60102075c00b274e01041f3805706cd029e747831480af002c1f3805505ae03a42d8814b0b12015c2ef92e90996313c44f80a727f9015e0f9808f0016510412585890bf217ec48a8c4f03624ed41f880570bc6135471a40e980160f9c02a85b1017a4f0462740e78082002c00c800502ae4e9c1f3808f043e074c039805309964254007816a80ab002c51c8ca5213a3042020c00506ca09f400c8041153a21b490280310042002c58580190e6a21b455c89f905f20034047807115522e7455880550e52087c2fd93c120e24ff41f685830b8606bc360883902c206ac776883080ab006404785a7237e0152020c07f00820062071c00b07290306002800b17222cc458f8e93022902fe02490dc81230244047409f84e61c1a048d23b0035022e39a87590bf6058a040c34b0032022c1b9400d801a1a74074400d801600341f3808f013e00140ab85b10122313c62680710e6a2e7c040875726ca1b040b5818f00350206047814b2bc200641fe83ff010202fc03f8205026a0dd4ad181d704a237540d7938d02c502fe145864f07660004345823305b60a52048c08f001601ac5ce8da5018602f41f980810d160b6c0488056813f002c03cc3e7003228e46528c11213a087c1ca800fac460062006c00f011e01e4006809f015e02de0029443166102be002808f015e510c50640af811e02bc03f80b70182093407180be81830fd41f68351163e44ec19f40b78016023c6d28143172102be102882103762e3a04fc00b001a01e41f6808f00322ae403e8b0b160e27e41fe83ff07f62aa41b1814b000a2a74af08081051627b41d5807f03f617341ba95a315e609446ea827f271a0bca040c06b003612442478080801b01e4007808f0182027c55c83fd07fe00144fc8ad315721c0c54e95e1068a092c12880b7015e109c100800d04122bcc6ea87a90a0502be569806b015e142414785271bdd02be0358521015d027e0608079001e023c00c80e714ae0014506824d013e0dc4998938d0bf63fec1a7834d09fe51143d8848481cf039c007808f000a035a073c08f016e1c0c03c806b011e039c968852100be232415992dd25a60a4402940e780f2023c051806b25a24fb4290842f03b207740f5811301ce093c124824d052e03ac213833881d70c0c07b879481cf4b4417290b50c8a49a407b862121b10306007800b01ce023a03cc00f0016023c03c80c101cf34845498b0b009202dc073404980162c2c024808e81cf023c13080e7234e006a073d59d09964fb2060c079001e0304047801901ce28e463393c1014602dc03984cb0a0d039e04780192782087ca2c825a81832ae44fc842320de08043088af280f3003c047801900f202740308ab910da2c1c39a93c126ca1d6410f801b000a170454e8073243646ac101838d1551018600c80c127820182060c01924ce4f0410f9459067102760058ca51b4a499c5854049849a012203cc00b011e014c03c809d161501e603c912f160d01e689780191a3e3fec030c21f06a5003e0478019001e018406080e700f2014c04e9451007e071c9e0809e813b002c1aa407981ce002c00c801f011e03ac65281451b4a01e4002809c81d700649e081d281cf002c00c8b0b0e6a4f043ab81d30309018600c801f01d2006400f806105a61484007806b011e002c96e80530c82)))) (q (q (ReplayFast.packedGroup 6 0x1a6c14f82a71ad63ee40008f7303063fa203cc01b00f21c046fc4079803601de15094751fb100fe06e80cd01be00fa030c00b0d360014030806d80de013a030c11500da018203ad4752a8501b600586891af21a546c1825f0e7223f46b892d30c3654f422381e10cae2bd42d385af07161b042c88ccf13ca35fa030c26304aa272202ac05500760114131405580161a24005919d00160154030869516fd018602a8b870c36002c32084471d72169a02ac00b0d36002c344873500ee06240228061165e2cac02a8b2880c3002c34492e300c201d49d280790871018603d807700da01149fe806100160efc3a787250b4e0624307889b00e501ee362869900f301dc03c85fb03a501e6005931300f21b2434492e3162901e600592e3162d01de022806d00ee183c00695772b0901de005806d008a406434d83bf0d2a1d3c39285a70b52111c5bb91fb003601dc03c8b2b07f64f040394079a5a64fe45bd4077962e4fe458a406d808a0302033c74f00150196343800a80c3183c175861080af1a4c005404f809e00e40228254809f002c024804f0d3e002c043800516ba2f544d88695077e045c3448d4304be2b4457080570532341a02bc00b010e0f9c33084150761013e005873500921a5434d869f0d12013c5e88bcd1796015612f80538d9243ea027c00b0092001434a869b0d12014c0278d3700e20b3a027c00b0092001434d8689009e014e1678b0f16b24d145aa404f811a0b3a024d2e30015001e0038db1056e36ea022c69f0015010e08a8be915a235b2020c695001500fe6568072806f55fc138402f83f2106a015c5fb0be62722014c02904d20a8470040299bfe0aa47f640279be20aa41508fcb28ea3f22011c9d3139e4fec4e6401f84d2082a00dc6890015006680182a91c21004e00580870c22003e1f3802b13ea526a006c69b00170014017801900160034014862b0026007c0c686910046003c13689e505861af4013820f21b5003e005867f001e1d440058691001a0f9c4f3801b24c61b2401f80370ead00fe00c800b001a007c0c6800f0d9200bc1f3809f185100de006800f0ea2055c1fa8081147100be00c800b001a252c014c00d001e1d440ab83e700161a4431e801900a600a427c818b06d204c436283751156414c1b98709045e304451587192472107c08d402980a60034007875102ae0f9c00c802918ce30447fd807680530064005800d003e0634007875107ce1a440148c4d185205ac04f4029801e1d44005869107ea19fc01b401f801a003c1f3800b0d222304af388a5025e244a009c00d001e0f9c00c8013013623044528a6500e5004e002800b0d2e3d6c0058691001e007c00c801305e600fc0144013803e118c00683e7001600640a4802f08ce333c020801313ca1b0438380ac8083118c2bb800f001a0f9c2fd81c91e6216c40d880d4805f00640a7800b02923144098800d001e1d440ab89fb0c99007e006800b005e0062007c00b001a0014007806d00f5003e005800d00320f9c5498c4f02ae010403f91fd001e007a020c00d02ae0f9c62782fd20a5003e0058019001e160c10f926b04ee014a017d5e50d66569200fc07b1a410036002801f005e0034633403f913e4ff4054938c805f002c348801f157228e465184f900f6329459888c10146002c00c80230d2e09cc9688505088e132c017821f0b26227c9b18140805f002c00c85ad02620dd40ed8245035e0f24115889f00a5007e0058019003e087c01786910cca0104182803f04e62c1c547806506860bb40ed403f805e002c348803f0032007c10f866500820c145698d1f001e02346148bc7042e05fa020c03f005e002c348807b0032007c10f804115a62d3468f800f011a30a4a139267178e085c3a988868083011401f802f00161a4400c801f043e010403280a30086024a022c00b0d2227e48098a8e8087003c0468ab11552085c1c440418032007c10f92110a1100fe017800b0d22006400f821f0cca01ec6908b0b03823692017c01f0016006410f95a4805301ec0058da50052347a00fc00d00f600bc005803f00361ce400f80411b4a4e342fd875509961b0490a90ca8083006c03d800b183a404c0768d20807f0034017807b001600fc2fd8d210d223694809867d04e500fe2c4807b0bbe132c01f8d0d27fa3694690959d014900fe265807b00161b0490a8053144a19e417f402f80f6002c5698b0b005316242fd87350eaa177c81086c109960c8a00fc6910015003600c81890017010400580450bf6402c26593fd0052007c0068ad3144a014c021869d160d003600580290d3a0182005c00b072a0114074802f07ce0104022800d07da00fc39a85890bf64ff48058a250b861b04265805302c21adc3958198805f00bc047804100e2002c1f380a7008b00a400c821f011e043c095404180521a740058a93011e007c6908915005e00646d2804116160f9c0028c4f1722013c1b990dd001e02f409d81330496160c10f83f10296049c9da404185ae018201fc02f003e002c69083f5185100a60058041011e00a4002803f008a4b74029815725a6006c342805706550116020800b07ce00fc00f802f011e09646908a6518510106002801f0052002c01f8229005e023c06b82590532191c00d8049262602ac342828b0aee118ca398fa10a124ca4386403f8052) (q (ReplayFast.packedGroup 6 0x26ca8286c6804b003c00b802528ca18444d44025801e0004004801b2b22082c15485bb1dd6370a00bc32900021c3401380250002002400680270d8e01ac17a8017003601d48c0802d04aa2fa2016c06b034a0fec12a8060804f003c3084017801a00145d68b2f00ce1c9403793ad059d004611d92d280030114024853f001e010400d800d00d60014008861728ea00b416382670c1637d4156829f1f6e0004034802f04163f840f38017257e45d47f140178e0a010c1514011809214fc007801b00d607841638fd509364afc30a82c71faa14f47ed94ef0c0a0182007c053009200c40078045003601ac95f8017004e06dc98780672902003c3ce80dd008a010403387271dbe02c4008860f2afe00fa008c06b001e4afc06f8041003600341f183e7201e004435f4017808a414400b4031808a006c03a8fe100921e749a6401185de00d2007c00f008a010400d800d000a00449c891050436126c01980550552017c0d480310162226cafd803700e5017e02a8041008a00cc0338723001a006c03582a7055a0a7c000805f0a2209ec2da8e791f763fac9948f7480bf09a477885b91fb501560208045089200ce10d904500ee02c40188df505423f52018c269055237ca008c0090c1e0114163801b00aa0a7c000800f033a065c0bd800d00d600448ba8e37006600c47d28ef30f4e3afa019c01b008a126a008c045058e078400d8055053e000415382ad001e06740cb8083020205ec0208167006601d48ae84971d7a3f247788f7108520042019c031061a00c47798fe31d7e3edc1c281ef0a4a00ca02ac1e104ce0b1c6f991651be9003e0fa80450082006c006806b000a042403387250e4e1c8c00780530b4e16a444d882d20e60fac4fa91c111124c22029c04500d9003e022800d2722042403d81f70036126c03583e72382003c022806b011d00e62bf853302dd00d63e881fe806703dc1644031858e3f2a016c2c71e9900960378255007100866d882c70db1005e2d4872500cd001e0068017004a0b2c010802d006219c400380050036032c46593dd00d600c4010808d054a0a740aa8054804b003402080250036033406586fb00a6005c01a802107ce001c0028497006603240188049013605e40aa80bb05e61d9c22391772b9e00ac048802388c2008a012c01b019a0124012947a800f003402f80cd006a006c24b80411c86054c07f8017000a00cc064803100420f9c1eb804902ba001c0bc95c50ece249406c94431235017e02f82a500d6027202fc0170036017c04ec041002e00d401083e70196006c04e8e43019a125c014800500660324018804902ba05e4ae287671e42118411d804e813b008401680310ce20b2c465405f808e01ac078829d0679005e02480c90066026c0188179000a032c20980cd006a006c24b88890ece017c00b81a4813700f47c34095808e386a049c267072d006600c809184ce0b1c7074055808e03242d48e1b26160f5402f40338066021c0468222806704240808035019a024424a81530042006c020847f020e03ec018802d0092024c357860f000a04040848041001a0124a3d80c9230235ac0a9844701f6088c01e81a900ce002409887230d72145c265809504ea026c0198055004d026e2308c9280ab0fec02a8a9104422c2204ac061004e05645a78d7b17ce4d146434093803604240808107201e08dc158803d03e902460848101019a00d40208e43092a054a047d453034902263838087001200f413182551389012e24e91710095002e044800a810f021c005408da33a002a042c1fd00150206069800a80ff278c0054025804a002a03ec773001501ee764800a80f358d40054077a336002a035d0370015017e980800a80a741ac005404d8e9a002a023c73f001500f61df800a80672fe49698bf2805f09546448c8300c22e9c642873700a50026005869f00161a24017800900ee37e2004c00b005e40dc14f8001054e3dcc00483830936126406e92bf006605e4b254009801600bc03a90370d36013402f8fe9061e4d5424d80dd28ea3f6434a82ad008e3ee401e80091ced017e29e86fe807b025401e80850171013606f849a808f031c11d8afa805f002c01e8fdf055209a46fc8fd9055a3ee40268695053e0a9c70580011ee63f940178047105e01ec7e78325063a3fa47d393210ca64a6a023c00b1fbe0aa46fc803d0d2a0a7c1538f7304d23f647058fe5005e036c2178001045a02c41568fb90706011c7a7817901e6000477a964b03c60c941628fe8808f0004116806b032e067477a964b1d820444192804705363fa43e587c4805f002c1548df9206e00f403f838300be065c017964a80bf002c03f8383055237e41568fb9000240dc01e8f4f00fa03cc293822d060201ac37c8fcf00f2017c3e2870680ff0aa46fc82ad1f720004180803d105e1f3403f8f4f01e61e540f38fe680ff065c03ec5bb1de901ee217830100f203cc7a78197033a3bd40088ec080f3425c3e685270f2a0aec0f28ef5032e3d3a026c00b055237e481b869b055a39b473b8fb900d600f41538f7305be0a7c0008301045a4ca400493550f8a12447f486f70d46013418f83251f4e3f3c11883f90fa901361c1800106021bfc95f8fe71f9e592c0f981972182107c7a7403d801640dc00d80791fbe0aa41348df91fb2013401e82ad1cee) (ReplayFast.packedGroup 5 0x2c4b489c5010e001c4ef400b8036003c000800b008a0024020800d00760a145a981d516b1003e0008045038a0024142803a8017000402280090076002c08a8087050a2d72005c001008a180c00485d6800f273c038898c8007013c000c045000a01240008003010e001a001c0d1019e026404b80090006106c1f1801d23b9001e00080c5000a002400e800e8003000c1f3804100120004024800504aa098c0f68115126e2b444df4001802e00b400d807502a6001c787808702620024024800d00820014009861123823b7c882800104c600ec005931d1e41005e00d8075000e007c3084007805a16bc2d48019000e44941408f0f0b5e01640048017001a00b42bb8223021900662d487290b5e111c00d8009001a0104002800f010e004c307853f092618444fa86eb0d6e098c011400f8b52164c179801b00ea00240249465001a00b41118767001e55fc363808500560062007c0090092519401682230ece16bc223801b00ea010400183e71d12016c6dd82a91b61000e020801b004e011403c802d0006054c223800e8007009c0248003010e1b1c04a400f808a009c0018049010e011c00786c71c35003e0138047008a000c0078025004200a40028009005a01e40a984752b0e1864043822300fe1b0404480930c8229ca014c0270092000c04380470b5e16a470d84750e521cb406780db01920374363895b048601fc37d87f305861f5a010c0270092011c0228003001226640168079010e00142bb8029088e03f4ab8847f00b2386c03e80850ece008402d4029804e01240018087008e054c0bb8e1a804f01240228255008a009c00482128003006c03a801f0001009e20a8031004e00a401780b4805312ec0d240278062105401380290b4e16bc3968e25000100a620a957b001251940d24001800200a2018c60f006210543ce801b261e012c0d240318c2e053430b841506de526401985890062022c0308bed00ae019439e8d71247a35e2018c617006100ce30b8163006306bc7aa805080030684000402f832a0002016c2af0001009e0268000804b0a94000401f803e11cc0008005033e0134085401f8002007c0cf81f4803f0004002805d0322067c2238109010201348e09587009218640d282630c823c8200bc2ab0001003e14e8000801300f4000c0450092000400d8027001209546424009801a009c000801b008201ac12f802e800301ac007800d002e0004004861105e9005e0008009004a003c00d9591002e082c00f802d0b7616d47758ed8805b00340008009020a003c30880670e4a00e42bf85330d8e01048c08179248a130c072402580020024007800d004a))) (q (ReplayFast.packedGroup 2 0x540038071001500560048003050a2762000c0010029004e00089ac802300045e6400f800234ca006c0011a85001e00082cf0006002c00d80090092262ca1c8baa800700340228003050a0974003800f0022010400489bf010e274a007c04500060a140208049001200444c4934512c5001e02080490012) (q (ReplayFast.packedGroup 1 0xc00a8087001200040094015802a00240438003050a0974ad94015809200240058003002a272ca1c8bee802b00240058003047600540318964802b) (ReplayFast.packedGroup 0 0x2280050082006c00a80010006003400780070016012403880108003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38605 : (runProg 6 (evenMask 217) (s38605,get4 s38605 0) p38605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h43 h44 h46 h54 h58 h60 h61 h64 h78 h84 h94 h96 h107 h108 h111 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s38605 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R Z7800 u111 111),(R u1 Z3 1)⟩,⟨Z758,(R Z4942 u78 78),Z758,Z758⟩,⟨Z1566,Z5505,Z1566,Z1566⟩,⟨Z2425,Z6849,Z2425,Z2425⟩⟩,⟨⟨(R u84 Z179 84),(R Z4306 u60 60),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z944 84),(R Z5043 u78 78),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1762,(R (R Z5630 u60 60) u96 96),Z1762,Z1762⟩,⟨(R u116 Z2697 116),Z7008,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4685 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),Z5303,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1937,Z5712,Z1937,Z1937⟩,⟨Z2877,(R Z7275 u111 111),Z2877,Z2877⟩⟩,⟨⟨(R u44 Z550 44),Z4825,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R Z1338 u122 122),Z5408,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2082,(R Z5850 u60 60),Z2082,Z2082⟩,⟨Z3357,Z7547,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3931,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z806 u78 78),(R (R Z4964 u60 60) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5530 u60 60),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2516 57),(R Z6891 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z265,(R Z4413 u60 60),Z265,Z265⟩,⟨(R u84 Z1008 84),Z5214,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1819,(R (R Z5648 u60 60) u96 96),Z1819,Z1819⟩,⟨(R u116 Z2713 116),Z7061,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4741 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),(R Z5340 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1984 7),(R Z5752 u60 60),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7353 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z586,(R Z4847 u60 60),Z586,Z586⟩,⟨Z1388,(R Z5431 u96 96),Z1388,Z1388⟩,⟨(R u44 Z2151 44),(R Z5869 u60 60),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3415,(R Z7624 u111 111),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4071 u78 78) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),(R Z4994 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1703 65),Z5574,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6919,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4464 u60 60) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1053,Z5251,Z1053,Z1053⟩,⟨(R u116 Z1856 116),Z5669,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2825,(R Z7132 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z461,Z4783,Z461,Z461⟩,⟨(R u84 Z1221 84),Z5360,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2032,(R Z5781 u60 60),Z2032,Z2032⟩,⟨(R u121 Z3046 121),Z7425,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z644,Z4884,Z644,Z644⟩,⟨(R Z1443 u96 96),Z5453,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u43 Z2207 43),(R Z6738 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3489,Z7704,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z87,Z4205,Z87,Z87⟩,⟨(R u84 Z901 84),(R Z5017 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1740,(R Z5597 u96 96),Z1740,Z1740⟩,⟨(R u116 Z2644 116),(R Z6943 u111 111),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4557,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5276,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1900,Z5693,Z1900,Z1900⟩,⟨Z2855,Z7208,Z2855,Z2855⟩⟩,⟨⟨Z493,Z4806,Z493,Z493⟩,⟨(R u121 Z1271 121),Z5391,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2061,Z5831,Z2061,Z2061⟩,⟨(R (R Z3259 u125 125) u128 128),Z7469,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4903 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1490,Z5487,Z1490,Z1490⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6798,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3546,(R (R Z7751 u28 28) u111 111),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3696,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z772,(R Z4947 u78 78),Z772,Z772⟩,⟨Z1592,(R Z5511 u96 96),Z1592,Z1592⟩,⟨Z2463,Z6856,Z2463,Z2463⟩⟩,⟨⟨(R u84 Z187 84),Z4322,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z950 84),(R Z5047 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u43 Z1770 43),(R Z5635 u96 96),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7019 u111 111),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4702 u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1143 7),Z5311,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z5730 u60 60),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7295,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z557,(R Z4832 u96 96),Z557,Z557⟩,⟨(R (R Z1364 u28 28) u155 155),Z5412,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5854,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3375,(R Z7588 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3992,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z810 u78 78) u96 96),(R Z4971 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1659,(R Z5540 u60 60),Z1659,Z1659⟩,⟨(R u121 Z2535 121),Z6895,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z270,Z4420,Z270,Z270⟩,⟨(R u84 Z1013 84),(R Z5220 u60 60),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1825,Z5655,Z1825,Z1825⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7070,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4749 u60 60) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,(R Z5346 u96 96),Z1182,Z1182⟩,⟨(R u7 Z1992 7),Z5767,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z7369,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z596 u108 108),Z4861,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1392,(R Z5437 u96 96),Z1392,Z1392⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z6715,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3428,(R Z7651 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4091 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z871,(R Z4998 u78 78),Z871,Z871⟩,⟨Z1714,Z5580,Z1714,Z1714⟩,⟨(R u116 Z2589 116),Z6924,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4472,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1064,(R Z5256 u60 60),Z1064,Z1064⟩,⟨(R Z1866 u108 108),Z5681,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2830,Z7173,Z2830,Z2830⟩⟩,⟨⟨Z470,Z4787,Z470,Z470⟩,⟨(R u57 Z1239 57),Z5368,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2042,Z5785,Z2042,Z2042⟩,⟨(R u121 Z3059 121),Z7443,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4888,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1464,Z5465,Z1464,Z1464⟩,⟨(R u44 (R u43 Z2246 43) 44),Z6757,(R u44 (R u43 Z2246 43) 44),(R u44 (R u43 Z2246 43) 44)⟩,⟨Z3498,(R Z7733 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4245 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z905 84),(R Z5030 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1749,(R Z5610 u96 96),Z1749,Z1749⟩,⟨(R u116 Z2649 116),Z6975,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4582 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1103,Z5289,Z1103,Z1103⟩,⟨Z1908,Z5697,Z1908,Z1908⟩,⟨Z2862,(R Z7228 u28 28),Z2862,Z2862⟩⟩,⟨⟨Z520,Z4810,Z520,Z520⟩,⟨(R u121 Z1279 121),Z5396,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2069,(R Z5837 u60 60),Z2069,Z2069⟩,⟨Z3317,Z7494,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4924 u78 78) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5491,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z6811,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3606,(R Z7762 u28 28),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z778,(R Z4952 u78 78),Z778,Z778⟩,⟨Z1598,(R (R Z5519 u60 60) u96 96),Z1598,Z1598⟩,⟨(R (R (R (R Z2503 u108 108) u110 110) u111 111) u128 128),(R Z6875 u111 111),(R (R (R (R Z2503 u108 108) u110 110) u111 111) u128 128),(R (R (R (R Z2503 u108 108) u110 110) u111 111) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4371 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z998 84),(R Z5055 u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u43 Z1782 43),(R Z5639 u96 96),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7042,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4722 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),Z5319,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1963,Z5738,Z1963,Z1963⟩,⟨(R u116 Z2911 116),Z7300,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z573,(R Z4837 u96 96),Z573,Z573⟩,⟨Z1374,(R Z5417 u60 60),Z1374,Z1374⟩,⟨(R u121 Z2117 121),(R Z5858 u60 60),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3382,(R Z7592 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4022,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R (R Z4983 u78 78) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1675 1),Z5550,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2544 121),Z6901,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z292,(R Z4439 u96 96),Z292,Z292⟩,⟨(R u84 Z1017 84),(R Z5233 u60 60),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u44 Z1833 44),Z5659,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2757,Z7074,Z2757,Z2757⟩⟩,⟨⟨Z440,Z4772,Z440,Z440⟩,⟨Z1197,(R (R Z5350 u60 60) u96 96),Z1197,Z1197⟩,⟨(R u7 Z1997 7),(R Z5772 u60 60),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,(R Z7389 u111 111),Z3018,Z3018⟩⟩,⟨⟨Z609,Z4867,Z609,Z609⟩,⟨Z1424,Z5444,Z1424,Z1424⟩,⟨(R u44 (R u43 Z2190 43) 44),Z6720,(R u44 (R u43 Z2190 43) 44),(R u44 (R u43 Z2190 43) 44)⟩,⟨Z3446,Z7660,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4113 u60 60) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z884,(R Z5006 u78 78),Z884,Z884⟩,⟨Z1720,(R Z5587 u96 96),Z1720,Z1720⟩,⟨Z2629,Z6932,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z325 71),Z4494,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1073,Z5264,Z1073,Z1073⟩,⟨Z1879,(R Z5685 u60 60),Z1879,Z1879⟩,⟨Z2836,Z7191,Z2836,Z2836⟩⟩,⟨⟨Z482,Z4795,Z482,Z482⟩,⟨(R u57 Z1248 57),Z5375,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2047,Z5817,Z2047,Z2047⟩,⟨Z3211,(R (R Z7450 u28 28) u111 111),Z3211,Z3211⟩⟩,⟨⟨Z657,(R Z4892 u60 60),Z657,Z657⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5470,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u44 Z2253 44),(R Z6776 u111 111),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3505,(R (R Z7738 u28 28) u111 111),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4255,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z915,(R Z5035 u78 78),Z915,Z915⟩,⟨Z1753,(R Z5614 u96 96),Z1753,Z1753⟩,⟨Z2656,(R Z6992 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z341 7),(R Z4644 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1108,Z5295,Z1108,Z1108⟩,⟨Z1920,Z5701,Z1920,Z1920⟩,⟨Z2866,(R Z7249 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z540,Z4814,Z540,Z540⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5400,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2073,Z5842,Z2073,Z2073⟩,⟨Z3323,(R Z7523 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z723 7),(R Z4929 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1555,Z5495,Z1555,Z1555⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z6839 u28 28),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3641,(R Z7773 u111 111),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z783,(R Z4956 u78 78),Z783,Z783⟩,⟨(R Z1603 u96 96),Z5526,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2507,Z6887,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4392,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5202,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1815 u107 107),(R Z5643 u96 96),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u116 Z2709 116),Z7055,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4732 u60 60),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1165 71),(R Z5325 u60 60),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5743,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z2941 57),Z7325,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z578,Z4843,Z578,Z578⟩,⟨Z1384,Z5424,Z1384,Z1384⟩,⟨(R Z2131 u107 107),(R Z5862 u60 60),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3388,Z7604,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4048,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4989 u60 60) u78 78) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),Z5566,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),Z6906,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4451 u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1044,(R (R Z5245 u60 60) u96 96),Z1044,Z1044⟩,⟨Z1848,Z5665,Z1848,Z1848⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7118 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z456,Z4778,Z456,Z456⟩,⟨(R Z1207 u20 20),Z5356,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2016 71),(R Z5777 u60 60),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7413 u28 28),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z621,Z4880,Z621,Z621⟩,⟨(R u84 Z1434 84),Z5449,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u44 (R u43 Z2196 43) 44),Z6731,(R u44 (R u43 Z2196 43) 44),(R u44 (R u43 Z2196 43) 44)⟩,⟨Z3471,(R Z7692 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4191,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z892 84),(R Z5011 u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1729,(R Z5593 u96 96),Z1729,Z1729⟩,⟨(R (R Z2635 u52 52) u179 179),Z6937,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4506 u60 60),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1077,Z5271,Z1077,Z1077⟩,⟨Z1894,Z5689,Z1894,Z1894⟩,⟨Z2851,(R Z7199 u111 111),Z2851,Z2851⟩⟩,⟨⟨(R Z489 u78 78),Z4799,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u57 Z1254 57),Z5379,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2055,Z5825,Z2055,Z2055⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7461,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4897,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u94 Z1481 94),Z5482,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6788,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3521,(R Z7743 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z163,Z4266,Z163,Z163⟩,⟨(R Z938 u20 20),(R Z5039 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1758,(R Z5626 u96 96),Z1758,Z1758⟩,⟨(R u116 Z2693 116),(R (R Z6998 u28 28) u111 111),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4667 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u94 Z1119 94),Z5299,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1924,(R Z5705 u60 60),Z1924,Z1924⟩,⟨Z2873,Z7258,Z2873,Z2873⟩⟩,⟨⟨(R Z545 u107 107),Z4821,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u94 Z1319 94),Z5404,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2078,Z5846,Z2078,Z2078⟩,⟨Z3351,Z7531,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4935 u60 60) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1559,Z5500,Z1559,Z1559⟩,⟨(R u43 Z2412 43),(R Z6843 u28 28),(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3661,Z7781,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R Z7824 u111 111),(R u1 Z4 1)⟩,⟨Z768,(R Z4944 u78 78),Z768,Z768⟩,⟨Z1569,(R Z5506 u60 60),Z1569,Z1569⟩,⟨Z2454,Z6851,Z2454,Z2454⟩⟩,⟨⟨(R u84 Z181 84),(R Z4308 u60 60),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z945 84),(R Z5044 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1763,(R Z5632 u96 96),Z1763,Z1763⟩,⟨(R u116 Z2698 116),Z7009,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4686 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),(R Z5305 u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5713,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2878,(R Z7284 u111 111),Z2878,Z2878⟩⟩,⟨⟨Z551,(R Z4826 u96 96),Z551,Z551⟩,⟨Z1341,Z5409,Z1341,Z1341⟩,⟨Z2083,Z5851,Z2083,Z2083⟩,⟨Z3359,(R Z7568 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3976 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z807 u78 78) u96 96),(R Z4965 u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5531,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2518 57),Z6892,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z267,(R Z4414 u60 60),Z267,Z267⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5216,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u44 Z1820 44),(R (R Z5650 u60 60) u96 96),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2719,Z7063,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z422 65),(R Z4743 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),(R Z5342 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1986 7),Z5761,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),(R Z7354 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z593,Z4848,Z593,Z593⟩,⟨Z1389,(R Z5433 u96 96),Z1389,Z1389⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z5871 u60 60),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3417,Z7636,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4072 u78 78) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z859,(R Z4995 u78 78),Z859,Z859⟩,⟨(R u65 Z1704 65),(R Z5575 u60 60),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6920,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4468 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1056,Z5252,Z1056,Z1056⟩,⟨Z1857,(R Z5670 u60 60),Z1857,Z1857⟩,⟨Z2826,(R Z7142 u111 111),Z2826,Z2826⟩⟩,⟨⟨Z462,Z4784,Z462,Z462⟩,⟨(R u84 Z1227 84),(R Z5361 u60 60),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2033,Z5782,Z2033,Z2033⟩,⟨(R u121 Z3048 121),Z7427,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z646 u78 78),Z4885,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1447,Z5454,Z1447,Z1447⟩,⟨(R (R u43 Z2215 43) u171 171),Z6749,(R (R u43 Z2215 43) u171 171),(R (R u43 Z2215 43) u171 171)⟩,⟨Z3491,Z7705,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z4208,Z88,Z88⟩,⟨(R u84 Z902 84),(R (R Z5019 u60 60) u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1743,(R Z5598 u96 96),Z1743,Z1743⟩,⟨(R u116 Z2645 116),(R Z6949 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z334,Z4561,Z334,Z334⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5285,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1902,Z5694,Z1902,Z1902⟩,⟨Z2856,(R Z7217 u28 28),Z2856,Z2856⟩⟩,⟨⟨Z499,Z4807,Z499,Z499⟩,⟨(R u121 Z1274 121),Z5392,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2064,(R Z5833 u60 60),Z2064,Z2064⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R Z7471 u111 111),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4921 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1499 u125 125),Z5488,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6799,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3547,(R Z7753 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3727,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z773,(R Z4948 u78 78),Z773,Z773⟩,⟨Z1594,(R Z5513 u96 96),Z1594,Z1594⟩,⟨(R u44 Z2472 44),Z6858,(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨Z189,(R Z4362 u60 60),Z189,Z189⟩,⟨(R u84 Z952 84),(R (R Z5049 u60 60) u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1771,(R (R Z5636 u60 60) u96 96),Z1771,Z1771⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z7028 u111 111),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4703 u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1145 7),(R Z5312 u60 60),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1951,Z5733,Z1951,Z1951⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7297 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u44 Z559 44),(R Z4833 u96 96),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1370,(R Z5413 u60 60),Z1370,Z1370⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z5855 u60 60),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3376,(R Z7589 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3996,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z811,(R (R Z4977 u60 60) u78 78),Z811,Z811⟩,⟨(R u1 Z1663 1),Z5544,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),Z6896,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z271,(R Z4422 u96 96),Z271,Z271⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5221,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u44 Z1827 44),Z5656,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7071,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4750 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1184,(R Z5347 u96 96),Z1184,Z1184⟩,⟨(R u7 Z1993 7),Z5768,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z7370,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z597 u108 108),Z4862,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1393,(R Z5438 u96 96),Z1393,Z1393⟩,⟨(R (R Z2186 u108 108) u122 122),Z6716,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3441,Z7652,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4095 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z873,(R Z4999 u78 78),Z873,Z873⟩,⟨Z1715,(R Z5582 u60 60),Z1715,Z1715⟩,⟨(R u116 Z2602 116),Z6925,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4484,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1067,Z5257,Z1067,Z1067⟩,⟨Z1871,Z5682,Z1871,Z1871⟩,⟨Z2832,Z7176,Z2832,Z2832⟩⟩,⟨⟨Z476,Z4789,Z476,Z476⟩,⟨(R u57 Z1242 57),Z5369,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2044,(R Z5786 u60 60),Z2044,Z2044⟩,⟨(R Z3069 u107 107),(R Z7444 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z651,Z4889,Z651,Z651⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5467,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u44 (R u43 Z2247 43) 44),(R Z6761 u111 111),(R u44 (R u43 Z2247 43) 44),(R u44 (R u43 Z2247 43) 44)⟩,⟨Z3500,(R Z7734 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4246 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z906 84),(R Z5031 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1750,(R Z5611 u96 96),Z1750,Z1750⟩,⟨Z2651,Z6976,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z338 7),(R Z4584 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u94 Z1104 94),(R Z5290 u60 60),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1911,Z5698,Z1911,Z1911⟩,⟨Z2863,(R Z7238 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z522,(R Z4811 u60 60),Z522,Z522⟩,⟨(R u121 Z1280 121),Z5397,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2070,Z5839,Z2070,Z2070⟩,⟨Z3318,Z7505,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z719 7),(R Z4925 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u94 (R Z1547 u78 78) 94) u96 96),(R Z5492 u60 60),(R (R u94 (R Z1547 u78 78) 94) u96 96),(R (R u94 (R Z1547 u78 78) 94) u96 96)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z6818,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3613,(R (R Z7767 u28 28) u111 111),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3818,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z779,(R (R Z4953 u78 78) u96 96),Z779,Z779⟩,⟨(R Z1600 u96 96),Z5521,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),Z6884,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4372 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z5056 u60 60) u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1788,(R Z5640 u96 96),Z1788,Z1788⟩,⟨(R u116 Z2706 116),(R Z7043 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4724 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),Z5320,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5739,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u116 Z2923 116),Z7302,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z574,Z4839,Z574,Z574⟩,⟨Z1375,Z5419,Z1375,Z1375⟩,⟨(R u121 Z2119 121),Z5859,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3384,(R (R Z7594 u28 28) u111 111),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4024,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z825 1),(R (R Z4985 u78 78) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1689 65),Z5560,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),Z6902,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4440 u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1023,(R Z5235 u96 96),Z1023,Z1023⟩,⟨(R u44 Z1836 44),Z5660,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2758,Z7075,Z2758,Z2758⟩⟩,⟨⟨Z446,Z4773,Z446,Z446⟩,⟨Z1202,Z5352,Z1202,Z1202⟩,⟨(R u71 Z2007 71),Z5774,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3029 57),Z7402,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z615,Z4876,Z615,Z615⟩,⟨(R u84 Z1428 84),Z5446,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u44 (R u43 Z2191 43) 44),Z6723,(R u44 (R u43 Z2191 43) 44),(R u44 (R u43 Z2191 43) 44)⟩,⟨Z3447,(R Z7686 u111 111),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4114 u60 60) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z885 u20 20),(R Z5007 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1723,(R Z5588 u96 96),Z1723,Z1723⟩,⟨Z2632,Z6933,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z326 71),Z4498,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1074,(R Z5266 u60 60),Z1074,Z1074⟩,⟨Z1885,Z5686,Z1885,Z1885⟩,⟨Z2839,(R Z7192 u28 28),Z2839,Z2839⟩⟩,⟨⟨Z486,Z4796,Z486,Z486⟩,⟨(R u57 Z1250 57),Z5376,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2052,Z5818,Z2052,Z2052⟩,⟨Z3231,Z7454,Z3231,Z3231⟩⟩,⟨⟨Z663,Z4893,Z663,Z663⟩,⟨(R u94 Z1474 94),(R Z5471 u60 60),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u44 Z2255 44),Z6782,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3506,(R Z7740 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4259,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,(R Z5036 u78 78),Z917,Z917⟩,⟨Z1755,(R (R Z5615 u60 60) u96 96),Z1755,Z1755⟩,⟨Z2657,(R Z6993 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z342 7),Z4661,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u94 Z1110 94),(R Z5296 u60 60),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1921,Z5702,Z1921,Z1921⟩,⟨Z2868,(R Z7250 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R Z541 u107 107),Z4815,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5401 u60 60),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2074,Z5843,Z2074,Z2074⟩,⟨Z3325,(R Z7526 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z725 7),(R Z4931 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1556,Z5496,Z1556,Z1556⟩,⟨(R u43 Z2402 43),(R Z6840 u28 28),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3642,Z7775,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z791,(R Z4958 u78 78),Z791,Z791⟩,⟨(R Z1604 u96 96),Z5527,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u57 Z2509 57),Z6888,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4396,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1004 84),Z5204,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1816 u107 107),(R (R Z5645 u60 60) u96 96),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7056,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R Z410 u137 137),(R Z4734 u78 78),(R Z410 u137 137),(R Z410 u137 137)⟩,⟨(R u71 Z1167 71),Z5328,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5745 u60 60),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z2945 57),Z7332,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z580,Z4844,Z580,Z580⟩,⟨Z1385,Z5425,Z1385,Z1385⟩,⟨Z2136,(R Z5864 u60 60),Z2136,Z2136⟩,⟨Z3390,Z7612,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4055 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R (R Z4990 u78 78) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),Z5567,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2556,(R Z6907 u28 28),Z2556,Z2556⟩⟩,⟨⟨(R u7 Z306 7),(R Z4456 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1046,Z5247,Z1046,Z1046⟩,⟨(R u116 Z1850 116),Z5666,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7128 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z457,Z4779,Z457,Z457⟩,⟨(R u84 Z1209 84),Z5357,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2019 71),Z5778,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),Z7416,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z625,(R Z4881 u60 60),Z625,Z625⟩,⟨(R u84 Z1435 84),Z5450,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u44 (R u43 Z2198 43) 44),Z6732,(R u44 (R u43 Z2198 43) 44),(R u44 (R u43 Z2198 43) 44)⟩,⟨Z3472,(R (R Z7694 u28 28) u111 111),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4195,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z894 84),(R Z5014 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1732,(R Z5594 u96 96),Z1732,Z1732⟩,⟨(R (R Z2637 u52 52) u179 179),Z6938,(R (R Z2637 u52 52) u179 179),(R (R Z2637 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4508 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1079,Z5272,Z1079,Z1079⟩,⟨Z1895,Z5690,Z1895,Z1895⟩,⟨Z2852,Z7203,Z2852,Z2852⟩⟩,⟨⟨Z490,(R Z4800 u96 96),Z490,Z490⟩,⟨(R u121 Z1265 121),(R Z5380 u60 60),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2057,(R Z5826 u60 60),Z2057,Z2057⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z7463,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4899 u60 60),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1484,Z5483,Z1484,Z1484⟩,⟨Z2295,(R Z6790 u111 111),Z2295,Z2295⟩,⟨Z3522,(R (R Z7745 u28 28) u111 111),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4295,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z940 u20 20),(R (R Z5040 u60 60) u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1759,(R Z5627 u96 96),Z1759,Z1759⟩,⟨(R u116 Z2694 116),Z7001,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4668 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1125 u118 118),Z5300,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1925,Z5706,Z1925,Z1925⟩,⟨Z2874,(R Z7262 u111 111),Z2874,Z2874⟩⟩,⟨⟨Z546,Z4822,Z546,Z546⟩,⟨(R u94 Z1320 94),Z5405,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2079,Z5847,Z2079,Z2079⟩,⟨Z3352,Z7532,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z742 71),(R Z4936 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1560,(R Z5501 u60 60),Z1560,Z1560⟩,⟨(R u43 Z2413 43),(R (R Z6845 u28 28) u111 111),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3663,(R Z7788 u111 111),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z770,(R Z4945 u78 78),Z770,Z770⟩,⟨Z1577,(R Z5508 u60 60),Z1577,Z1577⟩,⟨(R u44 Z2459 44),(R Z6853 u111 111),(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨(R u84 Z184 84),Z4311,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z947 84),(R (R Z5045 u60 60) u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1764,(R Z5633 u96 96),Z1764,Z1764⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7016,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4688 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1139 7),(R Z5308 u60 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z5715 u60 60),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2888,Z7293,Z2888,Z2888⟩⟩,⟨⟨(R u44 Z553 44),(R Z4828 u96 96),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1358,(R Z5410 u60 60),Z1358,Z1358⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z5852 u60 60),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3372,(R Z7578 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3983,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z808 u78 78) u96 96),(R (R Z4966 u78 78) u96 96),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5532,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2521 57),Z6893,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z268,(R Z4416 u60 60),Z268,Z268⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5217,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1822,(R (R Z5652 u60 60) u96 96),Z1822,Z1822⟩,⟨Z2731,Z7068,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z424 65),(R Z4745 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),(R Z5344 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1987 7),Z5765,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),(R Z7357 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z594 u108 108),Z4851,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1390,(R Z5435 u96 96),Z1390,Z1390⟩,⟨Z2171,(R Z5872 u60 60),Z2171,Z2171⟩,⟨Z3422,(R Z7645 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4074 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z864,(R Z4996 u78 78),Z864,Z864⟩,⟨Z1706,Z5576,Z1706,Z1706⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6922 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z318 71),Z4469,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1058,Z5253,Z1058,Z1058⟩,⟨(R u116 Z1860 116),Z5671,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2827,Z7144,Z2827,Z2827⟩⟩,⟨⟨Z464,Z4785,Z464,Z464⟩,⟨(R Z1232 u96 96),Z5362,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2036,Z5783,Z2036,Z2036⟩,⟨(R u121 Z3055 121),Z7437,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z647 u78 78),Z4886,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1459,Z5458,Z1459,Z1459⟩,⟨(R u44 (R u43 Z2243 43) 44),Z6753,(R u44 (R u43 Z2243 43) 44),(R u44 (R u43 Z2243 43) 44)⟩,⟨Z3495,Z7712,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4235,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z903 84),(R Z5020 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1744,(R Z5603 u96 96),Z1744,Z1744⟩,⟨(R u116 Z2646 116),(R Z6961 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4563,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5286,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1903,Z5695,Z1903,Z1903⟩,⟨Z2859,Z7220,Z2859,Z2859⟩⟩,⟨⟨(R u43 Z503 43),Z4808,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R u121 Z1276 121),Z5394,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2067,(R Z5835 u60 60),Z2067,Z2067⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z7487 u111 111),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4922 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5489,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R Z2321 u61 61) u173 173),Z6801,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3548,(R Z7754 u28 28),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3750,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z774,(R (R Z4950 u60 60) u78 78),Z774,Z774⟩,⟨Z1595,(R Z5515 u96 96),Z1595,Z1595⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6864,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4364 u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,(R (R Z5052 u60 60) u78 78),Z969,Z969⟩,⟨(R u43 Z1773 43),(R Z5637 u96 96),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u116 Z2703 116),Z7037,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z386,(R Z4704 u60 60),Z386,Z386⟩,⟨(R u7 Z1146 7),Z5315,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1954,Z5734,Z1954,Z1954⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7298,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u44 Z561 44),(R Z4835 u96 96),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1372,Z5414,Z1372,Z1372⟩,⟨(R u57 (R u43 Z2099 43) 57),Z5856,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨Z3378,(R Z7590 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4002,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R Z4978 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),Z5545,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),(R Z6898 u111 111),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z286,(R Z4428 u96 96),Z286,Z286⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5223,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u44 Z1829 44),Z5657,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7072 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z431 65),Z4768,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1191,(R Z5348 u96 96),Z1191,Z1191⟩,⟨(R u7 Z1995 7),Z5769,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z7377,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z598 u108 108),Z4863,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1422 84),(R Z5440 u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6717,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3443,Z7655,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4099 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z882,(R (R Z5000 u60 60) u78 78),Z882,Z882⟩,⟨Z1717,(R Z5584 u60 60),Z1717,Z1717⟩,⟨(R (R Z2611 u118 118) u122 122),Z6926,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z322 71),Z4486,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1070,Z5262,Z1070,Z1070⟩,⟨Z1873,Z5683,Z1873,Z1873⟩,⟨Z2833,Z7179,Z2833,Z2833⟩⟩,⟨⟨Z480,Z4792,Z480,Z480⟩,⟨(R u57 Z1244 57),(R Z5371 u60 60),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2045,Z5787,Z2045,Z2045⟩,⟨(R u116 Z3106 116),(R Z7446 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z653,Z4890,Z653,Z653⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5468,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u44 (R u43 Z2249 43) 44),Z6764,(R u44 (R u43 Z2249 43) 44),(R u44 (R u43 Z2249 43) 44)⟩,⟨Z3501,(R Z7735 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4248 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,(R Z5033 u78 78),Z909,Z909⟩,⟨Z1751,(R Z5612 u96 96),Z1751,Z1751⟩,⟨Z2652,(R Z6982 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z339 7),Z4623,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1105,Z5292,Z1105,Z1105⟩,⟨Z1914,Z5699,Z1914,Z1914⟩,⟨Z2864,Z7241,Z2864,Z2864⟩⟩,⟨⟨Z525,Z4812,Z525,Z525⟩,⟨Z1282,Z5398,Z1282,Z1282⟩,⟨Z2071,Z5840,Z2071,Z2071⟩,⟨Z3319,Z7515,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z720 7),(R Z4926 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1553,Z5493,Z1553,Z1553⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z6831,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3633,Z7769,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z780,(R Z4954 u78 78),Z780,Z780⟩,⟨(R Z1601 u96 96),Z5522,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R (R Z2505 u108 108) u111 111) u128 128),Z6885,(R (R (R Z2505 u108 108) u111 111) u128 128),(R (R (R Z2505 u108 108) u111 111) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4376,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5196,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1813 u107 107),(R (R Z5641 u60 60) u96 96),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7046,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4729 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),Z5322,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1973 u118 118),(R Z5741 u60 60),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7313,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z575,Z4841,Z575,Z575⟩,⟨Z1377,Z5421,Z1377,Z1377⟩,⟨(R u121 Z2126 121),(R Z5860 u60 60),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3385,(R Z7596 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4042 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),(R (R Z4986 u78 78) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),Z5563,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z6903,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4443 u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1032,(R Z5237 u96 96),Z1032,Z1032⟩,⟨Z1845,(R Z5661 u60 60),Z1845,Z1845⟩,⟨Z2761,Z7077,Z2761,Z2761⟩⟩,⟨⟨Z452,Z4776,Z452,Z452⟩,⟨(R Z1203 u20 20),Z5353,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2010 71),Z5775,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7404,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z618,Z4877,Z618,Z618⟩,⟨(R u84 Z1429 84),Z5447,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u44 (R u43 Z2194 43) 44),Z6724,(R u44 (R u43 Z2194 43) 44),(R u44 (R u43 Z2194 43) 44)⟩,⟨Z3469,(R Z7688 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4115 u60 60) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z887 u20 20),(R Z5008 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1724,(R Z5590 u96 96),Z1724,Z1724⟩,⟨Z2633,Z6934,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z327 71),Z4500,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1075,Z5267,Z1075,Z1075⟩,⟨Z1888,Z5687,Z1888,Z1888⟩,⟨Z2840,Z7193,Z2840,Z2840⟩⟩,⟨⟨(R Z487 u78 78),(R Z4797 u60 60),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u57 Z1251 57),Z5377,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2053,Z5820,Z2053,Z2053⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7456,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4894,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R u94 Z1475 94),Z5472,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u44 Z2257 44),(R Z6783 u28 28),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3517,(R Z7741 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,(R Z4263 u96 96),Z141,Z141⟩,⟨Z932,(R Z5037 u78 78),Z932,Z932⟩,⟨Z1756,(R Z5616 u96 96),Z1756,Z1756⟩,⟨Z2659,(R Z6995 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z343 7),(R Z4665 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1114,Z5297,Z1114,Z1114⟩,⟨Z1922,(R Z5703 u60 60),Z1922,Z1922⟩,⟨Z2869,(R Z7252 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R Z543 u107 107),Z4816,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5402,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2076,Z5844,Z2076,Z2076⟩,⟨Z3326,(R (R Z7528 u28 28) u111 111),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z733 71),(R Z4932 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1557,(R Z5497 u60 60),Z1557,Z1557⟩,⟨Z2404,(R Z6841 u28 28),Z2404,Z2404⟩,⟨Z3645,Z7777,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z802,(R Z4960 u78 78),Z802,Z802⟩,⟨Z1605,Z5528,Z1605,Z1605⟩,⟨(R u57 Z2512 57),Z6889,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z247,Z4403,Z247,Z247⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5206 u60 60),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1817 u107 107),(R Z5646 u96 96),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7059,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4735 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),Z5333,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1977,(R Z5748 u60 60),Z1977,Z1977⟩,⟨(R u57 Z2946 57),Z7336,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z583,Z4845,Z583,Z583⟩,⟨Z1386,Z5426,Z1386,Z1386⟩,⟨(R u44 Z2138 44),(R Z5866 u60 60),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3412,Z7613,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4059 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z853 65),(R Z4991 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1700 65),Z5569,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z6910,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4462 u60 60) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1049,Z5248,Z1049,Z1049⟩,⟨Z1851,Z5667,Z1851,Z1851⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7129 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z459,Z4781,Z459,Z459⟩,⟨(R u84 Z1215 84),Z5358,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2022 71),Z5779,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z7420 u111 111),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨Z638,Z4882,Z638,Z638⟩,⟨Z1436,Z5451,Z1436,Z1436⟩,⟨(R u43 Z2200 43),Z6733,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3475,Z7697,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4203 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z897,(R Z5015 u78 78),Z897,Z897⟩,⟨Z1734,(R Z5595 u96 96),Z1734,Z1734⟩,⟨(R u116 Z2640 116),Z6939,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4510,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1082,Z5273,Z1082,Z1082⟩,⟨Z1897,(R Z5691 u60 60),Z1897,Z1897⟩,⟨Z2853,Z7204,Z2853,Z2853⟩⟩,⟨⟨(R Z491 u78 78),Z4801,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u121 Z1268 121),Z5381,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2058,Z5827,Z2058,Z2058⟩,⟨Z3255,(R Z7465 u111 111),Z3255,Z3255⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z4901 u60 60),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1485,Z5485,Z1485,Z1485⟩,⟨Z2310,Z6794,Z2310,Z2310⟩,⟨Z3524,(R Z7747 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4303,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z941 u20 20),(R Z5041 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1760,(R Z5628 u96 96),Z1760,Z1760⟩,⟨(R u116 Z2695 116),Z7002,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4672,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1129,(R Z5301 u60 60),Z1129,Z1129⟩,⟨Z1928,(R Z5707 u60 60),Z1928,Z1928⟩,⟨Z2875,Z7265,Z2875,Z2875⟩⟩,⟨⟨Z547,Z4823,Z547,Z547⟩,⟨(R u94 Z1326 94),(R Z5406 u60 60),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2080,(R Z5848 u60 60),Z2080,Z2080⟩,⟨Z3353,Z7538,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z745 71),(R Z4940 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1562,Z5502,Z1562,Z1562⟩,⟨(R u43 Z2418 43),(R Z6847 u28 28),(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3665,Z7790,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z771,(R Z4946 u78 78),Z771,Z771⟩,⟨Z1579,(R Z5509 u96 96),Z1579,Z1579⟩,⟨(R u44 Z2461 44),Z6855,(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4320 u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z948 84),(R Z5046 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u43 Z1767 43),(R Z5634 u96 96),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R u116 Z2700 116),Z7017,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4699,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),(R Z5310 u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5716,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7294,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u44 Z555 44),(R Z4830 u96 96),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5411,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u57 Z2089 57),Z5853,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,Z7581,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3988,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z809 u96 96),(R Z4967 u78 78),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5536,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2522 57),Z6894,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z269,Z4419,Z269,Z269⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5218,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u44 Z1823 44),Z5653,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2735,Z7069,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z427 65),(R Z4746 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1177,(R Z5345 u96 96),Z1177,Z1177⟩,⟨(R u7 Z1990 7),(R Z5766 u60 60),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),(R Z7367 u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4857 u60 60),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1391,(R Z5436 u96 96),Z1391,Z1391⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6713,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3427,(R Z7647 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4076 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z869,(R Z4997 u78 78),Z869,Z869⟩,⟨Z1712,(R Z5579 u60 60),Z1712,Z1712⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6923,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z319 71),Z4471,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1062,Z5255,Z1062,Z1062⟩,⟨(R u116 Z1863 116),Z5680,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2828,(R Z7155 u111 111),Z2828,Z2828⟩⟩,⟨⟨Z469,(R Z4786 u96 96),Z469,Z469⟩,⟨Z1235,Z5367,Z1235,Z1235⟩,⟨Z2041,(R Z5784 u60 60),Z2041,Z2041⟩,⟨(R u121 Z3057 121),Z7438,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4887 u60 60),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1461,(R Z5462 u60 60),Z1461,Z1461⟩,⟨(R u44 (R u43 Z2244 43) 44),(R Z6754 u28 28),(R u44 (R u43 Z2244 43) 44),(R u44 (R u43 Z2244 43) 44)⟩,⟨Z3496,Z7713,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4243,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z904 84),(R Z5029 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1746,(R (R Z5606 u60 60) u96 96),Z1746,Z1746⟩,⟨(R u116 Z2647 116),Z6964,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4581 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5287,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1905,(R Z5696 u60 60),Z1905,Z1905⟩,⟨Z2860,Z7227,Z2860,Z2860⟩⟩,⟨⟨Z514,Z4809,Z514,Z514⟩,⟨(R u121 Z1277 121),(R Z5395 u60 60),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2068,Z5836,Z2068,Z2068⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7491 u28 28),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4923 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5490,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2339,(R Z6808 u28 28),Z2339,Z2339⟩,⟨Z3550,(R (R Z7760 u28 28) u111 111),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3753,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z777,(R Z4951 u78 78),Z777,Z777⟩,⟨Z1597,(R Z5516 u96 96),Z1597,Z1597⟩,⟨(R (R (R (R Z2501 u108 108) u110 110) u111 111) u128 128),(R Z6866 u111 111),(R (R (R (R Z2501 u108 108) u110 110) u111 111) u128 128),(R (R (R (R Z2501 u108 108) u110 110) u111 111) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4368,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z997 84),(R (R Z5054 u60 60) u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u43 Z1779 43),(R Z5638 u96 96),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u116 Z2704 116),Z7038,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z387,(R Z4716 u60 60),Z387,Z387⟩,⟨(R u7 Z1148 7),Z5317,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1957,(R Z5736 u60 60),Z1957,Z1957⟩,⟨(R u116 Z2910 116),Z7299,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u44 Z564 44),(R (R Z4836 u60 60) u96 96),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1373,(R Z5415 u60 60),Z1373,Z1373⟩,⟨(R u121 Z2115 121),Z5857,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3380,(R Z7591 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4020,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R (R Z4979 u78 78) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),(R Z5549 u60 60),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z6900,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z289,(R Z4437 u96 96),Z289,Z289⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5225,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1831,Z5658,Z1831,Z1831⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7073,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z436,Z4769,Z436,Z436⟩,⟨Z1196,(R Z5349 u96 96),Z1196,Z1196⟩,⟨(R u7 Z1996 7),Z5771,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7380 u111 111),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z599,(R Z4866 u60 60),Z599,Z599⟩,⟨Z1423,(R (R Z5441 u60 60) u96 96),Z1423,Z1423⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z6719,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3445,Z7659,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4111 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z883,(R Z5001 u78 78),Z883,Z883⟩,⟨Z1718,(R Z5586 u60 60),Z1718,Z1718⟩,⟨Z2613,Z6927,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z324 71),Z4490,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1072,Z5263,Z1072,Z1072⟩,⟨Z1876,Z5684,Z1876,Z1876⟩,⟨Z2834,Z7181,Z2834,Z2834⟩⟩,⟨⟨Z481,Z4794,Z481,Z481⟩,⟨(R u57 Z1245 57),Z5372,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2046,(R Z5788 u60 60),Z2046,Z2046⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7448 u28 28),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z654,Z4891,Z654,Z654⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5469,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u44 (R u43 Z2251 43) 44),(R Z6769 u28 28),(R u44 (R u43 Z2251 43) 44),(R u44 (R u43 Z2251 43) 44)⟩,⟨Z3503,(R Z7736 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4251,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z910,(R (R Z5034 u60 60) u78 78),Z910,Z910⟩,⟨Z1752,(R Z5613 u96 96),Z1752,Z1752⟩,⟨Z2655,Z6985,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z340 7),Z4637,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u94 Z1107 94),Z5294,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1919,(R Z5700 u60 60),Z1919,Z1919⟩,⟨Z2865,(R Z7248 u28 28),Z2865,Z2865⟩⟩,⟨⟨Z531,(R Z4813 u96 96),Z531,Z531⟩,⟨Z1288,Z5399,Z1288,Z1288⟩,⟨Z2072,(R Z5841 u60 60),Z2072,Z2072⟩,⟨Z3321,(R Z7522 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z722 7),(R Z4927 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1554,Z5494,Z1554,Z1554⟩,⟨(R (R Z2346 u110 110) u125 125),Z6832,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3635,Z7771,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z782,(R Z4955 u78 78),Z782,Z782⟩,⟨(R Z1602 u96 96),Z5525,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z6886,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4383,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1001 84),Z5201,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1814,(R Z5642 u96 96),Z1814,Z1814⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7054,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4730 u60 60),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1163 71),Z5324,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5742,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z2939 57),(R Z7322 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z577,Z4842,Z577,Z577⟩,⟨Z1379,Z5423,Z1379,Z1379⟩,⟨(R u121 Z2128 121),Z5861,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3386,Z7597,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4044 u60 60),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z843 65),(R (R Z4988 u78 78) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),(R Z5564 u60 60),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),Z6905,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4447 u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1041,(R Z5239 u96 96),Z1041,Z1041⟩,⟨(R u116 Z1847 116),Z5664,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7097 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z453,Z4777,Z453,Z453⟩,⟨(R Z1205 u20 20),Z5355,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2013 71),Z5776,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3031 57),(R Z7408 u111 111),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z620,Z4878,Z620,Z620⟩,⟨Z1430,Z5448,Z1430,Z1430⟩,⟨(R u44 (R u43 Z2195 43) 44),Z6726,(R u44 (R u43 Z2195 43) 44),(R u44 (R u43 Z2195 43) 44)⟩,⟨Z3470,(R Z7690 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4116 u60 60) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z891 84),(R (R Z5010 u60 60) u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1726,(R Z5592 u96 96),Z1726,Z1726⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z6936 u28 28),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z328 71),Z4502,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1076,Z5270,Z1076,Z1076⟩,⟨Z1893,Z5688,Z1893,Z1893⟩,⟨Z2848,Z7195,Z2848,Z2848⟩⟩,⟨⟨(R Z488 u78 78),Z4798,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u57 Z1253 57),Z5378,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2054,(R Z5821 u60 60),Z2054,Z2054⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7458 u111 111),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4896 u60 60),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u94 Z1476 94),Z5481,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u44 Z2260 44),Z6786,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3519,(R Z7742 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4265,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z935,(R Z5038 u78 78),Z935,Z935⟩,⟨Z1757,(R Z5625 u96 96),Z1757,Z1757⟩,⟨Z2665,(R Z6996 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z344 7),(R Z4666 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u94 Z1116 94),Z5298,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1923,Z5704,Z1923,Z1923⟩,⟨Z2872,(R (R Z7254 u28 28) u111 111),Z2872,Z2872⟩⟩,⟨⟨(R Z544 u107 107),Z4820,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u94 Z1315 94),Z5403,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2077,(R Z5845 u60 60),Z2077,Z2077⟩,⟨Z3328,(R Z7530 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z736 71),(R Z4933 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1558,Z5498,Z1558,Z1558⟩,⟨(R u43 Z2407 43),(R Z6842 u28 28),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3649,(R Z7779 u111 111),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z4962 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1614,Z5529,Z1614,Z1614⟩,⟨(R u57 Z2515 57),Z6890,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z263,Z4408,Z263,Z263⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5210,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1818,(R Z5647 u96 96),Z1818,Z1818⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7060,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4739 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),(R Z5338 u60 60),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1981 7),(R Z5750 u60 60),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),Z7346,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z584,Z4846,Z584,Z584⟩,⟨Z1387,(R Z5429 u60 60),Z1387,Z1387⟩,⟨(R u44 Z2140 44),(R Z5868 u60 60),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3413,Z7617,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4067 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),(R Z4992 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1701 65),(R Z5570 u60 60),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2570,Z6918,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4463 u60 60) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1050,Z5250,Z1050,Z1050⟩,⟨(R u116 Z1854 116),Z5668,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2771 u125 125),(R Z7130 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z460,(R Z4782 u60 60),Z460,Z460⟩,⟨(R u84 Z1220 84),Z5359,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2030,Z5780,Z2030,Z2030⟩,⟨(R u121 Z3045 121),Z7423,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z641,Z4883,Z641,Z641⟩,⟨(R u84 Z1440 84),(R Z5452 u60 60),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u43 Z2202 43),Z6737,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3488,Z7698,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4204 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z899,(R Z5016 u78 78),Z899,Z899⟩,⟨Z1735,(R (R Z5596 u60 60) u96 96),Z1735,Z1735⟩,⟨(R u116 Z2642 116),Z6941,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4548 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1088,(R Z5275 u60 60),Z1088,Z1088⟩,⟨Z1899,Z5692,Z1899,Z1899⟩,⟨Z2854,(R Z7205 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R Z492 u78 78),Z4805,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u121 Z1270 121),Z5390,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2059,(R Z5830 u60 60),Z2059,Z2059⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7468,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z705,Z4902,Z705,Z705⟩,⟨Z1487,(R Z5486 u60 60),Z1487,Z1487⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6795,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3545,(R Z7749 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4305 u60 60),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z942 u20 20),(R Z5042 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1761,(R Z5629 u96 96),Z1761,Z1761⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7006 u111 111),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4683,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),Z5302,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1931,Z5710,Z1931,Z1931⟩,⟨Z2876,Z7273,Z2876,Z2876⟩⟩,⟨⟨Z548,(R Z4824 u60 60),Z548,Z548⟩,⟨(R u94 Z1331 94),Z5407,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2081,Z5849,Z2081,Z2081⟩,⟨Z3355,Z7539,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z748 71),(R Z4941 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1563,(R Z5504 u60 60),Z1563,Z1563⟩,⟨(R u43 Z2420 43),Z6848,(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3670,Z7798,Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38605 ok38605)
