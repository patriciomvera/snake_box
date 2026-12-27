import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit003456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2610896 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 16107724912) (lf 548869) (lf 548869)) (lf 7315234853) (lf 14966972615) (lf 62129856716849)) (node (lf 95117487743109) (lf 12550824083) (lf 51682885648454) (lf 1153060609606910172)) (node (lf 47832446984211) (lf 4094124085) (lf 1135030266232520908) (lf 3227973)) (node (lf 30239724216359) (lf 127008023109831) (lf 131407143297191) (lf 15033720928))) (node (node (node (lf 872488965) (lf 123159664394326) (lf 872488965) (lf 872488965)) (lf 7449485359) (lf 101553901350691461298487312) (lf 1153054011731607728)) (node (lf 6493974569610265067656) (lf 101716973625493) (lf 123709622509781) (lf 141304157634800)) (node (lf 1270064576834265106) (lf 103916332548268) (lf 123710025162959) (lf 3211615)) (node (lf 100617059360903) (lf 57179973926920) (lf 1925227) (lf 116559507521576))) (node (node (node (lf 1105927) (lf 15772467302) (lf 1105927) (lf 1105927)) (lf 3288719401) (lf 5839151123) (lf 2039929)) (node (lf 10403111059) (lf 105015777091751) (lf 14967070931) (lf 3244315)) (node (lf 855771900466610318) (lf 4161241136) (lf 141302345474257) (lf 3309935)) (node (lf 101716168335525) (lf 1925339) (lf 13429788191944845393964) (lf 126455917625396))) (node (node (node (lf 1122313) (lf 138555109113976) (lf 1122313) (lf 1122313)) (lf 132503030833297) (lf 119311307530437) (lf 16846119099)) (node (lf 5704425477) (lf 4228358203) (lf 68725987057741) (lf 3260715)) (node (lf 1351717) (lf 5704818693) (lf 15235326117) (lf 15771762704)) (node (lf 1433773) (lf 14832738445) (lf 69826572574799) (lf 136351656640566)))) (node (node (node (node (lf 9518817198302440767492) (lf 16913031292) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12685025453) (lf 16040714383) (lf 508967238012370992)) (node (lf 113809185431687) (lf 33538661720085) (lf 119311441748167) (lf 1153060608667254972)) (node (lf 14429642899) (lf 8389107771) (lf 69825498701915) (lf 3227975)) (node (lf 56627600613383) (lf 963883583311200390) (lf 130857387475110) (lf 1925283))) (node (node (node (lf 2483200005) (lf 131955757547606) (lf 2483200005) (lf 2483200005)) (lf 4228243471) (lf 132506252353741) (lf 1007667)) (node (lf 7674638256168252850312) (lf 828761849185206420) (lf 123159866687700) (lf 3162371)) (node (lf 119859250946194) (lf 8523341883) (lf 14967038159) (lf 3162467)) (node (lf 6715398561535624495238) (lf 745549) (lf 1007723) (lf 11275165736))) (node (node (node (lf 2617434119) (lf 15436071014) (lf 2617434119) (lf 2617434119)) (lf 26941055115281) (lf 14698602707) (lf 140754200232120)) (node (lf 14161240211) (lf 855785096552530086) (lf 16846119067) (lf 3178789)) (node (lf 999903581216882830) (lf 1597507) (lf 141302345441441) (lf 3219847)) (node (lf 101716168319113) (lf 6241787981) (lf 139104396091597) (lf 136351522422836))) (node (node (lf 1140924421) (lf 1466419) (lf 121510599237781) (lf 68727664902204)) (node (lf 46732801122309) (lf 4228341787) (lf 6241820749) (lf 3211569)) (node (lf 10773132750418740527108) (lf 117111747289221) (lf 15168209060) (lf 9664708624)) (node (lf 1433763) (lf 5436465223) (lf 110620845065368920025317422) (lf 14228676692)))) (node (node (node (node (lf 1597573) (lf 123159530176596) (lf 1597573) (lf 1597573)) (lf 15906218149) (lf 62128917192783) (lf 132507192107185)) (node (lf 927837190414786694) (lf 32988905898004) (lf 119311441649815) (lf 69827176546398)) (node (lf 14429905047) (lf 499757) (lf 69825364451415) (lf 3244363)) (node (lf 88859811084653856798556166) (lf 4765294601) (lf 62129454243881) (lf 16644333688))) (node (node (node (lf 10000343173) (lf 126458870415456) (lf 10000343173) (lf 10000343173)) (lf 12819243183) (lf 1080987069898670284) (lf 67076786634802)) (node (lf 1812127763) (lf 34638307680279) (lf 1794139) (lf 3252619)) (node (lf 50579279872012) (lf 69823216705591) (lf 6510329948) (lf 3178861)) (node (lf 26940786663461) (lf 1695949) (lf 2056427) (lf 138549740404776))) (node (node (node (lf 11208302727) (lf 16644923512) (lf 11208302727) (lf 11208302727)) (lf 7583703081) (lf 1744981) (lf 8389615707)) (node (lf 3556941843) (lf 855784546461073558) (lf 68725987057755) (lf 3211559)) (node (lf 303139) (lf 811075) (lf 9445746397716005191840) (lf 98965710602256)) (node (lf 828755251310133384) (lf 7315628109) (lf 16980484269) (lf 13087719478))) (node (node (lf 139273) (lf 3959873587) (lf 990910679573217428) (lf 141304224768221)) (node (lf 116558232961156) (lf 16845873339) (lf 123709890978005) (lf 3227955)) (node (lf 99517145063557) (lf 1630279) (lf 61029942616135) (lf 12080930868)) (node (lf 1925307) (lf 7449731143) (lf 132507192058031) (lf 15033983072)))) (node (node (node (node (lf 1335443) (lf 131955623329876) (lf 1335443) (lf 1335443)) (lf 8707709976289488437388) (lf 53331750395921) (lf 1153054011731837136)) (node (lf 44533509398537) (lf 103915996995733) (lf 999917878962176150) (lf 141304224751857)) (node (lf 1476558856) (lf 8389107765) (lf 12913288357932669026382) (lf 3178833)) (node (lf 127005338443943) (lf 7046995977) (lf 8121098345) (lf 98967321215016))) (node (node (node (lf 13221601413) (lf 136354475212896) (lf 13221601413) (lf 13221601413)) (lf 16040452263) (lf 5839167571) (lf 1859795)) (node (lf 10134659219) (lf 30239925518358) (lf 14967087323) (lf 3350935)) (node (lf 12819112091) (lf 12819292335) (lf 141302345490641) (lf 3162479)) (node (lf 468396903785332744) (lf 1695939) (lf 62129722466349) (lf 13087703092))) (node (node (node (lf 11208417415) (lf 1925246) (lf 11208417415) (lf 11208417415)) (lf 132503030849705) (lf 46734747664404) (lf 8255135803)) (node (lf 172037) (lf 136901614280873) (lf 8389369947) (lf 3326247)) (node (lf 1351843) (lf 1859779) (lf 1859683) (lf 116557896908816)) (node (lf 483373) (lf 14832738501) (lf 1957999) (lf 126456051843126))) (node (node (lf 92918464454789) (lf 12550840499) (lf 1761367) (lf 141304224653533)) (node (lf 5838659603) (lf 12550824091) (lf 139103322218709) (lf 3277119)) (node (lf 11611185285) (lf 5839052807) (lf 468430992672604198) (lf 1335363)) (node (lf 4094042157) (lf 4058707078566841466894) (lf 1076488969238724782) (lf 1925187))))) (node (node (node (node (node (lf 155655) (lf 16643981379) (lf 155655) (lf 155655)) (lf 4094009357) (lf 16040714439) (lf 508967238281003088)) (node (lf 112709673787525) (lf 6863008549520194945170) (lf 51682885648406) (lf 1153060609606910140)) (node (lf 47832446984199) (lf 499771) (lf 1135028616763703500) (lf 3293509)) (node (lf 56628003282983) (lf 118211393151111) (lf 130857387704518) (lf 15436374118))) (node (node (node (lf 1409359877) (lf 126458199326806) (lf 1409359877) (lf 1409359877)) (lf 4228243495) (lf 132506252353743) (lf 1153054011597390000)) (node (lf 7674566190327676371080) (lf 103915996881045) (lf 136903762043093) (lf 141304157634784)) (node (lf 12550627475) (lf 138551150198956) (lf 15101321431) (lf 3277151)) (node (lf 127005875364007) (lf 57179973910536) (lf 893035) (lf 117659019165736))) (node (node (node (lf 1543577607) (lf 131956831289446) (lf 1543577607) (lf 1543577607)) (lf 62125695688745) (lf 14430150867) (lf 141303956054201)) (node (lf 12013723795) (lf 101717107859607) (lf 16846151899) (lf 3277083)) (node (lf 999887088542466190) (lf 507964) (lf 141302345474209) (lf 3342703)) (node (lf 101716705222823) (lf 1053962173398220994) (lf 16980517101) (lf 12080472116))) (node (node (node (lf 2751537159) (lf 16644030584) (lf 2751537159) (lf 2751537159)) (lf 132503030800529) (lf 121510330785989) (lf 1135045110511911098)) (node (lf 5704687637) (lf 4094124083) (lf 6510321741) (lf 3309867)) (node (lf 29140078370853) (lf 46734412128261) (lf 15906414757) (lf 131951059927056)) (node (lf 1417379) (lf 15906480269) (lf 69826572574767) (lf 138550679928886)))) (node (node (node (node (lf 1106053) (lf 1032259) (lf 1106053) (lf 1106053)) (lf 15906250925) (lf 1712209) (lf 508966138500743216)) (node (lf 11745239183) (lf 32988906012708) (lf 119311441748119) (lf 69827243663455)) (node (lf 118209782145171) (lf 4094074925) (lf 53332690001999) (lf 3342663)) (node (lf 56628540203047) (lf 1035941177349128326) (lf 1071983720075411622) (lf 16107044899))) (node (node (node (lf 4630683653) (lf 136353804124246) (lf 4630683653) (lf 4630683653)) (lf 7449600047) (lf 123709085556881) (lf 811091)) (node (lf 7674638256168252833928) (lf 846776247694688404) (lf 136354006221012) (lf 3187075)) (node (lf 4093812749) (lf 4228309039) (lf 1843297) (lf 3228003)) (node (lf 8486285992611741450374) (lf 647235) (lf 1941739) (lf 15771959336))) (node (node (node (lf 4764917767) (lf 16107044971) (lf 4764917767) (lf 4764917767)) (lf 3288702993) (lf 14430134419) (lf 16711876792)) (node (lf 7748434236364146507923) (lf 855785096552530070) (lf 9224371956933029675162) (lf 3227941)) (node (lf 15100813457) (lf 565315) (lf 141302345375905) (lf 3277179)) (node (lf 6789194545579406164104) (lf 7315529805) (lf 139104396091565) (lf 138550545711156))) (node (node (lf 2751537157) (lf 3691421747) (lf 119311307415701) (lf 68727664771132)) (node (lf 117110136283283) (lf 12819341499) (lf 8389369941) (lf 3244337)) (node (lf 99517413531813) (lf 13758931077) (lf 129757540286628) (lf 11274616867)) (node (lf 1532079) (lf 6376005711) (lf 110621361578709332567638062) (lf 14362001475)))) (node (node (node (node (lf 1204359) (lf 126458065109076) (lf 1204359) (lf 1204359)) (lf 12684992653) (lf 6510223437) (lf 141303419363505)) (node (lf 1187857) (lf 101716973740197) (lf 122609976631495) (lf 69827176546366)) (node (lf 118209782145159) (lf 8389107757) (lf 69825364418639) (lf 3260747)) (node (lf 88859811120685952352403462) (lf 5436399625) (lf 8121032807) (lf 16912769148))) (node (node (node (lf 11074084997) (lf 15033262176) (lf 11074084997) (lf 11074084997)) (lf 16040468655) (lf 1080978823360118928) (lf 2056419)) (node (lf 3422740499) (lf 34638307581975) (lf 6376104027) (lf 3260675)) (node (lf 50581561622548) (lf 69823216672815) (lf 6510329936) (lf 3244397)) (node (lf 26940786647049) (lf 1679555) (lf 1941613) (lf 11275321384))) (node (node (node (lf 13355786375) (lf 16912449643) (lf 13355786375) (lf 13355786375)) (lf 7583703057) (lf 51132995510293) (lf 8389615675)) (node (lf 5704425491) (lf 101717107974313) (lf 6510321755) (lf 3227943)) (node (lf 319523) (lf 1614019) (lf 9445746397716005126304) (lf 100065222246416)) (node (lf 828759099802173576) (lf 14027432133) (lf 15906480301) (lf 116560447045686))) (node (node (lf 2751602697) (lf 3691405331) (lf 972894631594852500) (lf 141304224768189)) (node (lf 116560313360516) (lf 12819325107) (lf 139103322218715) (lf 3277107)) (node (lf 12148088997) (lf 5839118407) (lf 61029808136231) (lf 12214255651)) (node (lf 1053944579064430754) (lf 5302181903) (lf 132507191861423) (lf 15435874371)))) (node (node (node (node (lf 1597587) (lf 136353669906516) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 7584096337) (lf 1153054011731837104)) (node (lf 360314359609655304) (lf 99517816152213) (lf 972895731106496662) (lf 141304224751841)) (node (lf 180232) (lf 8389107757) (lf 12913288357382577635406) (lf 3211601)) (node (lf 100616656707719) (lf 57179973926980) (lf 66528037642281) (lf 100066832859176))) (node (node (node (lf 11074183301) (lf 138553498501216) (lf 11074183301) (lf 11074183301)) (lf 16040583343) (lf 6107603027) (lf 1859763)) (node (lf 10403094675) (lf 34088551759894) (lf 14832853203) (lf 3178765)) (node (lf 10805764239) (lf 105015844192430) (lf 141302345490593) (lf 3211631)) (node (lf 468400752277372936) (lf 1794255) (lf 68726792233005) (lf 116560312827956))) (node (node (node (lf 13355901063) (lf 136355548954736) (lf 13355901063) (lf 13355901063)) (lf 132503030849681) (lf 414377900465750036) (lf 114248139091603012690067514)) (node (lf 434197) (lf 101717040857256) (lf 53332555767885) (lf 3162411)) (node (lf 1368227) (lf 1613893) (lf 13060772241828601151522) (lf 117657408552976)) (node (lf 483375) (lf 15906480325) (lf 69826572574823) (lf 12214689846))) (node (node (lf 92368171745412) (lf 12148170899) (lf 52232641470535) (lf 141304224653501)) (node (lf 3691175943) (lf 16845856923) (lf 139103322218701) (lf 3326271)) (node (lf 12148056197) (lf 6912794631) (lf 495453140528185382) (lf 1597603)) (node (lf 7315267629) (lf 14027448519) (lf 1974385) (lf 1597547))))) (node (node (node (node (node (lf 548871) (lf 16644595832) (lf 548871) (lf 548871)) (lf 7315365933) (lf 13893165199) (lf 508967238281003056)) (node (lf 112161729912964) (lf 1482805) (lf 47834259308566) (lf 1153060609606779068)) (node (lf 10256777044238822162438) (lf 8389107771) (lf 1826911) (lf 3342661)) (node (lf 30239321546759) (lf 127007486173319) (lf 130857387704486) (lf 1925155))) (node (node (node (lf 2483101701) (lf 14362173526) (lf 2483101701) (lf 2483101701)) (lf 3154436111) (lf 123709085573265) (lf 1007715)) (node (lf 7674638247921714299016) (lf 846777897163571364) (lf 136904298930391) (lf 141304157569248)) (node (lf 14698111123) (lf 1564735) (lf 15101321423) (lf 3318163)) (node (lf 127005338427527) (lf 647245) (lf 909419) (lf 123156577386536))) (node (node (node (lf 2617319431) (lf 136354877866086) (lf 2617319431) (lf 2617319431)) (lf 7583703087) (lf 14698586323) (lf 17181909208)) (node (lf 14161207443) (lf 105015642841255) (lf 14967070875) (lf 3293467)) (node (lf 999903581619568790) (lf 507952) (lf 141302345441489) (lf 3252619)) (node (lf 101716168335497) (lf 1679437) (lf 16175177933) (lf 15772057652))) (node (node (node (lf 73735) (lf 16912466044) (lf 73735) (lf 73735)) (lf 797232803100295312) (lf 117112149942421) (lf 2072701)) (node (lf 5704425477) (lf 8254890043) (lf 8389402717) (lf 3326251)) (node (lf 29139809902597) (lf 11953868503918561476612) (lf 15839543492) (lf 136349106503696)) (node (lf 1532077) (lf 8707854109071898083468) (lf 69826438291535) (lf 12214845494)))) (node (node (node (node (lf 1204357) (lf 1597566) (lf 1204357) (lf 1204357)) (lf 12684992677) (lf 6510223439) (lf 141303419363565)) (node (lf 13892722831) (lf 32988906012692) (lf 122610110881991) (lf 69827243663423)) (node (lf 12282159239) (lf 499765) (lf 69825498701911) (lf 3162443)) (node (lf 56628540137479) (lf 5436399685) (lf 66528037642343) (lf 16107462768))) (node (node (node (lf 4630814725) (lf 138552827412566) (lf 4630814725) (lf 4630814725)) (lf 4058562945784431820814) (lf 132505178579089) (lf 811059)) (node (lf 1204243) (lf 846777897163456660) (lf 136354476007638) (lf 3195139)) (node (lf 6241624085) (lf 8523341879) (lf 53332690051153) (lf 3309923)) (node (lf 8486322024707295297670) (lf 745539) (lf 1958123) (lf 131952670539816))) (node (node (node (lf 4765048839) (lf 16108052592) (lf 4765048839) (lf 4765048839)) (lf 7583703085) (lf 14698569875) (lf 2056315)) (node (lf 1220629) (lf 828762948696850582) (lf 1810525) (lf 3309861)) (node (lf 15033704592) (lf 581699) (lf 9445746397716005191888) (lf 10939924496)) (node (lf 828759099802173604) (lf 6241755205) (lf 132507057627309) (lf 12080627764))) (node (node (lf 73733) (lf 3959857203) (lf 121510330671253) (lf 68726725247036)) (node (lf 117110136283269) (lf 12685107379) (lf 8389369933) (lf 3326257)) (node (lf 95119098552453) (lf 14295801989) (lf 15839297700) (lf 11275624488)) (node (lf 1925295) (lf 7449747535) (lf 110621361574202983892762670) (lf 14362894422)))) (node (node (node (node (lf 1335431) (lf 14227955796) (lf 1335431) (lf 1335431)) (lf 15906349229) (lf 7583965261) (lf 141303419347153)) (node (lf 26939175837705) (lf 101716973740181) (lf 118211661586583) (lf 69827176415294)) (node (lf 1543675913) (lf 1024061) (lf 105785658228184424664186958) (lf 3293515)) (node (lf 100617059377319) (lf 7047012361) (lf 66527500754985) (lf 1032227))) (node (node (node (lf 13221568645) (lf 15772418144) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 1080987069898670224) (lf 2056403)) (node (lf 5570224147) (lf 34088551858214) (lf 8255152219) (lf 3293443)) (node (lf 50581561622540) (lf 11732696719070832541742) (lf 6510313552) (lf 3309933)) (node (lf 216195324652584968) (lf 1794253) (lf 68727060930637) (lf 100067638165556))) (node (node (node (lf 11208351879) (lf 16913358972) (lf 11208351879) (lf 11208351879)) (lf 91882494582086001678942224) (lf 50583239802948) (lf 8523833435)) (node (lf 5704425491) (lf 136901614297269) (lf 68725718605909) (lf 3260711)) (node (lf 417827) (lf 1630403) (lf 9445746397715736690848) (lf 9664225296)) (node (lf 828759099802157192) (lf 14832771277) (lf 139104127393965) (lf 117659958689846))) (node (node (lf 335881) (lf 92484965266054652776169490) (lf 990909030104334484) (lf 139105067180253)) (node (lf 1237015) (lf 12819325083) (lf 139103053766869) (lf 3309875)) (node (lf 11342749829) (lf 6912860231) (lf 495453140528414790) (lf 12215148598)) (node (lf 1417261) (lf 7449862223) (lf 131407143362735) (lf 15436636262)))) (node (node (node (node (lf 873787397950718084) (lf 138552693194836) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719399) (lf 6510223377) (lf 1085498367919390896)) (node (lf 88520417992845) (lf 103916265447589) (lf 999917878962077846) (lf 141304224686305)) (node (lf 163848) (lf 139100906021045) (lf 123710025195735) (lf 3293521)) (node (lf 127005875314855) (lf 43985163288584) (lf 7584161833) (lf 11274838056))) (node (node (node (lf 13221666949) (lf 15033417824) (lf 13221666949) (lf 13221666949)) (lf 16040452239) (lf 5704933395) (lf 1728691)) (node (lf 12013707411) (lf 101717107957927) (lf 16846135515) (lf 3244301)) (node (lf 14966595727) (lf 4228358193) (lf 123709890961617) (lf 3244399)) (node (lf 468400752277356552) (lf 1925327) (lf 13429788193594314408012) (lf 117659824472116))) (node (node (node (lf 13356032135) (lf 138554572243056) (lf 13356032135) (lf 13356032135)) (lf 97318390276241) (lf 50583239688212) (lf 16980599003)) (node (lf 696341) (lf 136351858475176) (lf 68725987057749) (lf 3195179)) (node (lf 1466531) (lf 5704884293) (lf 1892579) (lf 123154966773776)) (node (lf 876603) (lf 13758931085) (lf 62129856897103) (lf 15772074038))) (node (node (lf 1155085) (lf 12550856883) (lf 52232641470487) (lf 141304224522429)) (node (lf 5838659591) (lf 9224227824150620029082) (lf 139103053717709) (lf 3350935)) (node (lf 6641602578041397330052) (lf 56630687883271) (lf 495452590436827174) (lf 14228414548)) (node (lf 4094009381) (lf 14966989007) (lf 62129856946257) (lf 1925315))))) (node (node (node (node (node (lf 548883) (lf 16912449603) (lf 548883) (lf 548883)) (lf 11879686309) (lf 16040845519) (lf 508967238280806448)) (node (lf 9731956871) (lf 33538661834773) (lf 51682885550102) (lf 1139548160517701820)) (node (lf 12282159251) (lf 68723570860085) (lf 53332690034775) (lf 3211591)) (node (lf 56628540153895) (lf 127008023044231) (lf 127008761233574) (lf 1335403))) (node (node (node (lf 4630585349) (lf 15772336214) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 132505178595473) (lf 1007699)) (node (lf 7674638256168252850316) (lf 846777897163571348) (lf 136904298930389) (lf 141303889133792)) (node (lf 14698373275) (lf 4228341815) (lf 14967070935) (lf 3342687)) (node (lf 127005875298439) (lf 630851) (lf 876643) (lf 126455112319016))) (node (node (node (lf 4764803079) (lf 138553901154406) (lf 4764803079) (lf 4764803079)) (lf 3288703017) (lf 14295916691) (lf 17181909176)) (node (lf 12013756563) (lf 100617327796375) (lf 14698569883) (lf 3326235)) (node (lf 999903581619536014) (lf 491568) (lf 123709622460577) (lf 3187075)) (node (lf 101716705222821) (lf 5436448837) (lf 16175177901) (lf 131953475846196))) (node (node (lf 2751537159) (lf 1080961229026328744) (lf 121510599237829) (lf 68727664902236)) (node (lf 5704687637) (lf 4228341811) (lf 68725718556749) (lf 3178801)) (node (lf 10773096719422698307588) (lf 14295867589) (lf 15839543460) (lf 138548129792016)) (node (lf 1925293) (lf 1695823) (lf 69826438291503) (lf 14227767363)))) (node (node (node (node (lf 1335429) (lf 117661971955796) (lf 1335429) (lf 1335429)) (lf 11611185293) (lf 7583965263) (lf 132507192107217)) (node (lf 13892706439) (lf 29140413874196) (lf 122610110881943) (lf 69826438225983)) (node (lf 14429642887) (lf 8389107765) (lf 69825498701903) (lf 3195211)) (node (lf 88858040197222780681601030) (lf 7047012421) (lf 7584161895) (lf 16643981347))) (node (node (node (lf 9463472261) (lf 14362329174) (lf 9463472261) (lf 9463472261)) (lf 11879702695) (lf 132506252353681) (lf 679987)) (node (lf 1543675923) (lf 1499191) (lf 136354476007636) (lf 3227907)) (node (lf 32987093827596) (lf 8523341871) (lf 53332622934096) (lf 3342691)) (node (lf 1384489) (lf 12175328519692063703106) (lf 1925347) (lf 136350717116456))) (node (node (node (lf 10134560903) (lf 16643981419) (lf 10134560903) (lf 10134560903)) (lf 3288670225) (lf 8043744303020015894674) (lf 8523849851)) (node (lf 172051) (lf 855785096552431766) (lf 53332555817045) (lf 3326245)) (node (lf 1335331) (lf 680003) (lf 8302034753247350751392) (lf 92368640737296)) (node (lf 792726454291169416) (lf 7315497029) (lf 16980484301) (lf 12214362166))) (node (node (lf 2751602697) (lf 3557187603) (lf 990910679573217476) (lf 141304224768237)) (node (lf 98966046916740) (lf 12685107355) (lf 105181121531399715726983244) (lf 3195187)) (node (lf 11611218085) (lf 954875284410613892) (lf 1892455) (lf 12080021539)) (node (lf 1532067) (lf 6375989319) (lf 132507192058063) (lf 15033172035)))) (node (node (node (node (lf 1597575) (lf 15772319828) (lf 1597575) (lf 1597575)) (lf 15906218125) (lf 62128917192781) (lf 141303419347121)) (node (lf 44533509398541) (lf 103915996995749) (lf 999917878962176198) (lf 69826371108926)) (node (lf 180244) (lf 68723570810925) (lf 12913153249393756520526) (lf 3342667)) (node (lf 96218610196615) (lf 5436383241) (lf 7047274537) (lf 1335422))) (node (node (node (lf 11074117765) (lf 131956428636256) (lf 11074117765) (lf 11074117765)) (lf 11745419407) (lf 1728595) (lf 2056371)) (node (lf 3025491222364862709779) (lf 34088551858198) (lf 6376087635) (lf 3326211)) (node (lf 50581561573388) (lf 12819325111) (lf 141302345490649) (lf 3342701)) (node (lf 468400752277372964) (lf 1925325) (lf 68727060930605) (lf 12080144436))) (node (node (node (lf 13355835527) (lf 1032299) (lf 13355835527) (lf 13355835527)) (lf 97318524493969) (lf 50583239802900) (lf 8523833403)) (node (lf 46732801122323) (lf 136901614297257) (lf 6241869909) (lf 3309863)) (node (lf 811043) (lf 1728707) (lf 9445746396616225063072) (lf 13087408144)) (node (lf 385069) (lf 15906513101) (lf 9298240007368015970476) (lf 123157516910646))) (node (node (lf 92918464454791) (lf 12282405043) (lf 990910679573102740) (lf 139105067180221)) (node (lf 3691175955) (lf 16845889723) (lf 123709890928845) (lf 3211583)) (node (lf 12148121765) (lf 6912925767) (lf 495453140528414758) (lf 548899)) (node (lf 3288703013) (lf 7449731087) (lf 1080995317913600174) (lf 876611)))) (node (node (node (node (lf 1089541) (lf 14228111444) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 7583965201) (lf 9445818464107209818288)) (node (lf 97317584773263) (lf 103916265447573) (lf 999917328870719638) (lf 141303956250849)) (node (lf 1269787) (lf 139100905971885) (lf 15101321435) (lf 3277149)) (node (lf 127004935774343) (lf 57179302821896) (lf 8121032745) (lf 13087604776))) (node (node (node (lf 13221798021) (lf 15435915366) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 6107619411) (lf 137454121795762)) (node (lf 14161191059) (lf 101717107957911) (lf 14832853147) (lf 3277079)) (node (lf 12819062927) (lf 4161241136) (lf 123709890961569) (lf 3285391)) (node (lf 97318121824421) (lf 1794243) (lf 13429734148749316948012) (lf 123157382692916))) (node (node (node (lf 7305658333200028598407) (lf 16107159664) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030833321) (lf 121510599237843) (lf 16980598971)) (node (lf 3556941829) (lf 136351858458792) (lf 6510321749) (lf 3244331)) (node (lf 1859747) (lf 5167947781) (lf 15906660517) (lf 9664552976)) (node (lf 10994736881380318609442) (lf 15906611405) (lf 62129856897071) (lf 131953610063926))) (node (node (lf 9887797121270329483268) (lf 12282388627) (lf 52232641372183) (lf 139104127525053)) (node (lf 5838921751) (lf 1548349) (lf 1008927827197329612) (lf 3178821)) (node (lf 1368103) (lf 98531217821735768159698950) (lf 127008828350631) (lf 14362632278)) (node (lf 3020201997) (lf 16040730831) (lf 62129856946225) (lf 16107044931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x120232dc5a90cb5 0x38c08b486786ee 0x21ae13b82ca90d3 0x120a436c64f0d29) (w 0x189c22a486f8872 0x189c34a48718cce 0x21d6071828c90e7 0xddc243487784d6)) (q (w 0x21ee31d858490f3 0x1a4a43ec0ff022d 0x224052487f8bb6 0x1a02044c3c3010a) (w 0x220e32e88818b86 0x120a442c629056d 0x9ac15b48878c5e 0x222e21c84569113))) (q (q (w 0xc34446c0db0519 0x4a2448c62f111f 0x1b52449c27f04fa 0x170c3e546d58e7e) (w 0x170c40e48958f8e 0x1d2438748979032 0x226e2c686089133 0x1a4244ec5c30ac9)) (q (w 0x2286240889f8c4e 0x7ca451c32d0d29 0x89415a48a582d6 0x9ac14742258452) (w 0x9b434883348453 0x170c34448a78c52 0x1b8c39287149153 0xb32455c1df075e)))) (q (q (q (w 0x9ec15348ad8336 0x3ac00e48af81d6 0xfcc1fb88a09163 0xfde19282ca87e7) (w 0x1b960ef86b90dc9 0x20163c888050039 0x14ca459c5c90d11 0x65416748b58a1a)) (q (w 0x22e616c8646916f 0x74245dc63d0935 0x116245ec15902b6 0x195434a48bf8872) (w 0x230e2e186189183 0x132a462c63d0599 0x13ec2a648c78cba 0x232e31784589193))) (q (q (w 0x17e2371c6e303bd 0xf641e148cd8806 0x97c31148cf8972 0x21cc24148d18b96) (w 0x574166877491a7 0x7ac14148d582b6 0x23661b6801c91af 0x139446dc3190cd5)) (q (w 0x22c607688b091bb 0xcb446fc2510689 0x238e2d9856691c3 0x11c2472c36d08e5) (w 0x198a467c473119e 0x239e0f681eb0986 0x42400e80ed11c9 0x19aa472c44306aa))))) (q (q (q (q (w 0xf5c2b248e98c9e 0x23b621888eb87a6 0x11ba477c32d0689 0x19c41e188f186ce) (w 0x23d619682b491e7 0xa2a47bc30f11d1 0xf6c2eb48f984d6 0x18fc338847091f7)) (q (w 0x1aec3a386da91fb 0x18fa35dc07f03be 0x33414848ff8cc2 0x240e18c828a9203) (w 0xa32482c6290cd5 0x143424049078c5e 0x242e20d85329213 0x2e400e490d8a1a))) (q (q (w 0x11bc2388499007a 0x243e22184bd0986 0x1cea488c2bd05b5 0x17a4489c3af1132) (w 0x228a48bc32f122b 0x246e47a89198c52 0xc341a3491d8a1a 0x248613582b4923f)) (q (w 0x1b7c491c7450d5d 0xd6c2b249258012 0x15a410885d6924f 0x8440ea49298aca) (w 0xab2495c5d70416 0x159c2b4867b08d6 0xc7c0f9492d82e6 0x24c6153892f863a)))) (q (q (q (w 0x1c42499c3710735 0x248e1d780091246 0x24d616588930291 0x198a49bc5b30cd1) (w 0x9fc31f82cb05ee 0x24ee17d86629273 0x24f613d863f0196 0xaa249fc4e50a69)) (q (w 0xdb449448a5914a 0x250e13b82a89283 0x24224a2c5b30ac9 0xd6c22a49478872) (w 0xbe417981489293 0x252e13c81f285e7 0x18fa4a6c5cf0acd 0x2546140894f8cbe))) (q (q (w 0xcea4a9c1730acd 0x50e0a3814305ea 0x32a35bc6b90d6d 0x185c47d46b984f6) (w 0x159c0ea85690416 0x117247dc2d902e6 0x238c3334955819a 0x18fc326866691c7)) (q (w 0xcdc10681f292af 0x9dc43582a9054e 0x256e13e863e92b3 0x257e224895d8cc2) (w 0x2442493c92708a9 0x9f40f949118526 0x258e327866692c3 0x18fa4b2c32d1241)))))) (q (q (q (q (q (w 0x39c22b49678cba 0x193c4a2866692d3 0x25b61ad856892d7 0x18a415a496f88aa) (w 0x25ce2e783c292e3 0xd1a4bac41d0a69 0x8fc1a3497784a2 0x25ee26e853092f3)) (q (w 0x115c071862f051d 0x25fe20d853492fb 0x186c1fd85cd0785 0x18622e6c3550c42) (w 0x1912105c6210416 0xc3c1a149818946 0x26160bf82ba9307 0x6a24c3c30f068d))) (q (q (w 0x1ef24c4c22f0386 0x70c0d482d5130e 0x262e0ad8621047e 0x6a416c89650f79) (w 0x26360bf815b0faa 0x263e2ce82510375 0x6743d1899180ea 0x5fc4c58829131a)) (q (w 0x167420d83a09317 0x20a44c9c075131b 0x8bc0cc86210f46 0x20bc1c483fb1316) (w 0x160402e837106aa 0x26561b889929317 0x1e6a4cbc0ff090d 0x9ac15c4999932a)))) (q (q (q (w 0x265a4cec0ff1337 0x26863ef899f8a1a 0x18844d1c91d0fbd 0x26961aa838907f6) (w 0x8bc4d2891d1331 0x1740bf815b0352 0x269e2db86689333 0x120421b893b0c7d)) (q (w 0xeec1de84010292 0x19941b883550712 0xb0c15e8389080a 0xd5428689990582) (w 0x16044c5857f00ba 0x26a606d811c9277 0x8bc0d482d50f9a 0x6ea4d5c15b0c42))) (q (q (w 0x26ac42f49ad8b3a 0xe241fd8075131e 0x5fc1aa893b0f66 0x217a49dc58100ba) (w 0xfec31089a5934a 0x19a24d5c3550712 0x26743e645ff8bfe 0x26ac4cec90d0fca)) (q (w 0x24ec0ce82d90386 0x160402e817f1316 0x1f4c4b287ba9277 0x262e0bf819d05b2) (w 0x18fc4d5c26911e9 0xf0c0a484c9135f 0x8bc310861b07ae 0x6a43e98237046a))))) (q (q (q (q (w 0xf5e40b817f02b6 0xf5c16a88dd0f75 0x5fc1aa898f1032 0x193c2bf858100ba) (w 0x207c4c587a100ea 0x2604244848d0922 0xf5e322893b0702 0x191a49dc0f50235)) (q (w 0x102c29a43d787ae 0x191c0e088e29317 0x13742bf87cd0c9e 0x26ce32788e29363) (w 0x26c44dac30f10ed 0x26cc3f249b19172 0x15fc32381c11362 0x224d8c19d09ba))) (q (q (w 0x238a357c6b10d5e 0xa34148862902c2 0x38c2bf84dd061e 0x18bc22b46b187ae) (w 0x132406548e389ba 0x18fc00e86631367 0x7ac14982a102f6 0x6a416d89b783da)) (q (w 0x26e6323866502b6 0x5f41da81e50cc5 0xb541b7863f0f8a 0x15944dc803f057a) (w 0x193c33385b30ace 0x21c24dcc66502b6 0x159c2b485b306b6 0x1f3416a81a9136e)))) (q (q (q (w 0x1144332815b1372 0x12a4244849109ba 0x15fc29583550c8a 0xf5c4d886b108a2) (w 0x46a358c64700ba 0x3fc24249b180de 0xdba4dcc439136f 0x18740bd89bb87a6)) (q (w 0x25ac33385b30ace 0x1374228864f05b6 0x26ee01f89ba92d7 0x23fa4dec5670c3a) (w 0x7cc1e189bf8892 0x27062d585c70b8a 0x27044dec9bd0ac9 0x56c4b581a3057a))) (q (q (w 0xfc0be496b88a2 0x159c2b282d5040e 0x25ac11786170352 0x14ac33286a502b6) (w 0x270e372874292d7 0x1ab24e2c0f5022d 0x17a4004873b0e92 0x55407d850f0b4a)) (q (w 0xad415d88a30d26 0x1741aa896a938f 0x1ac41c0857f0b02 0xad4317896e92d7) (w 0xb640e087b5065a 0x5fc46d896b033a 0x25ae26e864f0afe 0xd124b7c3cf0ccd))))))) (q (q (q (q (q (q (w 0x16fa4e4c6930442 0xebc38686ab0e62 0x68c4b082ca9397 0xb144e049cd82b6) (w 0x171c0ad81a3139a 0x6fc0d449c18b56 0x16cc2b389bd045e 0x1740ad83550cce)) (q (w 0x1144327857f0b02 0x14ac33286a509ba 0xed41db8938937b 0x159c01f801d06de) (w 0x27064e089398aca 0x192c2488489137a 0x15fc02e815b06aa 0x199435284510702))) (q (q (w 0x9dc15249bd8a56 0x274617b863e939f 0x56c0f989cd04fa 0x9ec00e49d38346) (w 0x275e0cc81f293ab 0x25ae358896b1379 0x192c24884891271 0xc94349493986aa)) (q (w 0x249649281de937b 0xdba4ecc0750741 0x159c2b4803507b6 0x24e24edc17311f6) (w 0x198c0f581a905aa 0x112c13d83b50c7e 0x159c01f801d06de 0x1740ad83550aca)))) (q (q (q (w 0x277616a89429273 0x263c3b1824f0369 0x25fc3d641b580ea 0xdbc1db893893bf) (w 0x15942b3803f02e6 0x9ec4ab493986aa 0xd540bd801d0896 0x255e2d9805d02b6)) (q (w 0x185405289750ed1 0x78411b822f0bae 0xf401c89dd0352 0x15a41ed836f006a) (w 0x24e42d589db12ae 0x199402e815b06aa 0x255e071897c9273 0x278603a898f0f8d))) (q (q (w 0x255c22e816112d9 0x18a4146495781c6 0x236c18780e313c7 0xa324f2c79911b7) (w 0x27a618789e784d6 0x1f344f5c4dd11b5 0x11442bf896b1272 0xe6a49cc6b109ba)) (q (w 0x1b7c0ef496b8836 0x27b631682b48dbf 0xeba4f7c075073d 0x5c44ea47118e22) (w 0x22924eac2ad054e 0x22962d8863705e2 0x19aa4f8c41d0ed1 0x27d622a89f38c4e))))) (q (q (q (q (w 0x27de432869910bd 0x7cc0d4865f12b5 0x1884105822f0386 0xb644ea420b82b6) (w 0x27e606680e30f9a 0x740f9844b12a1 0x11724a8c17502de 0xd6c4fc89fb89be)) (q (w 0x25442b385690cf6 0x21644c887b30332 0x5fc0ad835513ee 0x27e6432857f00ba) (w 0x15a4071835b13f5 0x191c45c81c10f9a 0x27fe4c8885e93fb 0x28060bf85670b86))) (q (q (w 0x82c2e189bb0ac9 0x1ecc500899110be 0x191c244885913fa 0xd5443289f90c8a) (w 0x15fc2c0805d02fe 0x8340be49bb88a2 0xdbc1ec8689053a 0x24424fcc565007e)) (q (w 0x56c4fc49118382 0x18fa4fcc1c108a2 0x173c1e1865d1222 0x191c1aa89f90b56) (w 0xe042bf86450912 0x27f6465828e93f3 0x2784500c0e30239 0x242c3d649e180ea)))) (q (q (q (w 0x38c4fe4a0393c2 0x12642828a02940b 0x5fc0e082d50586 0xf7403d80a49407) (w 0x1594503c03f07a6 0x23bc12787631413 0x1d3a505c9910fbe 0x1e6c47782531412)) (q (w 0x8dc1178a0b0f5a 0x19741e18a030352 0x56c1aa863f0b62 0x26ec1c0857f00ba) (w 0x70448886431272 0x280e0bf89f90d32 0x112c00e803f0ac9 0x1740ad83551406))) (q (q (w 0x11244b94a038afe 0x280c2d5866f0c7e 0xe042bf83551222 0x281c0a6491193f2) (w 0x280e01d82a692e7 0xf0c0a389730ac9 0x14ac31f866f0cba 0x9a415a49738f56)) (q (w 0x8d4117832d12e6 0x56c0d4879b046e 0xcc03d497382fe 0x137c06e845c9413) (w 0xf94506c35b1417 0x18fc338865d0786 0x10d40bc801d04fe 0x1eac29583550142)))))) (q (q (q (q (q (w 0x10d6108820f040e 0x32c228817701e5 0x9fc165813901e7 0x3ca09cc355003a) (w 0x9fc21a82cb027e 0x274c0bc801d0272 0x56c4c887ab12e6 0x2824246869902fe)) (q (w 0x244432584910912 0xe0449c89bb13f2 0x3ce1aa805d0afe 0x19bc0d488d70c7d) (w 0x5e42b2817b13a6 0x4e60ad800d007e 0x8dc1178a070369 0x19740d485650786))) (q (q (w 0x5dc31f89d30cde 0x4e400e89e104f6 0xd5407987ad109a 0x15fc02e817f02b6) (w 0x27e434c81610702 0x244432584890922 0x9ec4a781f281e7 0xdbc2b2413982d6)) (q (w 0xd544a883b70b56 0x11442bf805d02b6 0x3ce07981750332 0x4fe15286730c7d) (w 0x18fa0dac0dd0239 0xa0a179c65f05e6 0x25b44fd4435818e 0x3ce079857f01ba)))) (q (q (q (w 0x273a46bc0750369 0x1c43a7491185aa 0x1bc08e494f80ea 0x254616a886a80df) (w 0x11624b6c5d10acd 0x19744d7497386b6 0x26be30d85c90786 0xf542e682090d11)) (q (w 0x82e2ea805d0416 0x24f22e6c6290d29 0x7422581250176 0x8d44e38149003e) (w 0x18a40ad821b046e 0xaec07a88f504e6 0x11522eac32d02fe 0x276c0d4493d89b6))) (q (q (w 0x248428287cb0baa 0x5fc0ad856f1236 0xcb4403885508a2 0x1aa400449c78fc6) (w 0xd544e346a98d56 0x1aae4dd857f00ba 0x1f2c45c85d50351 0x1aac48d89210a0a)) (q (w 0x15bc1aa87e3065a 0x15fc02e817f02b6 0x17564dd880710aa 0x1d416a8a010f95) (w 0x12240ad89c08d57 0x1ec4355864b0922 0x1741aa85d5033a 0x21741c084510afe))))) (q (q (q (q (w 0x1aae4c987b08bab 0x1ec416c89210f95 0x1a944c8832d0c8e 0x17542fd817f0a56) (w 0x1aaa490c9bb0fc6 0x3cc2ea8921033a 0x115a079c3711272 0x26dc3f145d589be)) (q (w 0x192a355c43906e2 0x14ac490c2d50952 0x20b435580f308a2 0x137c44546ab81e6) (w 0x1f2c4ddc0e31273 0x1aae079882d0d56 0x121a4e0c4df0a61 0x38c44549c781ea))) (q (q (w 0x276e06e845693a7 0x19b24f0c5050a61 0x13744ed49f9862a 0x23d441749fb8872) (w 0x5fc3ea88e31403 0x248407986ab13f6 0x27ac3de84510a56 0x1aae07986ab13f6)) (q (w 0x1aaa471c0fb0235 0x15fc4ab46ab81ba 0x27ee4b287d492af 0x1f324abc4df12ad) (w 0x281e1b887bd128e 0x3d4504c0cd022d 0x284621c8484941f 0xc7c509c1771221)))) (q (q (q (w 0x3d44a8833703e6 0x21643f281a31422 0x10e406e887d1212 0x255c503815b06e2) (w 0x1752355c0f30d56 0x24843ea4a1581ba 0x14ac50a862f11ea 0x255c503845102fe)) (q (w 0x3ce07986ab105e 0x2622355c30d10ed 0x94448f492182b6 0x26261aa838892af) (w 0x281e3d189911051 0x285e1fd83810c42 0x1f4c4c889af1031 0x2604244881f0f42))) (q (q (w 0x5fc1aa8a171312 0x3cc2bf858100ba 0x26443d949af8c8a 0x11e40bf89991433) (w 0xfec31089a51333 0x68c4d784790712 0xd540f6822f0332 0x26962c0805d02fe)) (q (w 0xbbc4d7c2150641 0x18fc22f86850d02 0x17a419489c288bf 0x270e34886950456) (w 0x193432f81f303ea 0x217c286814908be 0x1004310884b0f16 0xef41f3840507f6)))))))) (q (q (q (q (q (q (q (w 0x15bc1aa84a90712 0x11e4322857f0a56 0xb0415e82c305aa 0x1740ad89a50352) (w 0x47222fc5810c8e 0x1b408e4a1b81be 0x117c4868a18943b 0x81c4b6445f82fe)) (q (w 0xe241fd88c304ce 0x287e02e847906aa 0x287a510c4371211 0x117c2c089a50afe) (w 0x18841fd838888bf 0x143442f4a1f86aa 0x287c1b887df132e 0xb640e1899d08f2))) (q (q (w 0x1740bf845f033a 0x207a22fc6470b02 0x1f4c3dd826b11ea 0x6744cec0f302fe) (w 0x2802511c64705b2 0x128c3ea87bd04d6 0x191422f817f1446 0x280632382d9033a)) (q (w 0x197c1e1820b03e5 0x264431f88190cba 0x1e8425483810912 0x5fc2958355102e) (w 0x6a415e857f0b02 0x20a2105c05d02b6 0x26241fd89911186 0x280410584a30f46)))) (q (q (q (w 0x1740bf89a508be 0x191c32280f30b02 0x117e4b287d28417 0x6744d2c9910f41) (w 0x20640bf899d1403 0x2676079820b0d32 0x5fc4ce82d91349 0x3cc10586991032)) (q (w 0x4e40b8801c933b 0x66447a8269027e 0x203c24489910f42 0x5fc0ad8355123a) (w 0x207c40b857f00ba 0x3cc10586991032 0x1f4a09cc99d0c96 0x20640bf81391402))) (q (q (w 0x4e6079820b0d32 0x1a6440c817f1401 0x1eec22f80f30416 0x3cc0bf881f0272) (w 0x5fc4fd87bc8273 0x1334238413f8a1a 0x7c41e1445f819a 0x30c27a84898506)) (q (w 0x11cc47e847107b2 0x13d4244863e933b 0xf4237867109fa 0x12644ce80b9003a) (w 0xd541c084a30886 0x12262bf805d02b6 0x281a09fc505027e 0x110c24c499d82fe))))) (q (q (q (q (w 0x192c161899d134b 0x128c503499d833a 0x143409f819d133a 0x4fe34c817f0a0a) (w 0x197c13e8a210c7d 0x27ee0d1815b03e6 0x7d448486271385 0x242c425878b13f6)) (q (w 0xe241de83e7140e 0x15bc1b883550946 0x1a642bf805d02fe 0x6741058139027e) (w 0x23f405d81288f17 0x242421b814905e6 0x100420283bb06e2 0xbce1aa84790712))) (q (q (w 0x18fc2d8865d11e5 0x267450384010926 0x1740bf835505e6 0x82c09c86990afe) (w 0xaf416082c3033a 0x209a179c78b0c96 0x14ca249c7dd123a 0x242c3ef478b8c02)) (q (w 0x1a6409f891b11e7 0x82c179813902fe 0x20bc07f82b8827f 0x9ac48585050912) (w 0x27dc09c817f0fca 0x82c332813f0f9a 0xbcc0ce8a1885e7 0x19940bf813f13ee)))) (q (q (q (w 0x24bc4ea413f8416 0xbce0ad819905b2 0x5fc4fb88591432 0x56c02e88b10cca) (w 0x13d41e1448986aa 0x110c239847107b2 0x24761aa83890946 0x14344cec4cd0a61)) (q (w 0x28060d78a0713f7 0x11c423b844711b1 0x56c02e88b11402 0x268a46cc17f06aa) (w 0x268e0bf81a3132a 0x56c0d482771261 0x281c46c86431346 0x1a640bf891d0702))) (q (q (w 0xd540ad805d1162 0x82c09c813f0912 0x264442648d9835e 0x82c34c817f11b2) (w 0xe0445a8a0691b3 0x1eac3d6891d0836 0x56c02e88b102fe 0x128c249491d86aa)) (q (w 0x67416c82f30c96 0x22c424488d9123a 0x82c34c8139027e 0x1740bf815b06aa) (w 0x11d401a801c8273 0xaa40ea863d04f6 0x22c44ea816b0412 0x5c4223801c827f)))))) (q (q (q (q (q (w 0x252c45882a90c7e 0xeec1de8501027e 0x229425183890762 0x66416c89d50c96) (w 0x56c02e88b10afe 0x5ec00e413f86aa 0xae2105c63f088e 0x15a2179c4850c5e)) (q (w 0x266442e448986da 0x78409c83228927 0x3fc17948a583d6 0x233c472849891b3) (w 0x22c41c084a30886 0x7b41aa815b00ba 0x285c50f8492919f 0x16040bf864307ae))) (q (q (w 0xd541c4813901e6 0xfc00e43d780ba 0x18f422382ab0927 0x2396458847108ee) (w 0x18f413d849308e9 0x23941eb82a7055a 0xd540ad805d1162 0x8bc2958139027e)) (q (w 0x140446788a50346 0xeec1d8852b0272 0x1741aa88cf0712 0x7cc178820a87af) (w 0x8342518389077a 0x9dc4ee864b054e 0x4fc1eb81a905aa 0x56c29583551162)))) (q (q (q (w 0x4fe09c857f00ba 0x207a105c50d0a61 0x207418a84e511d2 0x4e4079813f07af) (w 0x124e0bf8990827f 0xf5a452c30f126d 0x1f8a079c0f30272 0xf5e0bf896511ba)) (q (w 0x18a432788f50fc5 0xf5e09c817f07ae 0x24fa458c9050519 0x9a414648cf8836) (w 0x2476187828c91cb 0x2416482893181b6 0x1f8c187894b89ca 0x9ac49849658272))) (q (q (w 0xae24d1c9651333 0x242c282849901ea 0x3cc0bf84a30886 0x6fc2b349d584d6) (w 0x275446c882c837f 0x5fc1b889a313ee 0xf5e4b283d70272 0x23724b2c371138d)) (q (w 0x9a416548dd8c9e 0x2756052814c9347 0x11d2500c0751351 0xdb423b4a0786da) (w 0x287e50087b0942f 0x28861eb819d0272 0xf0c29884cd11e1 0x18fc28285b1121e))))) (q (q (q (q (w 0x192c16182bd0932 0xd541c084a30886 0x3cc2bf805d02b6 0x1744c4490f87ae) (w 0x289650087b29447 0xd1c11f89370c39 0x1a94512864f061e 0x16041fd852b0272)) (q (w 0x14343d949379442 0x9fc31f4a218f46 0x13941054a27888e 0x1ef43e587cd1453) (w 0xe0409f8139126e 0x1ef446c87b4926f 0x5fc49b819d07ae 0xf5e1c0813f06e2))) (q (q (w 0x20b40bf88d90fc5 0x24dc16b8a1e926f 0xf5c35886470f96 0x4fc09c83710702) (w 0xd544c0838887af 0xc5447487cc8d63 0x243c3e584e5126f 0x4fc09c83550712)) (q (w 0x17407983d70d62 0x4e618c887481e7 0x4fe17d82f90c7d 0xf5e2db83170cd1) (w 0x1212487c24f068d 0x22643904a1f81ea 0x146e28d8899875e 0xc8a515c253068d)))) (q (q (q (w 0x5ec1544a2d841a 0x7840f58322945f 0x20bc4dc881e9463 0xdc432284a5094e) (w 0x28ce079883d0fca 0xa4251ac2d50c8d 0x28e62b48a3782c2 0x170c432830f12e6)) (q (w 0x28ee40f80e30c32 0x1d451d898f10bd 0xe2440f843907f6 0x191425284a7105e) (w 0x6743d98a350f9a 0xd540bf883d1466 0x3cc2c0857f00ba 0x15fe03a89ac8713))) (q (q (w 0x263e0bf8a1910bd 0x263a4d6c0e3117d 0xe24079883d0d3e 0x1a6c4988864931f) (w 0x9ac1c480f3107a 0x263e4c7819d0fca 0x159a50cc62708b1 0x28ee2b48a3387b6)) (q (w 0x15fa51ec315068d 0x124c3d94a3f82fe 0x263c3e6864b05b2 0x3cc41e869f10be) (w 0x37443e44938712 0x1ecc0ce87e5131f 0x129c417881f13fe 0x1a7c0bf8493094a))))))) (q (q (q (q (q (q (w 0xe261c480f3107a 0xd1a249c0750375 0x9ac44649ff85fe 0x26464c888369483) (w 0x266a521c44308e5 0x13ac3354a4582fe 0x13ac4454a478632 0x192a525c0e71493)) (q (w 0xe042544a4d8946 0x12143158574949f 0x292606e8a4894a3 0x115a529c41f0741) (w 0x22c0544a5589d6 0x29662ed869094af 0x191a52dc4a70c91 0x15742c34a5d8d3e))) (q (q (w 0x2986290849694bf 0x280e13b8a031221 0x298e224851d092d 0x2996085844b0935) (w 0x2952533c10b1009 0x1741664a6981ba 0x100c2fb4a6b80b6 0x17942f388aa94db)) (q (w 0x29c6315857894df 0x6aa539c55d0b09 0x18f446282cb046a 0x29de312857494eb) (w 0x155253cc64f0d21 0x162a53dc4230a42 0xc944364a7d86e2 0xa9c1758a2c94ff)))) (q (q (q (w 0x107c1d14a2d8552 0x68c164407380e6 0x2a0e53884849503 0x2692542c4eb11d1) (w 0xcc1564a878942 0x16cc2b54a898062 0x2a362e186829517 0x29e2547c0530b0d)) (q (w 0x15742c54a918bb6 0x2a5601a85689527 0xaa254bc63b0549 0x1adc0044a998c76) (w 0x2a6e0d382cc8d6f 0xb2254ec3770909 0x8d41664a9f8472 0x1822550c27710d6))) (q (q (w 0xb3a551c41f0bb6 0x1812552c17f064a 0x93c3b14aa78bb6 0xbc431f476384a2) (w 0xb3c11b81469553 0x81c1334aab8672 0x25665508958955b 0x2abe009800b01e1)) (q (w 0x11c2558c0590591 0x39c52a4ab389f2 0x2ad62ae858294ab 0x1f8a55bc64f0d25) (w 0xc544234ab9862a 0x1a04319856a9577 0xa0e0ae8282957b 0x17e2331c5b10cc5))))) (q (q (q (q (w 0xd541c545f98b5a 0x113e1ab844e8717 0x6a21b7c35306dd 0x56c0d641a982b6) (w 0x6ae0ad81aa835b 0x175a2fbc5ad0bed 0x5640be45d78b56 0x23362d688cc82fb)) (q (w 0x29b221ac2f90869 0x168c2de4a6d8b5a 0x17062d185c08b7b 0x63a2dfc5a30b7d) (w 0x54c0c9418f82a6 0x6460a981908327 0xd9213ac15504e9 0xd341bf43658696))) (q (q (w 0x17ae2d285ea86ff 0x17a22f6c5a50bd9 0x169c2ad45e98b4a 0x59e0a881668ab7) (w 0x280a0b4c15102d1 0x16ac4954a0385aa 0xfce28983f29257 0x2a8a537c5a514dd)) (q (w 0x5c0444aa38b1e 0x229e13588a68113 0x2235ac6b50011 0x1acc00446ad8d5a) (w 0x1ace36d81de8013 0x77a36dc6dd03bd 0x1bc413a41df8dc2 0x1b8637982748dbb)))) (q (q (q (w 0x9d2377c6ef04e9 0x1c341d742758dea 0x1bce38783ae8de3 0xeba37ac713075d) (w 0x1c5c1d7470d8e2a 0x1c3e395855a875f 0x156a389c72f0ab5 0x1ca42ad47158e5a)) (q (w 0x196e3a5865a8ab7 0x1aca38bc7470e71 0x1d1c37846b38e8e 0x156e3a3855a8de3) (w 0x1b6a356c7490d59 0x1d2437746db8e92 0x1bce3a486f28ddf 0x1b4a365c7450d95))) (q (q (w 0x1d1438046d38e8a 0x1c263a287088e03 0x1c3a36ec7450db9 0x1cfc004470f8e8a) (w 0x77e39f81de8013 0x1b1237ac73f0de9 0x1c9438146c58e4a 0x1c76392871c8e07)) (q (w 0x1c3235ac7250d69 0x1bf437d470d8e4a 0x1b3e37e86ce8df7 0x1b62363c6fd0d8d) (w 0x1bf437646d98dfa 0x1bf63fe801c8ddb 0x721dcc3b90039 0xd4c00e435786ae)))))) (q (q (q (q (q (w 0x1c963fd801c86a7 0x721a4c3490039 0xd6400e435586aa 0xece1d9801c86b3) (w 0x721dfc3bf0039 0x1fa400e47298f3e 0x1cb6404801c8e57 0x72397c80d0039)) (q (w 0x1fb400e47399002 0x1d163e8801c8e7f 0x723a3c7f50039 0x1ee400e47498fe2) (w 0x763ab801c8e97 0xf0a00dc01b0785 0x441e147578ef6 0x5e00b83c28023))) (q (q (w 0x1bf21e1c7890ead 0x57421a46fd8f12 0x1c963c38724886b 0xd621a4c7790691) (w 0x55c389435982be 0x1c560ab87148e27 0x1c3a2adc1570ab5 0x1db4394415782ae)) (q (w 0x1ca63be872a8e1f 0x1cba395c7930e59 0x1e3439c472d8f2e 0x1ce63bf873e8e5f) (w 0x1d1a39fc7750e89 0x1e043a447458f06 0x1d263b8874a8e8f 0xb3a00ec74d0039)))) (q (q (q (w 0x1674039474b939a 0x226005808880e7 0x19b23a6c62d051d 0x9b449247579516) (w 0xa340b2877b84de 0x6c40241658522 0x1e264288011002e 0xc823cfc19d0b0d)) (q (w 0x1a04311865f04be 0x1f023dcc5c30d12 0xde435747d186ee 0x1fa624184870882) (w 0x1fb63e385db0f81 0xaa23f8c2530689 0x1fee13b87f582e2 0x16123fec4230a99))) (q (q (w 0xd6c23a4801833a 0x20362ec86929013 0x2aa4e6c269056d 0xec1524abf8816) (w 0x10f421d89229583 0x2b0e20d83a29247 0x2492465c8cb0519 0x21aa492c1830312)) (q (w 0x3dc3574ac58222 0x230628488c0958f 0x10462088417075d 0x126a564c6370d0d) (w 0x36408e4acb8c6a 0x168c2d28604959b 0x2b4608480ca959f 0x41608280090d7d))))) (q (q (q (q (w 0x170235fc9cd0555 0xada4e6c70d0e6a 0x2b5607b8ad384e6 0x133c56bc5090a61) (w 0x2b6e31782b695b3 0x2b5a56ec65f0d09 0xf740424ad789a6 0x2b86282869495bf)) (q (w 0xd22571c1870af1 0x11c2572c0eb01da 0x149c3c44ae781da 0x33c35a4ae98a52) (w 0x4400b872c95d7 0x176c2ba4aed90b2 0x2bc620b853495df 0x2b1a579c0830155))) (q (q (w 0x1d408d4ac781f6 0x16a4334885295eb 0x16a43334af78b46 0xc24329866a95f3) (w 0x299e0898a668613 0x2bee10f82210d25 0x2bf61a7834b08a9 0x2bfe10f82210d2d)) (q (w 0xb72580c0cd0239 0x2c0e15682ab04ee 0x2bea582c1610371 0x25c610f821d12e2) (w 0x1c62583c6b30dcd 0x1b7436f47198de2 0x15e2584c2e70dbb 0x42c3954b0b8c5a)))) (q (q (q (w 0x87415d4b0d8226 0x168c57c4b0f843e 0x54c0a881b895f3 0x2c4e0fc866c9623) (w 0x15e258ac1611605 0x38408e4b178096 0xfd42ba4b1980d6 0x12458b4b1b87de)) (q (w 0x1bae35786ea962f 0x1c4258ec0750371 0x33c3574b1f881a 0x18dc3424b218e22) (w 0x16943484b238556 0x195c34a4b258b52 0x110c23a4b278652 0x2cae2d986809653))) (q (q (w 0x143c29983ed0d21 0x2cbe1948342965b 0x472598c03f06a5 0x10741d14b3380ea) (w 0x2cde03188e2966b 0x115a59cc0290371 0x2c4a05ac0d3016a 0x3b43954b1383f6)) (q (w 0x2cf60d382d09677 0x2cc259fc3250d29 0x4441684b3182b2 0xdc4282849c9683) (w 0x2d1632b86929687 0x2d1e23983d90a01 0x2d261e383cb10e1 0x17a239ac7350b7d))))))))) (q (q (q (q (q (q (q (q (w 0xc145974b4b8e86 0x90412386e2965f 0x2d3e1978344969b 0x2d462f881a30b09) (w 0x6c00880170e71 0x1be419a4b53904e 0x2d5659388aa8df3 0x7ca5abc43b08a9)) (q (w 0x246415b4b59866e 0x2d6e0c381b89233 0x2925aec65d0f11 0x140209dc0ab0276) (w 0x197c34145018776 0x2d861ad839e96bf 0x14c25b1c0171661 0xc543354b6589ca))) (q (q (w 0x14243864b6789ca 0x14243884b698a1e 0x6c5764b6b8a1e 0x128c2384aed90b2) (w 0xfec2184b6d8886 0x106620c853496df 0x2dc60ae81590549 0x3d45b9c371093d)) (q (w 0x2dde075835496eb 0x125a5bcc313068d 0xcb448c4b7b8a52 0x160c11c81a89233) (w 0x14142994b7d8b0e 0x11ca5c0c49716ff 0x235453a4b8381d6 0xa9a46ac2af092a)))) (q (q (q (w 0x12f43314ac19582 0x2e1e2258356970b 0x282540c3391501 0x11b41554b89810e) (w 0x2e361ff85f69717 0x14ca59ac0711669 0x2e3e206839b07de 0x46a5c8c0650235)) (q (w 0x2bf43f34b938726 0x2c1e5838254972b 0xad25cbc061039d 0xae25ccc32b0316) (w 0x1b7c35a8ac7031a 0xfa42ba4b9b8dc6 0xe5c08e4b9d87da 0xd341a5839a973f))) (q (q (w 0x92e12583469743 0xe262c183890b09 0x198a5d1c30f0cd1 0x1cc42df4ba585ee) (w 0x2ea620e8532974f 0x29c054802f0109 0x2eae07a82ce805f 0x170c5d6c69d0d01)) (q (w 0x2ec61778128975f 0x2a3a5d9c5b30ad9 0x16040d54a8f80a2 0x2a2a5dac05d0472) (w 0x10041c54bb786b6 0x2eee24d8bb98932 0x2ef62ee83750ae9 0x1e9a5dfc5db0d2d))))) (q (q (q (q (w 0x29c44334bc18b26 0x3d4167817f14e3 0x159a5e1c879064a 0x1eb25e2c5c702ee) (w 0x158c23a4bc78b32 0x18dc31e86871793 0x3cc2c24bcb854e 0x15742b34bcd8b06)) (q (w 0x2f462ae8564979f 0x1c3a54fc23b153d 0x28ba5e9c107021a 0x110c24d4bd581da) (w 0x3b4075870e97af 0x2f6e0d38a5e97b3 0x2ac613b8ab112a1 0x6aa5eec6990c8d))) (q (q (w 0x15745e64bdf80b2 0x2f8e2f0869097c3 0x1fa407c80fd0d6d 0xfe23f4c711075e) (w 0xfce2f0837307e6 0x6aa1fcc3770741 0x13e43444be5845e 0x2fa60898bd697cf)) (q (w 0x2fae26885070a61 0x2c4e1898b13068d 0x12de25984b708ad 0x2fb61a7834d136d) (w 0xd3c5f7c0e308b1 0x37422c4bf18696 0x2fd61a5834f17e7 0x29025fbc55d0c7d)))) (q (q (q (w 0xcb44054a41861a 0x2fee327863097f3 0xd3c2518bef0fcd 0xf42384bef8696) (w 0x37408b4bfd88de 0x300618a8a8497ff 0x1f9c601c0f517fd 0x1264060834917fa)) (q (w 0x301626384bf098a 0x1f9c603c34b1415 0x301425284a30fde 0x302626e8afc980b) (w 0x1f9a605c0db022d 0x2fb43f54c0d88b2 0x17fe2ff8692981f 0xd3c608c26b0c61))) (q (q (w 0x30563278c1386a2 0x301460bcc0f0f9d 0x306618a88e8980b 0x2bf260dc50d1381) (w 0x8f40a34afd89d6 0x307e57e87e6983b 0x3ba610c4a1181d 0x11c423780bb007a)) (q (w 0x1faa611c4bf098e 0x16644b54c25936e 0x196a613c34b069a 0xcb419381f703be) (w 0xd0c14583470656 0xeb43fb8777061a 0x2fe41a143ad84d6 0x1a1c614c2ff0cb7)))))) (q (q (q (q (q (w 0x309c3ff85c31857 0x30b640384bf0992 0x30be25f84c9175d 0x30c620585991741) (w 0x33408a81730d7d 0x11642cc839f0f6e 0xd3425087e717e2 0x153a35fc34b069e)) (q (w 0x1fac61886bf0296 0x94c3ce875517da 0x202c196834504a2 0x1ffc25f84c51852) (w 0x201c61687ef185e 0x1a7421785528d7f 0x200c35f87ce985b 0x2b9c61146bf980a))) (q (q (w 0x131c57e87e71842 0xd2435f87cf097e 0x25c35d4afd824a 0x2c4c1a183470656) (w 0xc5429a81350612 0x1afc57e87ef09ca 0xe9c00087f70eee 0x2422000c11f0f9e)) (q (w 0x121204bc34f069a 0x2fea09ac34f069a 0x1edc403880b04d6 0x6c00883488d77) (w 0xf5457ec4230d7f 0xc341464bfb8ff2 0x167c1cf4c0581ce 0x30be1a5834d1847)))) (q (q (q (w 0x2b8e1a8834d15c5 0x2bf2618cbf10f6d 0x1d46174afd8852 0x5cc619c79d185f) (w 0x196e18a865a986b 0xb7261bc8070f9e 0x30e615382ab02e6 0x128461dcbf30fcd)) (q (w 0x126461ec34b069e 0x30fe5f687eb0a46 0x19041a182ff1871 0x310661387fe9873) (w 0x2ec3e78bf91871 0x29043db4c39818e 0x30e63e78c391887 0xd345fe84a11849))) (q (q (w 0x110c6074c45869e 0x31161a484f9188a 0xa9c155817105b9 0x31265fa87e6988f) (w 0x30e461b87cf188a 0x31165728c46986f 0x4a417c82ef1886 0x301c3f386410002)) (q (w 0x30e41a48c370fde 0x28242394c378f9e 0x14a424c80f506da 0x110c5fe84fd0022) (w 0x1fe404b87eb0946 0x1a1261cc80b0692 0x13e45fe86351762 0x310e1a4869b094e))))) (q (q (q (q (w 0x30e66218c390fdd 0x116a621c5cf0d0d 0x116e1a5834f01ce 0xb64623c8d70f39) (w 0xbbc22d87b71582 0x1f9c1a4812909be 0x461b88031872 0x12944c787ea9897)) (q (w 0xb64039879c989b 0x1d5422d87b71582 0x15545fd84250ffe 0x133462685250696) (w 0x1556038811c88b7 0x52c3aa8bfb81ba 0x1a1427d801108b6 0x1a6c5d8812905f6))) (q (q (w 0x30e43f38c4b0fde 0x200c00087cf0ff2 0x4a217dc349186e 0xbe600082fb05f2) (w 0xbee24c84010935 0x2e5422dc4a30931 0x2fc43f34bb18a52 0x2ec42668c3996da)) (q (w 0x190c2af86829763 0x1edc15585290932 0x13fa2afc63f1762 0x14a424c845b094a) (w 0x1fe400d80c10192 0x157c15387b71872 0x31c06080c90176 0x1fba2afc7f90036)))) (q (q (q (w 0x2ec626684fb0a62 0x310c26684fd1729 0x1f9a2afcc0f0abe 0x1f9a61cc4a7131e) (w 0x32461c898f1566 0x173c3444c398176 0x1264290801b09f6 0x1a6c61c87eb094a)) (q (w 0x30e606080c90ff2 0x1d415382d90f39 0x1f9c60981b50f6e 0xcb43f58ae108b6) (w 0x310c28686949887 0x2ec1968c390fde 0x202c06380c10192 0xd0a05dc55f0c9a))) (q (q (w 0x30a405d40c1865a 0x200c00087cf05f2 0xf6423940bb986e 0x2db42518b46818f) (w 0x31c23842f98886 0x157e5a38470818f 0x1edc57282f9181d 0x43e788071332)) (q (w 0xbe605d8c371006 0x1fba5a3c59715c5 0x310e3f38c399812 0xbe605d880705f2) (w 0x228a57ec7f915f9 0x14144058c4b8c9e 0x313e2528c24989b 0x1e72628c34f069a))))))) (q (q (q (q (q (q (w 0x133460c4ae395c6 0x315634f854d18a7 0x2bf657e8c4d18a2 0xd02628cc510c95) (w 0x1e74128832d062a 0x314460a87b705b2 0x417c8afd0ffe 0x30dc40180bb100e)) (q (w 0xcb443f40018f9e 0xbe627b84768177 0x1262000c0011015 0x5a57ec49700b6) (w 0x1fe462a84290846 0x43c1c1849c986f 0x315627d801718a3 0x15d2618c8b91861))) (q (q (w 0x1ffc2ed8c578b1e 0xd441a68c310d32 0x128c57e4c599016 0x2d1c3ce4c5b8886) (w 0x2d1e62d87e718b2 0x2e5261cc4a51871 0x1ffc61b87ef09ba 0x1f9c327832d10fe)) (q (w 0x202c57e844918b6 0x1f9c5a388071872 0x12946214b4798b6 0x2d1e6268b46972b) (w 0x1a643ff8aef1015 0xd345f78645186f 0x163c3ff4c3986a2 0x30e45f786450d32)))) (q (q (q (w 0x1a6445c4bef8f6e 0x163c3ce87ff1873 0xd3461b4c438b2e 0x22e45714c3786a2) (w 0x1f3c5f78c43186e 0x43e78b47100e 0x2d1e20385f695c7 0x2fbe2c38583034a)) (q (w 0x30de0cf859d0f39 0x1a643ff855d0b0e 0x30c46234c43870e 0x310e62189810fce) (w 0x1ffc61b838714bd 0x193c4068be0986f 0x202c3f7880d865a 0x2e543224c478d3e))) (q (q (w 0x310c4038c471302 0x43c24f4b95986e 0x310e34f8644986f 0x30e44034c47894a) (w 0x311c5f74c398f6e 0x161c02c84a5093a 0x170c2b34bef870e 0xd2c1a689ee98b3)) (q (w 0x317e1b7856898bb 0x1e72630c41b1741 0x15742c3819f18ba 0x2b8c3f98387172a) (w 0x126a571c0010f9e 0x174c0be4b9580b2 0x31765f687ce8ba7 0x27ba571cae3182d))))) (q (q (q (q (w 0xd3416c879d0b3a 0xd342404c178696 0x193c05d4c63869e 0x319614e85668177) (w 0x319e20585050a99 0x31a6005801301dd 0xada635c0710235 0x98c3104c6d81fe)) (q (w 0x106c2ec87550ffe 0xe6c2ba840b083a 0x31be1a8834b069a 0x312a638c0ff0235) (w 0x309c12a4c738a1a 0x7e413886b30dce 0xd141a182b7161e 0x46c617807117f2))) (q (q (w 0x200c3e787f70eee 0xe0c24f4bf995c6 0x197c264812898eb 0x13f463a80168993) (w 0x1fe42e18c2b097e 0x1a9c264844301ea 0x14ac3518c070fce 0x2b8c62e87eb17f2)) (q (w 0x2fe600080130f9e 0x4c27e84c91855 0x27043f34c078b92 0x5c35186a7180e) (w 0x2fe428284c50a52 0x1f3c57180010ff2 0x2fe662e87eb0a56 0x1fcc3ce859318dd)))) (q (q (q (w 0x110c24f8387185e 0x30243f38bed0fd6 0x2fb43f5810f189a 0x200c5fc8001100e) (w 0x1322603c7cf15c6 0x2ec43424c4d8026 0x4a429482ef002e 0x4c3fc8505098a)) (q (w 0x98c2138088898b 0x309c3ce87ff00ee 0x23c0a3814d185e 0x5c08781e505ea) (w 0x1a0c25f83df0252 0x14ac00987f90d0a 0x1a042e18c409763 0x2ec41778129097e))) (q (q (w 0x301c62684c50026 0x4571880317f2 0x51a262c7cf181e 0x5c08782f5011e) (w 0x315429f84fb0252 0x23e0098523097e 0x1a1c1c185cf002d 0x43c1778c3d093a)) (q (w 0x4c29184c90252 0x2bf2047c7f9011e 0x30f404784c70a46 0x13143f78c5d0fd6) (w 0xc541a1408f8002 0x110c2508afc85eb 0x67c52f44c98a46 0x164c3f9853f870e)))))) (q (q (q (q (q (w 0x1fac2648c1e95c7 0x201c26287ef17da 0x63e78001011e 0x12aa047c5db156d) (w 0x1a02262cc21187a 0x1312264c5c3099a 0x1ba262c7cf0c82 0x23a44054bb181ba)) (q (w 0x5c35f4bf9862a 0x2d7e2e18b5e8d7f 0x175a35fc7f90d7d 0x15742b44217842e) (w 0x307e28e88c6980f 0x1f9c55984431849 0x13141a7834d17ea 0x13345fc4c218f9e))) (q (q (w 0x1fac624844308e2 0x1f3c610880717da 0xd341cf44c5898a 0x3d461f4bf98696) (w 0x26dc3f58443022e 0x3034066834f069a 0xd2c1a784c5019a 0xcb41a044c58f9e)) (q (w 0x202c60a8806981b 0xc4c4d34c158d36 0x308619682b6934f 0x30f607f8c2584d6) (w 0x30fe26286451005 0x3126129841f0c11 0x192a626c2150bad 0x30543db87ff182e)))) (q (q (q (w 0x200c61f87cf0d3e 0xd3462b4c15898a 0x305260bc5db06a2 0xd342628803189e) (w 0x2e82262c7cf069e 0x182260ac41b0b3a 0x30543f74c3f84a2 0x30c43ce4c15898a)) (q (w 0x1fac4c087e7182a 0x19943524c1598ba 0x30c62628c150bf6 0x1fba627c28505b5) (w 0xab262ac4c518c2 0x25341b7867b007a 0x5cc52685690ace 0x141434b4c5785b2))) (q (q (w 0x110c61080f50932 0x9ac5f887e70946 0x2f842ec8c570f6e 0x31542ce879d0aba) (w 0x202c1968c170fe6 0x1fbc3e78c31100e 0x31743f58c15098a 0x305e23582a8982b)) (q (w 0x1fac4c081b50fcd 0xbd2618c07518ba 0x196c4034c55865a 0x30543ff8c310d32) (w 0x2fc461c465b8f9e 0xb6435d4c099812 0xd3c4c08a4d0d32 0x31743f587cf06a2))))) (q (q (q (q (w 0x30543ff865b0f3a 0x1aec60487e68d77 0x30543ff865b0f3a 0x311232dc4c50fde) (w 0x1f9c13486bb9852 0x302632d87cf17ea 0x18c460ac64f1015 0x1f3a614c351069e)) (q (w 0x196c5fa87e70d76 0x1fdc3bb8b068d77 0x7e41818971160f 0x1f3c1968343068a) (w 0x13344ba880b0bf6 0x1fbc61785c31856 0x196c40187cf098a 0x30a440349758c6e))) (q (q (w 0x1aee60486bb12ea 0x2b424bac2ff0685 0x2b9435d834904f6 0x2fd43f384430002) (w 0x196c61a88028003 0x67c2bc87f28d77 0x1d5413181cf02fe 0x2b8c5fc8b3500c2)) (q (w 0x200c1a8834b069a 0x426287ef0cb6 0x196c4018c330d76 0xeb2000c7cf181e) (w 0x201a1d6c7cf0cca 0x1edc60983ad182a 0x1fbc62087cf0002 0x632d8803098a)))) (q (q (q (w 0x125a1d6c5f30c35 0x149c24c44c58716 0x112424c465b8892 0x1f3e18683428d77) (w 0x2bba568c19d03a1 0x22a2571c351069a 0x9a41684ae58d3a 0x1a345fac63115df)) (q (w 0x41a8834f064a 0x303e11385ea9813 0xb32609c4f908dd 0x23941654c15833a) (w 0x30ae26686869853 0x5f2618c6d30325 0x14ac256420f841e 0x1fcc2c98578986b))) (q (q (w 0xd441a6817f033a 0x164c2ba4c398002 0x31161a8834d1883 0x41688269111d) (w 0x1c7436b4c5d9872 0x179c038818f0842 0x15e45d0839f15c6 0xeac1a68593188a)) (q (w 0xe9c1a8834b000a 0x29b21d3c001055e 0x16142c385670b8e 0x5bc1d387f30aba) (w 0xce419b880b03e6 0x30bc3ce8c3918ba 0x43fc8779186a 0xd3c24280f50c82)))))))) (q (q (q (q (q (q (q (w 0x202a1d3c7eb069a 0xb8c36e468b8d16 0x1fdc3bb8b090686 0x1b7600082af000e) (w 0x91c1a28c090669 0x1bbc36a86f7031e 0x1436e81d90dc2 0x5fc00082af000e)) (q (w 0x15e43458631044e 0xd441a7834d0aea 0x1214240859301ea 0xe9c3f5834f069a) (w 0xb341698c32800f 0x41d387b704ee 0x674619433581ea 0x1c3f98001066a))) (q (q (w 0x1fac1a7834d090a 0xcd616982a6800f 0x7cc35f8661144d 0x15940b783671662) (w 0x43fc87790ace 0x7cc4ae86be874f 0x17c41d385c70b8a 0x297c2c28381070e)) (q (w 0x110c3fc87790aba 0x30bc3ce8001033a 0x18742e186a2874f 0x98c2ec840b18de) (w 0x1c43aa85751742 0xe9c3f9859317f2 0x309c61787ff0f3a 0xd441a684a10fde)))) (q (q (q (w 0x250a003c0070c82 0x30ea1d3c2d302e6 0x1e1a5834f000e 0xae2345c46b0ad1) (w 0x6c39446bf910e 0x1b7640b80170022 0x127424c8387170d 0x1bde11985f68ddf)) (q (w 0x1c760b982790549 0x1d561e884b3075d 0x1dde19883331155 0x21ba4aec4a70c89) (w 0xfc0be4b0981fe 0x2e862b2820d170f 0x22a434086330ace 0x63a604c6990b86))) (q (q (w 0x309e2ba8579044e 0x2ef2619c55d0f3d 0x3a435b4bbd8b1e 0x13744fa40d781ae) (w 0x111c07586b881d3 0x13cc2248c1e986b 0x164c2cc8842983f 0x3fc44382b69873)) (q (w 0x24bc06d87c6910f 0xa3261dc84d0f1a 0x9740e7477b8ef6 0x1212622c07902da) (w 0x317608182b9009a 0x234e196850d11a5 0x21ba3cac8f50f29 0xe9c3b54c618a1a))))) (q (q (q (q (w 0x2d660bb8b5898df 0x2bd2588c0751621 0x283c6378c7781ea 0x31be1ad856c941f) (w 0x283c4a8832512e9 0x1e140a78b5898f3 0x2a8413b8c79054a 0x283e507895105aa)) (q (w 0x1fd25acc4cd11d1 0x44c45647f581da 0x2c46588876a915b 0x47263cc4df12fd) (w 0x82463dc1d500c2 0x5cc19b81f3054a 0x2a840668785029e 0x2714169827710d6))) (q (q (w 0x29ca0a7c3a7019a 0x1a7446147858346 0x53c2cf876a9187 0x120a3b5ca0f0f1e) (w 0x53c588478f913e 0x5dc4b6414f8ed6 0x227e17f86868ed7 0xe6a507c17b1299)) (q (w 0xf6c1b74a73879e 0x53c3ca87729623 0x1a420a7c15302aa 0x228a0a9c64f0a1a) (w 0x3fc63047738a1a 0x31862ca85768f2b 0x161463ec4031311 0x32062cf81b898ff)))) (q (q (q (w 0x192a641c0db051d 0x13344a44c8585ae 0x2bc626d8af0990f 0x320a644c2d70c8d) (w 0x53c3b7815102aa 0x5462338bd0829f 0x295a0aac63508e9 0x1954318476f84ae)) (q (w 0xfa431389089907 0x102c2994c8b965a 0x188c1ff85f8991b 0xfc1b74c8f8c36) (w 0x172421486229923 0x110c2508ab29927 0x325e282890a992b 0x55a38ac3510e29))) (q (q (w 0xd44389415786a2 0x156e1a8855a8e27 0x2ac210bc3e3042d 0x110c22d4ab185aa) (w 0x1fee16987fa88b7 0x27323aac5a30ea9 0xec428049cd8b46 0x32661268b788a03)) (q (w 0x2d221f9c51307e5 0x103c1f94b4989ce 0x133c26d83ae87e7 0x53c06c8aea9937) (w 0x2c8c31a8bc895d7 0x2d8a5e4c6850d12 0x167c5e04b638036 0x1adc38986309783)))))) (q (q (q (q (q (w 0xde41bb81010562 0x4240848310da 0x10e41b0814f055e 0x6e2158c43908aa) (w 0x1a2264ec18900c6 0xb543244c9f87b6 0x328e03a81189943 0xf646484ca581fe)) (q (w 0x1212654c567194f 0x32ae1bb844101f2 0x53c12a8b070dd5 0xb8417182b48dd7) (w 0x87c4f68576960f 0xddc2ba49ed8442 0x32be07f8118995b 0x32c62e5831f0d11))) (q (q (w 0x120a659c045031d 0x1c8428c4cb581f2 0x3b45bb4cb78de6 0x40413982b896ef) (w 0x139c4b784549973 0x32ee0fb816892df 0x32f610e82270c11 0x304a5f1c62717c5)) (q (w 0x7ec4e64cbf8942 0x59a660c6030c12 0x53c36586af00c6 0xcd613b83349987) (w 0x1272662c3130cd5 0x1bba663c04f00a6 0x6400685230212 0x195428886909993)))) (q (q (q (w 0x333644286929997 0x53c28885131155 0x33461368874999f 0x11d2669c5d10d01) (w 0xf242984cd58c72 0x1a643224cd78a66 0x270e0a789c299b3 0x592537c14f14dd)) (q (w 0x53c4924165829e 0x1aa60a786a8924b 0x1ab2004c14f0011 0x53c49146ad829e) (w 0x1ade0a786b69247 0x1ad2357c14f0d5d 0x53c37146b5829e 0x1b960a786e48dc7))) (q (q (w 0x1aca36fc14f0dbd 0x53c36d46b3829e 0x77e0a781de8db7 0x2d52082c14f0209) (w 0x53c4554b55829e 0x2d360a78b4c9157 0x2b1a590c14f1641 0x53c5cd4ac7829e)) (q (w 0x1fa60a787e89737 0x1dea3bbc14f0eed 0x53c06b477b829e 0x207434c881881af) (w 0x336e34c8c88829f 0x337635a86d70321 0x1b8a38fc6f50e3d 0x1abc39e4cdf8d6a))))) (q (q (q (q (w 0x24241f883790bd2 0x21ec1664ce190ce 0x33962ae880099c7 0x18723b3c41d0ecd) (w 0x1b4c0c74ce78bf2 0x106c3044ce98dbe 0x4400b874699d7 0xeba676c8350036)) (q (w 0xc9c5a64cef8d6e 0x1262678c343068e 0x327a679c44b0216 0x197427f4c9f87b2) (w 0x1a0267ac6830d12 0x56c4eb4cf78c6e 0x1bbc1c5849c93af 0x1a441f5860299f3))) (q (q (w 0xdcc2404cfb8bc2 0x7ac1904cfd8a26 0x7dc3bd4cff83c2 0x47414880fd004a) (w 0x77c37c4d01822e 0x1be616989ce83bf 0x67c681c3870b0d 0x142c28387109a0b)) (q (w 0x342611085e89a0f 0xb3c165819512c1 0x39c458496185ae 0xd746774d0b89d6) (w 0x1fd616987f49a1b 0x31b253ec17f14f9 0x6742c54c6d84d6 0x16ac2d886829a1f)))) (q (q (q (w 0x159464885669a23 0x344e2d785ab076e 0x15fa68ac17f0b15 0x16bc2d689d914fa) (w 0x345e0bf858494fb 0x133426e868910a9 0x14c4c44d198b56 0x34761ad89329a37)) (q (w 0x347e2c2805d0b05 0x1bf2690c5af0b5a 0x2b04153863f017e 0x1c42691c5af0b62) (w 0xe1c61b415782ae 0x34960c381ba986f 0x1f72693ca6f0d25 0x29346894d298592))) (q (q (w 0x316c22184c49a57 0x34b62db88aa898b 0xb2a4cdc1871335 0x18fa5efc2c917be) (w 0x34be2d785b10886 0xdc42c44d3184ee 0x67424987aa9a67 0x16bc2d6858502fe)) (q (w 0xe7c0b08c6e9a6b 0xb4269bc075037a 0xf41b7496592ca 0x159c5c385649a73) (w 0x16bc2d581e71a77 0x34fe27f86869a7b 0x20d434f842f0c31 0x16ac2d68bcd1a83))))))) (q (q (q (q (q (q (w 0x167c69a4d438b5e 0x16bc2c28d210352 0x21442d687ab047e 0x79c13282671a86) (w 0x16ac6374d3583da 0x143407f891898df 0x35161f58cee9a87 0x254e2d785ab12a5)) (q (w 0x20062d785ad1001 0x20046a3c8ef0fb9 0x34d669a823f10b2 0x26da6a4c5cd0569) (w 0x352e07f8adb95b6 0x1f126a6c32d10b1 0x12944c44d4f861a 0x32fe2218cbe9aa3))) (q (q (w 0x354e27c844317f9 0x343e2d785ad1a1d 0x32b26aac23f11dd 0x355e2ed887f0c4a) (w 0x34a2643cc870d0d 0x71c145826904d6 0xd04192856702c2 0x8fc2d785ab061a)) (q (w 0x356623f82ba9a53 0x34a669489530f89 0xb3a6adc111059d 0x21cc43349c7938e) (w 0x209c2218d129abb 0x358616a8d3c9abf 0x351a6b1c6af16d5 0x209a6a3c23f1ac2)))) (q (q (q (w 0x22d645a8d2b9a56 0xddc3ee8a7f138d 0x21546958d430a1a 0x22d420586190d32) (w 0x34d442085ab0b5a 0x79c69482671a8e 0x16ac2d68d4103da 0x79c694826704ca)) (q (w 0x16ac69b48b583da 0x34d44208377047e 0x34d44208595138f 0x1bcc26a8cc494ff) (w 0x2adc38d83290db6 0xdd42b98b490842 0x584637839f0746 0x1d40dd81bd0306))) (q (q (w 0x29fc41384a1102e 0x20d411f87f90b42 0x34d442085950c9e 0x29fe088849c8e37) (w 0x31bc1cf4d3786e2 0x6f43ee81611a6e 0x8fc29180751a4a 0x31be69a88410b2a)) (q (w 0x214269bc30f0521 0x271c4134c6f98de 0x34d4420859518de 0x186434e88550e36) (w 0x20d42d685ab085e 0x99c2fd88b510a2 0x7b40f382650126 0x23d2049cd290f56))))) (q (q (q (q (w 0x4120f3c1871616 0x4740c480af0052 0x34940dd81bd0236 0x8fc23c859500ea) (w 0x214469487ab0ff2 0x99669a8841116a 0x4740de80290fd1 0x1a442f2807519ae)) (q (w 0x14344338627087e 0x16540498265104e 0x1fe42d088b510a2 0x1eac69a8841047e) (w 0x3d416840939a52 0x29c238dc32504cb 0x40c54148b586ee 0x24c42c49c786fa))) (q (q (w 0x29c636586de8127 0x2a0e32884d50ccd 0x1f72585c2690515 0x31be192832d1ab6) (w 0x231608888c5093d 0xb7a694c0750379 0xc945d54d4184ee 0x79c6ac8d489757)) (q (w 0x2e526a3c187065a 0x16ac0df4b9580ba 0x1d0a0dfc0930b5e 0x1741c54d598dca) (w 0x3a618780e89ab7 0x124a144c289068d 0x21040bf823f0b2e 0x6fc3d58d350126)))) (q (q (q (w 0x16bc2d585668127 0x34d616b8d3c837f 0x34840d44d61946a 0x25d46884d218b0a) (w 0x21646b087dd065a 0x16b46904d6590aa 0x209a690c5af03da 0x21d463688171302)) (q (w 0xc3c3ee826b1a9a 0x35846b282d90f8a 0x359646f87aa90eb 0x186c4268d4d10ea) (w 0x1f742d585ad0126 0x193c33448759ac2 0x176c07f8a509ac3 0x21d43234d6786ee))) (q (q (w 0x35a6196869690eb 0x216434c890d1099 0x35ae43a869b106a 0x242c4264d2b9a56) (w 0x209c26285050d32 0x2f3469586431ad6 0x16b443a869b106a 0x34d26b6c3bd0b5e)) (q (w 0x359269ac7dd05aa 0x34ac34c884d05b2 0x359643a8859065a 0x141424c843708ad) (w 0xbfc34384cd0a62 0x9ac434828d01ea 0x16c46b287c501c6 0x205c69586430b56)))))) (q (q (q (q (q (w 0x21d434d88351ada 0x34ac69a8d6b104e 0x34ae26e88e890d3 0x209c30e850d1919) (w 0x129c52688350d4a 0x21d404985ab0b5a 0x192c689885910d2 0xb5c47c87dc991b)) (q (w 0x34d63e28d3d061e 0x1f7431f87731abd 0x32342d882d50526 0x216443488550c9e) (w 0x58469a81bf0b5e 0x32344348855037e 0x34d605d88408ee7 0xb5416c87dd1a42))) (q (q (w 0x2164646886910aa 0x1dcc41a869f109a 0x161469a4d2190ea 0x34f416b81c10fba) (w 0x1a7c42681bf1a42 0x323442c8773106a 0x16b443a886910aa 0xc9404741bf8b5e)) (q (w 0x21a652387c48ee7 0x22aa43ac50514f1 0x38c4654a4785c2 0x34862ed8cea991b) (w 0x223269ac0570715 0x1274413488d85fe 0x357e01d817c9a7b 0xe826b2c0f7022d)))) (q (q (q (w 0x9c415a4d6b86e2 0x143c2f286909adb 0x1874205893e9adf 0x213404985ab0b5a) (w 0xdc41bb8d3c9ae3 0x6fc42885930742 0x341404881429a7b 0x20043ee80ff104e)) (q (w 0x46c07a8d3d1082 0x1514217876100e2 0x187420585390a96 0x16ac1de81ed0b5a) (w 0x2d5a048c0930b5e 0x24441a43bd89aa 0x2bc66f4091909a 0xc4c026832f0052))) (q (q (w 0x6f4597811b023a 0x93c1a38493068a 0x102c21789d90ec2 0x21442cf87f90b42) (w 0x1cc229cc075037e 0x9bc082454b8d66 0x108638c842096af 0x2443d585390c39)) (q (w 0x16b46b8883510b2 0x24642680930b56 0x186a29cc513075d 0x24c2d585ad0122) (w 0xc0c1a14091909a 0xf3429a47198652 0x358a69ec4130746 0xe8c299804b0056))))) (q (q (q (q (w 0x34f430e840b13b2 0x167c08d811d015e 0x1a7442c883500ea 0x1fe42d585a10b5a) (w 0x6fc428884d0126 0x358e3d5809110aa 0xd1c08e812b0135 0x10bc3b08075049e)) (q (w 0x358c30f840b0f56 0x213404985ab0b5a 0x20d426485348137 0x358c30f840b0136) (w 0x24c2d585ad0b62 0x26e0488855109a 0xa2c41382691a5d 0x584299830d0a1a))) (q (q (w 0x344c2b3840b0f8a 0x16ac2d6861d12a6 0x1ba2095c0930b5e 0x95403680650d5a) (w 0x20d409588588993 0x186c42688550d3a 0x16b442680910136 0x2d12048c0930b56)) (q (w 0x2f8c240409b8652 0x2d4082412b87d2 0x47444580b58086 0x205c58c80dd17fe) (w 0x16c434384cd09f2 0xbfc19687f90b56 0x94441a8347068a 0x2152374c0910f56)))) (q (q (q (w 0x1eac12886e9147a 0x1ac35a46e98122 0x1d41d1484d823a 0x2f8e11181ba92a7) (w 0x18242ed8a7d1081 0x6fc42880910b36 0x1ba412880910836 0x1ba642c80910f56)) (q (w 0x1eae32884b30ccd 0x29f607c80fd0d6d 0x22ac32983070cd1 0x358e40088409a27) (w 0x1ba404886090bb6 0x21041b88d0e9ae3 0x10fc52c8d0f8902 0x35ce37480910caa))) (q (q (w 0x22aa6bacce51081 0x35c40958311082a 0x1fe42d08d73068e 0x1f74194832f0122) (w 0x16346b1412b865a 0xcb43ee812b1ac7 0x1ba404881bf10a2 0x176c687412b90b2)) (q (w 0x221c34b88730fba 0x4ac42c86e90122 0x35ce2ed8d748257 0x216463782d31a9d) (w 0x1702637cd4d0fba 0x6744208aa70796 0x1b9439b8d7118de 0x2442d083470622)))))))))) (q (q (w 0x2164194832f0dd2 0x2142637cd4d0fba 0x1ba404881bf1ac6 0x35343ee8c6f1ac7) (w 0x4ac413834518df 0x3f467485768257 0x176c52c878f0c4a 0x16b41948d751ae3)) (w 0x1ba40d780910b42 0xcb43ee8d63055e 0xd7790b2 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(3,14563614787),(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(23,62871669684270893737582734),(55,2751627281),(57,62126970707985),(68,4746623651983288989274405549965447),(71,572025879736934462),(72,1925232),(73,1925297),(75,69825498636355),(77,8523726907),(90,227806962269875444903082795012),(93,572025879736934455),(96,8523317303),(99,972894631594926228),(107,15089819494550180372486),(116,563003285440069685),(121,1121523314164293729),(130,25994340335139282386731012),(149,129200938532912),(154,5839020054),(156,68725181423666),(157,7674638251220450508936),(159,124258908332187),(161,8191174119527472611470),(167,9482747966750479745108),(168,1062976520485282005),(169,572025879535558743),(170,1130524467044843668),(171,32040297801484556246286402),(178,2150098844208105591415721020260358),(179,1315075283132653572),(180,1315079681447600132),(190,810742502202318980),(199,10846928735012546469894),(200,10847144907794660253702),(201,10847144912193109417990),(212,819750800968704134),(213,1035923583082487942),(214,1035927981531652230),(218,696328),(223,2040043),(239,38085074311363111413989420),(243,4685941425713019543593),(261,69825498677335),(263,810740302977540228),(267,138554573168781),(274,30239925592079),(276,30240126828564),(293,4026900497),(306,855784546461073431),(314,14905230450026009223186),(321,837769598330101906),(324,29140279664661),(344,314474553411778489919564587063),(377,391851654179504150),(378,1024062),(380,8302007727800557535380),(381,972895731106570390),(388,8389361723),(410,846777347407683732),(420,80273342496835),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(434,1459212463857246212),(439,116561924366468),(447,12027736550504854511622),(452,1121527164602957950),(453,126457663250566),(467,100617462030484),(470,9445818463005751771311),(471,15053020595190753755202),(473,923326993851793540),(476,932334193106534532),(478,68725584339012),(479,986377388634980484),(481,119860593524899),(491,563017031214342189),(505,69826572378191),(507,828762948696719423),(508,468430991934488584),(520,123314603042287727034376258),(524,53332488593425),(528,2271892347914856037619194541916176),(538,100067639189659),(551,981902380739747986),(557,1121518367436087446),(559,972894631594008597),(580,124259109470341),(585,57177826205734),(603,52232909922324),(610,75264118773202451481403598),(612,2271793298505211346592742542278665),(640,138553499295951),(653,311992929939422362203222278210),(668,1010197459362780703868869771330),(671,127008022798471),(677,1643872141999194156),(682,163857),(685,26106183779),(687,76170591758970140204089492),(703,62125628530726),(734,1639378441600868428),(735,1639371844329504812),(736,1639378441399271468),(742,69825297104947),(745,8744680027829260558468),(746,53332018872340),(747,1135039063399170220),(756,13503521126143398363182),(757,13503584177088541343790),(758,13503584176538181550126),(763,131957436039342),(764,131407076245678),(767,38388007008284184792236081),(813,120411020517526),(817,138555311210682),(837,1017932827092877461),(852,1751936540138848260),(853,5704704053),(854,1769950938648330244),(855,1787965337157812228),(856,9445854479158320095366),(857,1751958533056086060),(858,1823994134176776196),(859,1842008532686258180),(860,7748447747163028619411),(861,999919528296767638),(863,423386197419933718),(866,3318043),(867,3350811),(869,3252517),(871,3350821),(873,3252519),(874,3285287),(876,3350823),(877,1769972931565568044),(878,981901280825409620),(879,1783483730447679532),(880,14757656497436332810258),(881,1819512527466643500),(882,1842030525603495980),(884,1925288),(885,18610368442077862137924355328336510980),(886,3350833),(887,69823657410009289765077124),(888,14352044320389790793794),(889,14499618272979467206722),(890,14794766178158820032578),(891,131957436039345),(892,846777347407683748),(893,3350847),(894,129202415255684),(896,3252549),(897,3318085),(900,3252551),(902,14942340130748496445506),(903,756685010740740136),(904,14610298737421724516418),(905,27381252195),(906,27112816739),(907,3187055),(908,1040443),(909,824256599484260375),(910,846779546632364201),(911,12876304794493026664514),(914,80273342496875),(916,954843394345042004),(917,1134987379439861884),(918,80273342496894),(919,1080944183911415920),(922,1819515829424324652),(924,963850593599782998),(927,819735405523927094),(930,1035908187637710950),(931,1008886589873487968),(932,810728206269186100),(933,70730683699002957085638806),(934,54429382639636),(938,15053034108739421585474),(939,8338811117012024787004),(945,131951059410985),(947,1134986279256858705),(949,139103388999853),(951,7674633757517434462344),(953,860257356205662311),(955,2576128490155799620174094440783916),(957,2150098844208105591415719610859524),(962,130857387352239),(964,1117012568181407864),(965,508967787298537521),(967,572017632124526614),(970,572010484829167671),(975,1040455772025577641),(981,68726725271643),(988,77380587593326034649776297),(999,507957),(1000,1035926876180766772),(1012,262471701406067351385574752260),(1014,8855473082259450224692),(1016,7583809553),(1018,7859137233649826865285),(1021,824258248953725061),(1022,77380144799411771899838671),(1024,129208119910569),(1026,1116972980930379896),(1028,990909030103941189),(1030,9187518950048657055799),(1062,14942159959821473955846),(1075,56631157776466),(1076,1058444876868173909),(1077,855785096552554646),(1078,69827377741886),(1079,51682885672982),(1080,563009333223923780),(1081,69825297276990),(1082,122604070346862),(1083,46733271162933),(1084,56631157776406),(1085,130857387319462),(1086,5838921748),(1087,572024230469492798),(1088,1153060609606951132),(1089,1153060609002799323),(1090,67624126308374),(1091,51682885484599),(1092,34088551882774),(1093,50583374045204),(1094,12684009522),(1095,434226),(1096,679989),(1097,119859049816219),(1098,1067452076055724084),(1099,1067469668241768532),(1100,12950091770787864870978),(1101,4464621033075656753200),(1102,139104396001476),(1103,1139548160517701693),(1104,572017632124526662),(1105,69827176415287),(1106,130300517498933),(1107,96113661366432238636785710),(1108,1153060609002799292),(1109,262470492037476332793191841836),(1110,7932928714643804070023),(1111,959370087072440467),(1112,563000534983155732),(1113,9445872508950931939516),(1114,468430992404308006),(1115,7010591510958125162646),(1116,140754199945385),(1117,972895730301034646),(1118,101166412488840),(1119,47834460618772),(1120,69825498669118),(1121,1139543212849635536),(1122,8191322751510926254246),(1123,9335052421375286984858),(1124,77380587521269540660576461),(1125,382843355748802580),(1126,131407076188334),(1127,8389533793),(1128,9445872508950126370985),(1129,572010484828921878),(1130,569517405619501529370367164550),(1131,696361),(1132,47833453879334),(1133,68725651447861),(1134,69827377766453),(1135,7583809577),(1136,69826572116009),(1137,3691053063),(1138,98410317651988),(1139,138555311251631),(1140,69827377725500),(1141,15168315597),(1142,1080988170416955598),(1143,8523276336),(1144,990910679573217485),(1145,1080963972637376566),(1146,69822679760934),(1147,69827377725493),(1148,32989040255012),(1149,636377351706853698213279768712),(1150,636377653089677302541762052244),(1151,1017933926403367090),(1152,81917643235364),(1153,68723033915428),(1154,68725651243061),(1155,45633759518740),(1156,572010484829143110),(1157,7584096350),(1158,69826572460119),(1159,4026867729),(1160,1121499673590669476),(1161,13540387581146570522690),(1162,2271904730338006202848682145497134),(1163,21103766337815877488550785764095967295),(1164,69825297047574),(1165,69825297047590),(1166,68723033915412),(1167,434224),(1168,833265998501306502),(1169,262468981064678267941168398340),(1170,2150190453584585897409895756611588),(1171,1062973763048087634),(1172,9298240005718211657924),(1173,76171182140342292813521032),(1174,636377653089681806139644616873),(1175,9335106447525834768546),(1176,8389042226),(1177,109408386940996),(1178,67103426624813153112998030),(1179,98964435861556),(1180,53332153114644),(1181,1237000),(1182,436895898602676292),(1183,8389402704),(1184,76171182126843590505758853),(1185,828762948898160788),(1186,15168209005),(1187,572010484829167686),(1188,108308070047826),(1189,68725986787381),(1190,139103389196452),(1191,11275468809),(1192,1121500773102297238),(1193,57179973910569),(1194,81919790981188),(1195,7583735849),(1196,70728949673533180319285396),(1197,1126024165750956215),(1198,140754200305877),(1199,1017933926738911415),(1200,616564868735153834017265303702),(1201,69827377856604),(1202,60151070112832410555760727),(1203,1139534965237235890),(1204,50583239802933),(1205,508963939007643716),(1206,139103388934308),(1207,563017029335531597),(1208,69822679752751),(1209,108307600261140),(1210,1548350),(1211,7583793193),(1212,1450044),(1213,68725987065941),(1214,414377898519330836),(1215,7584096348),(1216,140754200223957),(1217,8389115957),(1218,91813382119446),(1219,8389042224),(1220,117661570228358),(1221,14026547292),(1222,508960088904769544),(1223,5839167543),(1224,1080987062314016806),(1225,62128917102633),(1226,109408991060009),(1227,51682885550135),(1228,8389058613),(1229,463901001746030614),(1230,14831853662),(1231,572010484829044791),(1232,72542264363739312596639814),(1233,855785096552300595),(1234,999917878962200726),(1235,68727664943149),(1236,434184),(1237,98414813962278),(1238,47834460618805),(1239,130304812990644),(1240,2751643665),(1241,75868175800576053846638739),(1242,68725181440053),(1243,47834259308599),(1244,47834460635191),(1245,53332153114677),(1246,105011884277870),(1247,1017933926738911410),(1248,6510329941),(1249,314473646348532946167048814636),(1250,1237012),(1251,3837386685925653004295),(1252,69827176153135),(1253,277331515939624790701357154348),(1254,37480722203628425615786028),(1255,846777897297813668),(1256,1017928977325973682),(1257,50583374045237),(1258,67707520536675951590867080),(1259,8634116660276118233255),(1260,57179973926953),(1261,6174711890),(1262,1121496924677243028),(1263,1080956276055965736),(1264,14966071388),(1265,67623992074260),(1266,6641584539998488272936),(1267,32989040254996),(1268,68723168157716),(1269,68725986992181),(1270,3837386668333064380454),(1271,57179302821929),(1272,79173293711441),(1273,68725651431484),(1274,563000536661000252),(1275,1157562001888608368),(1276,8389492828),(1277,121504558489687),(1278,382843355278901268),(1279,1548336),(1280,434217),(1281,1121499673590669445),(1282,46733808017444),(1283,990909030103941253),(1284,1220630),(1285,6510256196),(1286,13221240917),(1287,1139534964297474181),(1288,47834460635158),(1289,1121499673590669485),(1290,6510256210),(1291,990910679572709509),(1292,67625669918740),(1293,3556835333),(1294,163845),(1295,83018967040070),(1296,963862685744357416),(1297,117661570228391),(1298,11275321397),(1299,1126024165952250003),(1300,69827377766487),(1301,7583793169),(1302,9298019301845659697300),(1303,828761849185075333),(1304,16912982191),(1305,124258572869796),(1306,140754199961781),(1307,90713736257556),(1308,1017921271952220180),(1309,15168282788),(1310,1024048),(1311,91816804614185),(1312,450613),(1313,972895731307806868),(1314,91812912341014),(1315,2150158270771006118244577354039340),(1316,8389320789),(1317,68725315903541),(1318,136903627808952),(1319,8523404687681584226503),(1320,4058752127208035762198),(1321,508963937195270152),(1322,68725181661237),(1323,7674638264415596716168),(1324,572024230469492830),(1325,1153058408905744568),(1326,136905372737720),(1327,15503769766),(1328,8302007728900404797638),(1329,1013430327178879174),(1330,972895730301067411),(1331,9150553435095270719608),(1332,8389304402),(1333,896317493198864519),(1334,131957435981998),(1335,314470321470415540720478142508),(1336,1319612968828518444),(1337,490949539357368390),(1338,569516195697485668369336287366),(1339,554003234286264390),(1340,69827377872990),(1341,77380144799408473029337248),(1342,1842020080779714564),(1343,999917878962077879),(1344,1040432681274720431),(1345,68726725238869),(1346,69827377668156),(1347,1013431976379195542),(1348,846777897163235461),(1349,124257968619629),(1350,1153060609606951100),(1351,127008760733831),(1352,572025879736934494),(1353,130857387475110),(1354,124255820914821),(1355,1022420481855627428),(1356,1022418282630906004),(1357,8523224525002509566087),(1358,56630687973398),(1359,1076461478293684399),(1360,828762948898250902),(1361,572019281995628561),(1362,828762946816958503),(1363,4685981960860727042096),(1364,1017928977191755954),(1365,8191183131675536392342),(1366,1080961229026295973),(1367,14228299911),(1368,1121500773102297223),(1369,9335065929974743187604),(1370,15973802182),(1371,69827377872958),(1372,138550679412790),(1373,138553900974141),(1374,9445872506202152796324),(1375,6493974569610130817105),(1376,846777897163571333),(1377,508963939007627272),(1378,968378385838825653),(1379,1787965339640979460),(1380,1139540462862303411),(1381,1130522268155822230),(1382,65541),(1383,62129588469808),(1384,8523224525001905701000),(1385,34088551628819),(1386,4161200147),(1387,8523620443),(1388,69825498669141),(1389,391851654649405462),(1390,1153060607593251003),(1391,108313439215748),(1392,122604070322238),(1393,572019282063188035),(1394,1139543211977179324),(1395,8117540287063797440645),(1396,1117015317564457080),(1397,222655533981702),(1398,119860593524862),(1399,855784545655636019),(1400,62128917225549),(1401,62871706577752443080212613),(1402,335894),(1403,16912310332),(1404,8389484636),(1405,69827176046639),(1406,999917878962176135),(1407,69825296998447),(1408,1220616),(1409,9150431836806961201300),(1410,743151115872550920),(1411,33539064520742),(1412,51682885673015),(1413,98410317652004),(1414,9298127387684947132540),(1415,30239858483222),(1416,130306356584580),(1417,8389361709),(1418,9150431836806961070117),(1419,468430992672219143),(1420,5704589317),(1421,468430992672809039),(1422,57177356419108),(1423,119687567288490562035482690),(1424,262470492037476332790708486148),(1425,77380587498732848476881044),(1426,8523702366),(1427,8523595835),(1428,990910129817288852),(1429,1153060609606778989),(1430,69827176439887),(1431,8523849787),(1432,108312969494662),(1433,335892),(1434,57181114761233),(1435,3691323399),(1436,3837107435808439205893),(1437,76170185763930494244798588),(1438,8523251546600273789063),(1439,105011884277854),(1440,968378385771675814),(1441,972895727079120967),(1442,69826370846779),(1443,131957436178606),(1444,68725181653069),(1445,15053047628335000698926),(1446,1819512527466668073),(1447,8523218991),(1448,1085494518957400239),(1449,981902380337037398),(1450,2576128491365168170659189658861612),(1451,212945636025596127444004290564),(1452,121504558719036),(1453,3837386668332527419400),(1454,9335183041156771053688),(1455,1153060609002537147),(1456,108308875231240),(1457,8634058124478226407589),(1458,8389402718),(1459,8389607521),(1460,122408425186410819356295234),(1461,119688342092277903713206338),(1462,1121517267924459668),(1463,1080987069898653895),(1464,103366442524835),(1465,999917328870326343),(1466,999917328869679127),(1467,7859209291242790887558),(1468,8389001261),(1469,972895731106570438),(1470,8523413684433464918150),(1471,14966071376),(1472,7969961829224420221008),(1473,7969952822025031950483),(1474,138555311235258),(1475,887308094182588581),(1476,6493974569610130817159),(1477,66801010733996155004666020),(1478,131957436063918),(1479,57181114851396),(1480,180231),(1481,5436399638),(1482,972895731106242695),(1483,792726454291169289),(1484,56628540227631),(1485,17614360195764928077450771906454241284),(1486,468430992672694351),(1487,5436383252),(1488,8707881120222623891621),(1489,68727664902197),(1490,138555311210687),(1491,1747458235386396716),(1492,6510329873),(1493,828762947890700311),(1494,9335178533710866424028),(1495,1139548160853287132),(1496,5704589329),(1497,13154680941),(1498,131404995559591),(1499,124255820685381),(1500,69521204589670402033369222),(1501,8486475169637499846790),(1502,62129319985231),(1503,572019281996005438),(1504,126455112474729),(1505,455617246650654000223711969343),(1506,132506319233197),(1507,1080956277666684968),(1508,77380587498746592842129556),(1509,626464158657640977000998150292),(1510,1121527164602957921),(1511,15839584420),(1512,15839584452),(1513,824251100920053800),(1514,959367887847833733),(1515,972895731307823254),(1516,7859128219301800099880),(1517,127006882062471),(1518,139104932995256),(1519,69520245219352135872135336),(1520,136905171460193),(1521,3837206520499544596488),(1522,1035925232349929606),(1523,9445872506202488479932),(1524,7969961830873688367239),(1525,68725987041367),(1526,5839020087),(1527,9187519004481194483847),(1528,5704802357),(1529,5704925252),(1530,57430728687705873198104658),(1531,137454457340082),(1532,6979870728),(1533,696337),(1534,990910679573217413),(1535,696342),(1536,8523849813),(1537,1237077),(1538,5704687666),(1539,15503753380),(1540,9335174030110164943016),(1541,434198),(1542,69823015346224),(1543,13503584177088541343783),(1544,549493036112338997),(1545,9335065929974743187652),(1546,8523224525002509721750),(1547,65592084914379326806704292),(1548,8523849820),(1549,69825498636373),(1550,8818543570815791923350),(1551,1139534415481462938),(1552,69822679760918),(1553,544974042382540808),(1554,69822679785494),(1555,727940178971584252433408524294),(1556,57430765657755210121388052),(1557,1139548160517439581),(1558,76473450434700800018350225),(1559,8120721449),(1560,14647174191377277050886),(1561,127006882062505),(1562,959366236768223379),(1563,1040453574143393927),(1564,131956831363177),(1565,9335133469123128721429),(1566,69824827285557),(1567,508967238012370985),(1568,544996034964373574),(1569,136905372737752),(1570,779215655408902277),(1571,136905372737751),(1572,62129789796369),(1573,69827377741879),(1574,1135039063399170237),(1575,101717040758837),(1576,999917878962151559),(1577,14832099453),(1578,8523849783),(1579,77682819084261787967070377),(1580,139104396001444),(1581,1121518367436087431),(1582,391858251249369095),(1583,1017930077709828228),(1584,4464607518428148080678),(1585,6308945987),(1586,1062973769558466741),(1587,9445746396616224137297),(1588,12080816263),(1589,180241),(1590,47832917008437),(1591,1058464118254067760),(1592,5838921736),(1593,572025878663061559),(1594,8191322758109539254407),(1595,1237033),(1596,7584096341),(1597,828759099802157076),(1598,131406002446470),(1599,8523413693230698774662),(1600,544958097450631176),(1601,572011034853392434),(1602,136903694672041),(1603,76473782525619976647909458),(1604,140754199961769),(1605,572010484829134927),(1606,46733808074805),(1607,9445818463007295275182),(1608,116561924366501),(1609,9445872508951267483824),(1610,1139534415213011092),(1611,14966202465),(1612,8389533741),(1613,123314344747336099095494722),(1614,468430988847120391),(1615,1153060606586691772),(1616,1153058408301519029),(1617,2751643668),(1618,47832447131668),(1619,121510263562405),(1620,1062973771706171589),(1621,6912925715),(1622,495453140528414807),(1623,47832446959624),(1624,9445872508950931742893),(1625,10846928735012546469897),(1626,51682885648403),(1627,311992929976338370547801489474),(1628,47832447107091),(1629,1315079681783144452),(1630,508963937866604583),(1631,1139534415213011140),(1632,2515298598550982996049172416266306),(1633,119988322765148401027850244),(1634,68727664771117),(1635,999917878961578119),(1636,1040455223477985427),(1637,69826371084375),(1638,572017629976780822),(1639,2576128491667288936085707345477676),(1640,46733271195701),(1641,1153060609606779053),(1642,1022438075987951764),(1643,6510329933),(1644,139104932995288),(1645,1139547611097129129),(1646,252559716987521837668862312452),(1647,262463237744553761983627837444),(1648,172882053839365383047538598449724981919748),(1649,8781690611767021191318),(1650,130857387352233),(1651,72846488530926476014780590),(1652,262460819745340580137078677510),(1653,508967238012510256),(1654,1008926177124515936),(1655,262470492037476332790507159556),(1656,1819512527600934953),(1657,999917878961954963),(1658,77380587570810235804811452),(1659,1153060608667254963),(1660,549710667369995814319500083332),(1661,4686022496006420889679),(1662,69824827506767),(1663,12685050031),(1664,262469584900317699310814085140),(1665,1040455773166289031),(1666,1040455773166313607),(1667,119687567288493311217205314),(1668,13503521126143398363185),(1669,68725181481013),(1670,2150158272886700103058918511525892),(1671,71031144171854860137455698),(1672,140754468823228),(1673,20771378196846996932004104412875571244),(1674,1071983720075411495),(1675,130857387704359),(1676,9445791415012325826645),(1677,117661570228361),(1678,109414628261968),(1679,130857387704455),(1680,4685981958661636628528),(1681,8670816492540652830854),(1682,3837386668332997222408),(1683,2576168108166508387948204992708652),(1684,57177826205732),(1685,572025878663045180),(1686,20771479616327491572077834781940203566),(1687,129207046414514),(1688,1058464124227739829),(1689,130857387212871),(1690,126457663250575),(1691,68723033800724),(1692,116561924366485),(1693,1062973768954380456),(1694,57181114834952),(1695,626473226450000462390811525308),(1696,1116994424695840936),(1697,69825498636343),(1698,2150170653798360943369593620054020),(1699,4685941425714160394281),(1700,572008833883758630),(1701,47833453936695),(1702,15771099191),(1703,15772057661),(1704,9187491977934352736390),(1705,9335065929974877429893),(1706,11879309367),(1707,4685981958661636546622),(1708,1652879341253935148),(1709,126457663250599),(1710,572013783833829438),(1711,810742502202318997),(1712,69827377856572),(1713,15772082281),(1714,3691151379),(1715,4685981958661636546615),(1716,69826371108919),(1717,109408386940936),(1718,34088820334630),(1719,572024229798355023),(1720,1416251145350923403465979704879251886285619240),(1721,71939757061036728449376367),(1722,1071985916212748390),(1723,8670393100841446129708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610896,get4 s2610896 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610896 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c9c4398d711a1d 0x358c0d780910b42 0x216437488870fba 0x24412682451aee) (w 0x343e169886a910f 0xa44013826f1985 0x38c646811d051a 0x1f1454388170ff2)) (q (w 0x1b7c08885231a1e 0x35343ee88590652 0x1ba42d08325067a 0x330e0488245049a) (w 0x1ba42d68d730d2d 0x1240c84d638122 0x358c3ee8d49110a 0x2c9c2ed86db0da2))) (q (q (w 0x6bc2d086950d2e 0x244122824d0dd2 0x22aa661c8591986 0x330c4134d6383f2) (w 0x4ae41a812b110e 0x2622443c86d10b1 0x29646ba4cc380b6 0x193c04886e90b5a)) (q (w 0x4aa2d6c12b10b2 0x35343ee412b910e 0x1ba2095c12b0b5a 0x7ec30145ad9002) (w 0xd6c45f48018c12 0x93444f8346910f 0x4aa44fc5ab0b62 0x1ada095c0911216)))) (q (q (q (w 0x47407c80fd004e 0x14446b8c3af022e 0x4ac3fc85a10a26 0x222c06e8859079a) (w 0x180a6b9c0dd117e 0x333c1e48d7587a2 0xcbc1948347049a 0x2443fc85a10d1e)) (q (w 0x21641a18d778256 0x13e42d5868705fe 0x21546b988170b62 0x3f45c84d79906a) (w 0x37c06886af1723 0xbfc3fc85a11a02 0x16c427c85ab0d0e 0x45c05881209a03))) (q (q (w 0x1f141d380cd0266 0x1b8c36f86c51a02 0xcbc1948347049a 0x144437480910b42) (w 0x1a1c17f812b10b2 0xd0c2d884f90b56 0x13e434382ff1af2 0x16ac2d88d73102e)) (q (w 0x1f72362c83510aa 0x2162680c6c5131e 0x13e434382ff0182 0x1b143ee8d01102e) (w 0x20d442a85ab0b62 0x340612286e28d8b 0x232c148802d0ef5 0x343c19e824d0f8a))))) (q (q (q (q (w 0x16841928c6f065e 0x216437480910ff2 0x22b46914c6f81ba 0xbfc6a782d304ee) (w 0x3d43748c6f0686 0x37408b811d0086 0x2aa637c6c5104e 0x13342a0813100fa)) (q (w 0x16ac2d88d110d0e 0x52c0a2811f0126 0xd0c3f882ff0ec2 0x7c40f6832d0676) (w 0x3d409585050122 0x37408b811d00c2 0x215463787dd10b2 0x2bf437e4093906a))) (q (q (w 0x3043ee41ed99e6 0x1a1c6a982ff03da 0x205c27c84a10886 0x1b1441388590126) (w 0x4ac28285ab0b62 0x2162049c83510aa 0x10dc50a41ed8a1a 0x16bc2d882770c7e)) (q (w 0x91466886e283e3 0x227c3048b6905fe 0x133429684db1a32 0x1a9c09587f90b42) (w 0x14ac04885fb037e 0x105c01689228677 0x14d422b845d12fa 0x168428785db0676)))) (q (q (q (w 0x4ac2d688410ff2 0x38c08b811d0086 0xb604881f10f8a 0x21620f8c4db0a69) (w 0x16c469f402d805a 0x14ac2d583c1076e 0x1f746a6834305fe 0x24c42a8451005a)) (q (w 0x11c02282f2805b 0x138c29a42f381fe 0x4aa1dbc4170677 0x25fa1e0c09303da) (w 0x16863438541899a 0x16c46a6834305fe 0x34c43ee80910b56 0xb440b83c1104e))) (q (q (w 0x302a1e0c09310aa 0x7b441345ad81fe 0x22342d041ed8256 0x16ac2d88d2f04d2) (w 0xf043e281ed0122 0x2154049802d102e 0x2440df88510b32 0x24e6b98826805b)) (q (w 0x1b420f6c3a70dd1 0xc941a143c18db6 0xc540cd82cf0b43 0x3ac08b86fd01ea) (w 0x9dc0f687f5019a 0x7b601686e905a6 0x16ae3ee8d4d05e9 0x1f1440b802d03da)))))) (q (q (q (q (q (w 0xf2430140938126 0x23a20f6c5b50cce 0xd0c42c802d1aee 0x24c0168827061e) (w 0x21643b988408127 0x9dc0888c151a1e 0xb4374809105a6 0x16ae049802d0b56)) (q (w 0x16be1f583ef0735 0x44454345b186b6 0xf061e081908d8b 0xb4335845f0519) (w 0x193c2d5886888bf 0x141436246e9805a 0x4ae40b88350256 0x1f74135831908bd))) (q (q (w 0x205c25084430256 0x20d4016864f0dd2 0x21642d587c50126 0xb6048802d119e) (w 0x24e19783290dc5 0x214404885990059 0x29dc43f402d837e 0x10e44b740918bb6)) (q (w 0x6fe0bf857a8257 0x18942bb445f859e 0x1ba62ed8a590b57 0x271a20cc4e10831) (w 0x6c414546fd831a 0x1d8601a836e8363 0x1dce03180fd0231 0x1f161fa83eb0c11)))) (q (q (q (w 0x1f761a383110125 0x29f435b837d0909 0x774370863086fb 0xfc453c41dd8b52) (w 0x1fe628984810dc3 0x2c820eec5a703b9 0x8740c948178966 0x326a413c1b9037a)) (q (w 0x115c285811714fa 0x76413a48358872 0x12d4413863102d2 0xdcc3f486d10d9a) (w 0x1ab435a871300ea 0x3f407c80ff14fa 0x7741e68481069a 0x3f407c80ff0012))) (q (q (w 0x12d658c8481069a 0x12d2329c6530cd1 0xa1422b845906ee 0x37443784390902) (w 0x27641f583ae896b 0xd2c53e800903ba 0x2c6423f80f901fe 0x12dc3b98457079a)) (q (w 0x10e422c8285096a 0x776301884a8013 0x14d2004c0091945 0x210622a84b5878e) (w 0x18c2004c0dd0011 0xcb4349485185c6 0x6e465d81ba90ab 0x21a61c8811c90b3))))) (q (q (q (q (w 0x10e4446c4590902 0x12141c88118913f 0x271e013811c92fb 0x20d621c8459106a) (w 0x9c53e85390f65 0x227c25b897d023a 0x11641e687a90f3a 0x26004843908ae)) (q (w 0x227e21c897d08b1 0x182a4bec5730575 0x3740044a1584a6 0x168c2d48ba28013) (w 0x2d343ee834498df 0x29f429c87cc8fbb 0x1ad413a45398f86 0x1e64071888c84eb))) (q (q (w 0x223646b80090872 0x328e53e80271435 0x227c3d98513075e 0x11641e687a90f3a) (w 0x223425b843908ae 0x2446b879901c6 0x223618286528013 0x33461b0837319dd)) (q (w 0x1b7a679c251159d 0x69c2c34c319862 0x193459f82ca9a23 0x135c2748cee967f) (w 0x8c59c4d1981ca 0x8c01481bc9673 0x16a42d386309a47 0x34c636688589a5f)))) (q (q (q (w 0x34fe2d1896310a5 0x35360b1830b0521 0x15aa6a7c5e30d2d 0x21c02f4d738ba2) (w 0x195c170869480bf 0xbfc51b8abc9aef 0x170c572869d146f 0x170c51b88a89af3)) (q (w 0xd741bc8cd0946f 0xde01b820e99a3 0x83e1bc8067073d 0x35ee3df869d0f8d) (w 0x4ba6bec2010379 0x18cc2b24d7f80fe 0x360e06a8d189b03 0xe8a569c10115a5))) (q (q (w 0x17440be4d858046 0x3626128860a9b0f 0x2f42096c12d0685 0x7ca6c5c7c1112a) (w 0xb404441f3805a 0x250601689408113 0x25623a5c02d0e95 0xb447d4959805a)) (q (w 0x24a6016892891f7 0x42497c02d125d 0xb400b4011805a 0x6e016801a802f) (w 0x25825b1c02d16c5 0xb44eb4961805a 0x275e1008168805b 0xb3a6c6c0110e91))))))) (q (q (q (q (q (q (w 0xcac3714d8f821a 0x360e6c184589b23 0x364e008801b0e7d 0x4400d80170e89) (w 0x365e1b884849b2b 0x317606b826b18b9 0x363600d80171b19 0x36660b785c70acd)) (q (w 0x366e0b785c70ad9 0x1c3a3abc2ff0ead 0x1ed26cec0110036 0x10e462e4d9f81c6) (w 0x368658b8c2698bb 0x46c35b80470909 0x368e21c80d314fa 0x1b8a6d2c2d30011))) (q (q (w 0x1f2a6d3c3010616 0x86c4974da981ce 0x36b62e1856c9b57 0x12126d7c43913b5) (w 0x5641544db186f2 0x38c3e34db382ba 0x40e0818db09b6b 0x1be26d1c0e11b45)) (q (w 0xc141a14db182e6 0x36e60b98c069b6f 0x32da6ddc08b0141 0x368c41a4dbd8966) (w 0x368e6de8dae906b 0x36f61b88c330fa1 0x36fe12c825f03e5 0x370619c833703e5)))) (q (q (q (w 0x326a6e1cc331091 0x116241ac50b106a 0x36ac6d84dc5879a 0x2124368857b031e) (w 0x3e40138c150d5a 0xfbc1fa80f501fa 0x368c22c8117023a 0x9dc6d284e901ba)) (q (w 0x1e5c46b87b30872 0x20d43f28a4910ca 0x1fa6d2cdaf1016 0x4bc19f81ff012a) (w 0x1b041688121064a 0x2124357819d0d7a 0x4741488575004e 0xc34134862d04da))) (q (q (w 0x3d407e80f9180a 0x368c1f783f5090a 0x1f340718459079a 0x12cc21c88351b4a) (w 0x202c46b87b31b5e 0x1a2203fc98f0fca 0x33446c14095841a 0x7fe26b843906e6)) (q (w 0x364a19fc0171b39 0xddc6e146c1802e 0x1ecc58487e506e2 0x1fc21c848111ae) (w 0x20d613b8c1480ff 0x2c2619582450689 0x2b4c6c1c2230321 0xfa41d74cb99972))))) (q (q (q (q (w 0x14cc56c8cd714fa 0x364e1a6850d01c2 0x363a6cec0b90e91 0x225430d4d8f8336) (w 0x7fc22a4da38f8e 0x1b4437986ad06c6 0x15cc113804d0322 0x10e42428ccd0576)) (q (w 0x12161b08d0c83ff 0x17a422c84151b09 0x1bcc356874306c6 0x89c0c886d10db2) (w 0x352432a83f10ae6 0xcb445181010d2e 0x10e4240804b11ae 0x1d1a080c07f10de))) (q (q (w 0x1ada1b1c107021a 0x35c21f8c0d301c2 0x222c22c8d0d879a 0x144421c800101ba) (w 0x241d3807f0a26 0x144446b81fe8013 0xcb45698bed0a26 0x222a0ffc0ff00fe)) (q (w 0xd2c28985111a1a 0x1fc21c80cd08b2 0x178c34940098012 0x343619c88b695a7) (w 0x35c637c816b1b81 0x361649782310395 0x34626b8c92f1ae1 0x12c22c8455015e)))) (q (q (q (w 0x33f4240834d10de 0x320a68cc07f0872 0x29f413a8c838e26 0x346407c836119a2) (w 0x12c1a68b2706ee 0x2443784390902 0x10e45f9427580fe 0x334645b892e97e7)) (q (w 0x12041a6810104e9 0x1fb2004c4390012 0x339213ac5d919ca 0x14e268ccc3314da) (w 0x222c44f83cd138e 0x1fc2888bf301ba 0x120229cc0090f6e 0x10e43da85391b7a))) (q (q (w 0x14e646b80090f32 0x1edc29c81ff0201 0x4064d680098012 0xd020ffc2010515) (w 0x154a29cc6931a12 0x117a4e3c69d0846 0x2bec1a0445f864a 0x24651889e9b4b)) (q (w 0x14441e683af08a6 0x4041a5807f0a26 0x307203fc00913a6 0x1e7c2c28a6d0672) (w 0x57460a8782913f 0x30762e18d80982b 0x114c4344ca39102 0x40403f84390902)))))) (q (q (q (q (q (w 0x406537869680ff 0x274a434c6d30e21 0xe6a004c00900fe 0x1adc641407f8792) (w 0x20fa1e4c361090a 0x16940bf819d0aee 0x36e441f49d38b4e 0x1ea42d385a5195a)) (q (w 0x11641ad88d70012 0x243e1843901ba 0xc9413281169907 0x9a42d288570d26) (w 0x9ac3ed80e313a6 0x1ea42d384390c62 0x242d48c8311ae 0x43408388048013))) (q (q (w 0x31fe63f858684cb 0x3222641ca6d0b09 0x364c2404dab8d36 0x36126c9c43910de) (w 0x13741054d858546 0xa9c4978a2c9b5f 0x97c68d81d2945b 0x8ec536840303e6)) (q (w 0x18ec167887b0f3e 0x25b20e9c2cd04fa 0x17c42c24d1b82de 0x109421587889b8f) (w 0x26dc5c985349b93 0x14943c44b9381fe 0x373629289c69b97 0x19fc12c85f30c3d)))) (q (q (q (w 0x176c53b4dcf925e 0x3746266888a94ef 0xdba6e9c96d03e5 0x2a5c6e94dd587b2) (w 0x754117892f0e3a 0x2c442b3471d83a2 0x5cc45e871c9ba7 0x159c01e8b108e3b)) (q (w 0x5ac0f948bd8ad2 0x2c4615382ad04f2 0x34b26ebc2f30235 0x10e454e4d2d8b6a) (w 0x191a6edc0ff1bb3 0x1e543da4ddd8d36 0x37861b789289bbf 0x373a6f1c17506dd))) (q (q (w 0x157462c4dcf8846 0x7cc0168dc69bcb 0x37a6319865f1bcf 0x37ae27984fb1b19) (w 0x2e8a6d2c32f1b49 0x4624f1c30f13c6 0x17642c44ded80ca 0x37c60ce81d29bdf)) (q (w 0x31fa6f9c35b1765 0x16c2ae8df5833a 0x37044b04df79866 0x37e6242845892c3) (w 0xd526fdcc3d0fc5 0x113c5fb4dfd94d6 0x41c086872a9bff 0x139c26a88aa9c03))))) (q (q (q (q (w 0x152e2a585be9c07 0x1d92702c5c70c3d 0xce41684e079456 0x382e0ce8d191c13) (w 0x37d2706c2ff10ed 0x56c0e64e0f821a 0xdc46f74e1182b2 0x144432a8a589bdf)) (q (w 0x38563198d1a9c27 0xa34147830b02cd 0x97412b81f29c2f 0x3e421c8df89c33) (w 0x13ec3c44df981fa 0xc9c6c84e1b89e6 0x2ebc3198c589b23 0x9f46e381f29c3b))) (q (q (w 0x387e6e082d10c76 0x1974211842916c5 0x2ebc70e87b91946 0x28ac0a587649c43) (w 0x389601282909c47 0x2a8a6f8c2d71be1 0x13346bc4e2784a6 0x35e622c845706b6)) (q (w 0x7ac32e83210d09 0x31fc1c28a6d002e 0x173c0e08a5f0b0a 0x13345e885690ba2) (w 0x11e422c845706b6 0x38a62ae86470872 0xb5c3244e2b8fb2 0x38b61ad88ca8c93)))) (q (q (q (w 0x154a6cbcd970b05 0x50a717c40107f6 0x38c62fa84070812 0x2df2719c9bb1079) (w 0x8e452f4e3598fa 0x121271bc5f71312 0x35340b244858696 0x37044978a1282cb)) (q (w 0x284e16a89511542 0x15a271cc5ef0c31 0x161a6c3c5651b0e 0x57c62c4e3b80b2) (w 0xd6c51c4e3d82b2 0x1e6271fc8bf1473 0x3792720c7c70b36 0x3344b94e4382e6))) (q (q (w 0x1334319892692e7 0x249e2e188a9151a 0x161a722c2330f09 0x147c4494c839906) (w 0x1f220a0c1470282 0x29624ddc8391376 0x3f40b24e478c4a 0x38f671e878c82cb)) (q (w 0x30443e14e498b36 0x39362668a369c97 0x2bb2727c5c90c45 0x172c0f94e518bde) (w 0x18cc32f8b510d12 0x96c52b4e538d0a 0x3956117861a94af 0x186272bc2db0c8d)))))))) (q (q (q (q (q (q (q (w 0x8e472a4e598be6 0x396e6e88c089cab 0x32a62ae8ca917a1 0x218a72dc0dd1cb5) (w 0x81c2b34e5d9836 0x5fc6f74e5f9a76 0x1a441948a6e9cc3 0x2d440f94a6f8d2a)) (q (w 0x37aa731c6330cbe 0x38e633f853d1c72 0x15942b38c9f1921 0x170c34c8a8d0c66) (w 0x39966e08146993f 0x25a2733ce5b1375 0x1a7421c88a9099a 0x8347168abc92d3))) (q (q (w 0x3744440865f0642 0x25a417f869d0b86 0x396c73387c901ce 0x38b66e0874a92d3) (w 0x2a9a719c69b1c65 0x229c1454e5b8b22 0x399e1e589cc914f 0x364a031c0630235)) (q (w 0x2c71a4e698a1a 0x2f842ec8c3e9cd7 0x2cca736c41b0b3a 0x39c63d98e6f81ce) (w 0x38da704c1a31c11 0x1e1416885f5021a 0x361a71bc1a30672 0x39d60058e7386de)))) (q (q (q (w 0x16142c181a71311 0x347394e778bee 0x256c73b83bb089e 0x17442e78cff0642) (w 0x39de2ae86810d0a 0x2562e8809512d9 0xe7c07e80f90909 0x39e61bb80751bb2)) (q (w 0x39e273dc20d0ad5 0x39e643385130a22 0x7ca73ec68f0c11 0x25431b865f1c6e) (w 0x1e6c6e8855d1cee 0x1db423c84510d56 0x37e46ec4dd191ae 0x1e9c43385130a22))) (q (q (w 0x1e743d484391ba2 0x37460738e7111ae 0x38cc34d8c1b106d 0x24c1a04df99ba2) (w 0x9442ce8cea9c6f 0x35343868e369ce3 0x178c2f0870d1b4e 0x136c2678e710b4a)) (q (w 0x136e1288bf11116 0x10e422c855d1471 0x39e4418488b861a 0x10e426d88331116) (w 0x38c2ce8e330d36 0x369a26dcdd11bf2 0x306c3d2488b848a 0x37443d9869b1473))))) (q (q (q (q (w 0x2ccc3cc44db89b6 0x25a406e84db1a9b 0x374618687c889b7 0x25dc42d4df989b6) (w 0x37e426d89690f5e 0x324263844e92d3 0x9f44ad82fd0193 0x19e03381ba85fb)) (q (w 0x1fd2263c03915bd 0x12846a947f584ee 0x20d6169883495bf 0x33ca649c69d1925) (w 0xd3c4914cf38b36 0x2a9e2c68aa69247 0x1312692c5951a49 0x19946c544c58946))) (q (q (w 0x2c465b88b109aa7 0x34b26c5cdb312b1 0x193c1584d2d8b46 0x27b60c589ec8563) (w 0x361259fc637167d 0x36cc516429f853e 0xe0018cb8945b 0x270a65cc69d1b9d)) (q (w 0xd2c1e449c3964a 0x296e34d8a5a8793 0x2f6a685c3191a15 0x31e441e4d8594d6) (w 0x199451a869b13ee 0x32943f24db389b6 0x1f926d9cdb30f66 0x5dc6e04dcf90fa)))) (q (q (q (w 0x38ce0ad892e9bf3 0x210a71bce670c11 0x28e2733c59d0b2e 0x2ccc3cd82d51bba) (w 0x136e26d8db3131e 0x1f946428dab0951 0x136c43e847908a2 0x28e634d84a8931f)) (q (w 0x35e43ef858f1c55 0x1ed460d87d70d36 0x306e004843905ae 0x306c3258ddd0951) (w 0x388260dc47908a2 0x327c34d86451c72 0x17ec7144d798f8e 0x1a6c6ed87c11af2))) (q (q (w 0xabc61e8ddf0f7e 0x136c4c784511836 0x22e451c864a931f 0x114426d898f05b2) (w 0x67444f44db88f2 0x263e31b82d0913f 0x26ea28fc51f1b95 0x239416849bb89b6)) (q (w 0x26246e0810d061a 0x33942ae84031a36 0x1e4423c819d1866 0x13344ed48e589b6) (w 0x163c42d869d1c42 0x10e44dd88e5108a 0x136c4b480090f92 0x136c3e486ab0fc2)))))) (q (q (q (q (q (w 0x25a62018cc291cb 0x13341ad8d810d0d 0x20e426d8e5c9377 0x2ccc3d749db89b6) (w 0x386a60dc4db1473 0x5cc6d88e1d1972 0x1f844728c1b0f22 0x18124edc9db09b6)) (q (w 0x2a044224c1b840a 0xb4c6d8858f125e 0x9dc3c88a390012 0x276c42d88e50fc2) (w 0x7ca26dc87d09b6 0x37426d48e58be6 0x276e485884289b7 0x1b9251cc4250aa5))) (q (q (w 0x2c426bcc24d048a 0x26ec22b4b11925e 0x20c24ddc439117e 0x321a6c0c7a50b2a) (w 0x1dac2b2829d1cc6 0x1eb42e1855d179e 0x16642cf8bc10eda 0xb7416f80090872)) (q (w 0x2f1a643c4db0c82 0x39243b64bc78b3e 0x352473086969b67 0xdba6e5c50d1212) (w 0xc3471f4ddb87a6 0xcb46e54ddd81ce 0x377e72a8dc69b97 0x170c2ae8927125e)))) (q (q (q (w 0x38a62cf87a49c37 0xd6c71484df08a9 0x2421c855d0aca 0x245e085c309b6) (w 0x18ec1654e2b89b6 0x15745d08bce9c73 0x38fe2e18bc11743 0x249c71f8e1b1781)) (q (w 0x36cc21c8e2b0d3a 0x245e384db0012 0xdc4508492789b6 0x67470f879f01ea) (w 0x38ae09384ca9c37 0x176416883250d2d 0x3d42c385890c76 0x1434484848306e2))) (q (q (w 0x1ed46e587be8907 0x15941ad89ac9b97 0x372a71fc55d0b86 0x10e471f87cd1c36) (w 0x157468d85fb1c7a 0x13ec1b74dcb924e 0x5d46e5869d1c42 0x11442ae8bcf0aca)) (q (w 0x36b26e5c5c3124e 0xbfc1ad829102c2 0x170c21c89bb08b2 0x386e086872c9377) (w 0x1f024ddc0e31375 0x372c4dd8e3f8b26 0x2e4a4ddc4db0012 0xe444844b938872))))) (q (q (q (q (w 0x372e21c88bf023a 0x5cc6d6835b17e5 0x7ca4ddc9271376 0x1a1256ec92f15ba) (w 0x8ec68c4bf38c66 0x1f1c2c687c09c93 0x39762cc87de9cab 0x26ec738c5990f8d)) (q (w 0x15746ee84db0012 0x39de07a8c249bbb 0x26ec0048ddd1871 0x221c6dc4ddd89b6) (w 0x2461c89271bba 0x136e06e89bb09b6 0x21cc3488b2d122d 0x245e137828e910f))) (q (q (w 0x2572493c0f9022d 0x1e843d289bb8d36 0x5442544ddd8f5e 0x54666c85c31812) (w 0x30240a8895d1951 0x2d820a8c6990b86 0x2e845724ca986e2 0x28842994e798b86)) (q (w 0x13f419f4e7f88f2 0x106c73f4e8189ea 0x37740a887ad1cff 0x136c23c8b330f5e) (w 0x122401d84769bbb 0x6cc1484e8386da 0x143459f41b3868e 0x3a1618681b2967f)))) (q (q (q (w 0x82c3d94e87823a 0x1ecc59f8cd29d13 0x3d47168e89099a 0x2ccc3b6879b022e) (w 0x334e6ee864105be 0xe4c3f4843f1211 0x207a484c06d081a 0x512744c4db0416)) (q (w 0x3d428282cb1126 0x361a449c1170a62 0x23410c801116c6 0x53449a809d013e) (w 0x3d429588931c72 0x2762988505022e 0x27e19287cf0f99 0x143404f809d0e95))) (q (q (w 0x3a2429884fd09ea 0xb7c266867d0cf2 0x276320811701ea 0xd1435a83011699) (w 0x1f3442b880b0686 0xb3204fc325167e 0x2f3a10cc15d02b6 0x1744449c687041a)) (q (w 0x224a49ac2cb0c6e 0x24d404f86a70b96 0x334c295809d1c5a 0x3e408e806b0ee6) (w 0xb7c08b80f50432 0x268a04ecddd0c82 0x27e1a1828d064a 0x1e6408b80f5061a))))))) (q (q (q (q (q (q (w 0x377432082df013a 0x1dce6458532813b 0x224e3da8e850f35 0x2d3a04ec09d023a) (w 0x17445f349358482 0xd0c67b83f69347 0x13e44d182ff042a 0x3a1c3d087a51c5a)) (q (w 0xb7c07a821909b6 0x1a7441e43f78c82 0xd0c44583449347 0x1b435a488b8126) (w 0x7d43d987ad1116 0x1ea43d28e2d0d3a 0x4741fb8e870f3a 0x86407e80f9013a))) (q (q (w 0x377432082df01ea 0x47408b88931a9a 0xfde1978ad2813b 0x51a449c2191c59) (w 0x155a669c525011a 0xd9c2b545578956 0x3bc2384d878b9e 0x19742228a2717fa)) (q (w 0xd0c1928aee9bbb 0x2bbe0ce830d051a 0x15bc16b8c1503a5 0x3d457741d3833a) (w 0x305604e8aef822e 0x2714716c5a105a1 0x3a1e14682691d0b 0x8c40f94e89833a)))) (q (q (q (w 0x1f1c48687cc8463 0x1f243df8cdb1d17 0x1ee260ac09d182a 0x14cc298840b099a) (w 0x1f94286890b0fbe 0x1f9428688f29d1b 0x1f5c746869911e7 0x305604e8c150fc2)) (q (w 0x1a04649842316b9 0x387c10a825f11a2 0x36ac3c8819d1ca6 0x3a367048a6c96bb) (w 0x2fcc31b85850f3e 0x227a5f9c19d0d0a 0x5842ae8d870a3e 0x36ac07a881b0522))) (q (q (w 0x28ac3b2814b09b6 0xbfc747cdab10b6 0x206c27c8b5d17e6 0x136c6d580f50f92) (w 0x3a4627c8e2096bb 0x37425aecb5d022d 0x1f2434e8e8f1b56 0x2d765ae81171b56)) (q (w 0x2d743f089bb0fa5 0x2d7604e84db182a 0x1efc3e689fb1ca5 0xc3474349fb8ee2) (w 0x27ee0ce89fb182b 0xd1c08e823f172d 0x23447318880972f 0x82c29984cd0816))))) (q (q (q (q (w 0x1dc43df87cd0a1a 0x27ee4fd82ff1d12 0x1efa6d5c24d0125 0x27ee4fd8aef1d16) (w 0x120c313843f110d 0x1efc3e6850d19ae 0x17ec57787c30f6e 0x1222443c19d0ade)) (q (w 0x1d246e8c55d02ea 0x1a9a729c10d020e 0x2d744fd8641110e 0x21ec4b24887813a) (w 0x1a4419285d90b12 0x1434241862710e6 0xd641aa879e8907 0x25967248ce48b13))) (q (q (w 0x23442aa842f0ea1 0x1a743b8819d1c3e 0x8340f948d1938a 0x33fc7428b9704fa) (w 0x1dc40ce8bf305fe 0x377409449fb89f2 0x50429d85490292 0x1e7c5368339047a)) (q (w 0x18ec13e827f10f6 0x27ec70584f9033a 0x2bbc3dd88d11ca6 0x506443809d09b6) (w 0xc0c1888d010689 0xb4474283250a77 0x1b8a443c11701ea 0xd1a468c3030622)))) (q (q (q (w 0x369a4fdc3431b56 0x75e44589fb03ae 0x408e806d0d6a 0x1f9407e80f90fb6) (w 0x3882445c7df022e 0x1f4c27c888b0d3a 0x2422445c7b509b6 0x4286853319ae)) (q (w 0x1f5c3f2811d0fb6 0x27604e81411116 0x352a0a0c26d0519 0x3fc66685d91a66) (w 0x272445c0ff130a 0x34bc36d409d90fa 0x64466e86d10882 0x9417981fd05c2))) (q (q (w 0xae465789e70446 0x4135822918da 0x1e3a0c8c0ff055e 0x1afe4cf86bf1cc2) (w 0xc2c14881f7068d 0x143407f86be8f1f 0x261600b89888d7f 0x30cc6fa805b113d)) (q (w 0x1664301489f8aba 0x16142018984933f 0x11d401683670b0e 0x157431a865f0cba) (w 0xdc42ec88a0930b 0x30b2450cc3319ca 0x6c1a94aef8296 0xdb41b383c3002e)))))) (q (q (q (q (q (w 0x120e0ce848296bb 0x1e7a5f9c0db0139 0xe841ad837119aa 0xd6c66a4c2d8746) (w 0x1041bc8df5073e 0x30b420a83af0d6e 0x45409a4c2d88f2 0x23041978ce098db)) (q (w 0x10343f4843f1996 0x52c44f4caf8a1a 0x144461680710ea2 0x1f0c06684790a0a) (w 0x1f1c06c80cf0f6e 0x13e42cc83f31142 0x227e3e384db0f76 0xd1424980f51549))) (q (q (w 0x390412880750236 0x1f1c44f82df0f32 0x2fcc3e487b5013a 0x22847488e789143) (w 0x136c5f987bb09f2 0x2a9648687c69143 0x224c59f85cb0d01 0x2bd410580f5099a)) (q (w 0x2a9424182df0f32 0x2fcc45087bf0f6a 0x18e07e80629143 0xd14188809315d6) (w 0x227c3cc8251068e 0x1a9c3e387b70f86 0x2fcc3e487b5013a 0x7d4049489f9142)))) (q (q (q (w 0x3f4096889315d6 0x1e6457a820b01ea 0x1f0c04e848305be 0x17ec6bd87b50f6e) (w 0x2765f988a1113e 0x274096c32d1115 0xa2614481bc813b 0x2c9469e8caf0a65)) (q (w 0x24343df44838a1a 0x227e26d87bb1376 0xd0c450c3291699 0x32240a84aa5868e) (w 0x1f1c34c84790f6a 0x1afc5f9809d113e 0x136c3dd89bb0f7e 0xe7a04ecbf3013a))) (q (q (w 0xbcc66e41519012 0x202608d82b90656 0x1f3244fc4fd1b19 0x227a04ecbf3013a) (w 0x2b5c58f489f89ea 0x1d3a58fccd70a66 0x1eb259fc25104a6 0x26ba616cb3f0ec6)) (q (w 0xb44342868104fa 0x21c05149af931e 0x2d2e3728b4a8147 0x5925d0c5c31741) (w 0x109c30f416581b6 0x59408b4caf8ed2 0x2e2c2b5416581b6 0x338603887649717))))) (q (q (q (q (w 0xd5c680c0ef08e9 0xf0c00d8011002e 0x2a32699c5cf16ba 0x119c2b24d7b8c66) (w 0x328c32e8b5c9b57 0x220c5ae4ca39102 0x2f845e885ef08ce 0x15b2441ccd90b86)) (q (w 0x33451b4ddd88ce 0x101c30f4a3788ea 0x15ac6af84749c43 0x28dc1ad89ee9abf) (w 0x1ecc4248e4186ee 0x18d473c8bc10f9a 0x1d72724c4f91102 0x8fc127861f084e))) (q (q (w 0x2d742118e589ca7 0x1d4580863508ea 0x32c43d9879715ba 0x13e4440865d0b86) (w 0x13d427e8cec9cc3 0x36fc1d681f29cf3 0x170c319865f1a36 0x38f44408ca3075b)) (q (w 0x61c46c4e8789f2 0x61c1bb88d89d13 0x6941c2858a9d17 0x2e40774e8f8bea) (w 0x30243198c649d23 0x170c4408bdd1152 0x3a4e052874e98cb 0x1e9a1e1c3c306ad)))) (q (q (q (w 0x399e73387ad0b1e 0x22aa74accb115b9 0x96c0174e97844e 0x23446784e9983c2) (w 0x3a76209833a9d37 0x3a6c19582410689 0x2b5c38687dc9d37 0x195443389c28fbb)) (q (w 0x249c4264e9f887e 0x84c017484d95d6 0x5fc4c7402f814e 0x22d4192879b01ea) (w 0x1e9c34a88a310f2 0x193423c87b31442 0xddc4f748b59782 0x187a750c84913df))) (q (q (w 0x14cc1a3840b047e 0x3a8e28686910bb2 0xd6c5e088b51d42 0x170c1428ba1146e) (w 0xbfc440864d0c6a 0xa8c23a48b59152 0x93c6574abd957a 0x2d742f98347047e)) (q (w 0x1f343cb8e95157a 0x197431a85c30f66 0x3a8c45482ff1102 0x22a432682ff116a) (w 0x59245ac5c31102 0x202c18683470482 0x133410587b310ae 0x1e5c4974caf916a))))))))) (q (q (q (q (q (q (q (q (w 0x262c30f4ea18be6 0x3a84751c347047e 0x13342e187cd15da 0x32bc17f84fd09ea) (w 0x104c4554ea1916a 0xc0c29885350a0e 0x202c42b8ea30622 0x5dc0f9821b0be6)) (q (w 0x2bb43e68b8b07ce 0x2d7c31986370f2e 0x13342e18ea1151a 0x32bc45a84fd09ea) (w 0x22d645a84cd0416 0x27ba657c25b03e5 0x36047204ea186b6 0x1e941428ba11062))) (q (q (w 0x3a8e4408635116a 0x3a962f98e53068d 0x1efc4978abd16ba 0x220431a865d1d46) (w 0x22d43d287810b86 0x24d40b24ea385fe 0x1efc17f88330fde 0x3a9449741658f4a)) (q (w 0xbfc7518e7902ca 0x20f43d287810b86 0x18b40d84165916a 0x20c41bb8cad0af6) (w 0xd1c72985d90bde 0xb420d8c5c3061a 0xc9419687d706c6 0x394c0db817f068a)))) (q (q (q (w 0x5ec0bb81f30be6 0x6c43df8b8b02c2 0x18cc31b8e791c52 0x5945468b5f1152) (w 0x22d43c087a5107a 0x8ac30241658b86 0x1f7a0d8c9cd1156 0x193459548b58b5a)) (q (w 0x296431388669657 0x2dc65b887709717 0x1c32714c16510bd 0x335c0498c8b1d3e) (w 0xd1c12383430a66 0x212c3ff82ff0a1a 0x38a60b28e290f5a 0x38a417f89771cfd))) (q (q (w 0x212c3ff87dc9c53 0x14cc6458cd7164e 0x59442f87ad0a1a 0x141c20b81b08fbb) (w 0x133429885350a16 0x21f411581de8363 0x2f242d980cd0c0a 0xc443e681b10d12)) (q (w 0xb84679866512ae 0x9441a289771016 0x2f1c3ee8e290f66 0x6c63ee890d02ca) (w 0x105e52c8b2b154d 0x21323eec1b11079 0x24d41a388d100c6 0x1f7412888330fde))))) (q (q (q (q (w 0x6c43d28165106e 0xd0c1268d9082cb 0x2b343f441b1868e 0x2bfc1a247dd9212) (w 0x14cc64587dc909b 0x28843eecad719ae 0x1ea43ce84790f66 0x474010812e9657)) (q (w 0x1ac5664bc981b2 0x322e592885680d7 0x3a62679ccf31095 0x14343b94e298116) (w 0xc4412383468ee7 0x1a4411585e89ca7 0x39e635486fe8bd3 0xddc3158da1090d))) (q (q (w 0x134c2984e7f90ce 0x1ac3f44e998a0e 0x3a646458b2b081a 0x1fa66318cd70a66) (w 0x1ac1d78a7d0235 0x215c74e8e9f80ea 0x143474c8b2b1016 0x10423f4c7e90a16)) (q (w 0x1046299853109a6 0x1c42595c413075d 0x189c21f86d31ade 0x39fe59288671cfe) (w 0x2342751caff11a1 0x3a9638681b11612 0x7726e1cdc30fc9 0x6c20eec5a30b4a)))) (q (q (q (w 0x9c1b24ea791a2 0x3a92754c3a10736 0x34435b4eab876e 0xe4c2434ead81be) (w 0x3abe74e8d070a66 0x121c1f484d31641 0x3ac6299853119ae 0x8c06786af1d5d)) (q (w 0x3ac66458eb09d5f 0x3ac428688571d5d 0x45c08d82f30046 0xbce157800101fe) (w 0x3ac6315847b0ae9 0x3aba759c89110cd 0x46c08b8487008e 0x335c73f404798c6))) (q (q (w 0x3acc3e681af18c6 0x120a757c2f30fd2 0x242408e8a1b01a2 0x243466b853318c6) (w 0x3abc41f87c11092 0x1d346d04483813a 0x47423f8a7d004a 0x1b4c06d847f822e)) (q (w 0x141c2858d07075e 0x1b6423f474d876e 0x37c068837c88ff 0x94375437d88fe) (w 0xb9c13780fd0132 0x45c08e878f043e 0x36c1a18291051a 0x15e204cc91f061a)))))) (q (q (q (q (q (w 0x18ac23d8eb1181e 0x1bcc1d7873b06fa 0xdf404c833a86fb 0x1fa40d788571016) (w 0x141c285850d05e6 0xbcc241874d0906 0x32b204cc7e9035e 0x1f3404c85a50b4e)) (q (w 0x2124241850d1016 0x26604e84830a1a 0x335c1798e7f0fc9 0xb3a19dc7e9035e) (w 0xd0c19288b71c66 0xdf66d882d305fe 0x322c02380f50676 0x386a19dc0990fd2))) (q (q (w 0x37046c7447b820e 0x1fd423d837c88ff 0x1fa419d850d0fca 0x202a19dc09905e6) (w 0x1f7219dc33b012e 0xdf617987e50fb6 0xbcc1be850d0fc9 0x20d43ee884885e7)) (q (w 0xcec645804701ea 0x11e3f4809905e6 0x1434424847b1069 0x1fa417987f5008e) (w 0x20d2023c33b0132 0x41a787f3143e 0x26419d8047069a 0x2662c980478fd2)))) (q (q (q (w 0x222406f80d11011 0x1f0407f826b0322 0x27404c80010fb2 0x2122179c7e9035e) (w 0x1fa472180ff11a6 0xcec72187d88677 0x26617987e90132 0x217a179cc39008d)) (q (w 0xbcc35f833b8b32 0x11c04c8e5d008e 0xdf6721809c8133 0x2122241c0db1829) (w 0x176445346eb8b26 0x24c37d861d03ee 0x1c34205823f15fe 0x335c1a38343075e))) (q (q (w 0xc3474c87730a66 0x1bac2868b25012e 0x11e2e180471c7e 0x18ec71c81c105a1) (w 0x36fc0ca81cc812f 0x5cc6d8831d125e 0x1fa471e804705a6 0x1fa41be85fb0132)) (q (w 0x1aa43fb86b2808f 0x9bc07e81670d92 0x1e3c148821f04da 0xd1c1a1828d022e) (w 0x4721bec30d01b6 0x36c1be86fb9c4a 0x11c179437d861a 0x16c41a809c808f))))) (q (q (q (q (w 0x339461984031312 0x11e43f48099008e 0xddc1968d4a808f 0x1f5c6a389a28133) (w 0x20c40b287a51b02 0x37345ae42f3808e 0x1d3617f80c08e77 0x1dce2e1869d17ce)) (q (w 0x1e6c3ec8e410f69 0x2f0434e8e490ee6 0x13e42e18bad0c6a 0x27bc3ec477385e6) (w 0x2af41ad80c10f36 0x18d45e087731cc2 0x1a745f38bad05fe 0xbce2e182f309f2))) (q (q (w 0x33ba3b9c0cd1665 0x2a7428880fd00d6 0x11cc21b8cfd10ce 0xe7c1e3835b0ee6) (w 0x12b403a8cab13b2 0x1fbc320847906ee 0x5944d187a51066 0x2bac4504165808e)) (q (w 0x12b608e8343068e 0x2d3457589270d69 0x1f761a183470652 0x11c4188d8102c9) (w 0x1c40a5874e82cb 0xd6c5ae839f1b9a 0x1e9c3cc8377146e 0x2ebc32e86350d3a)))) (q (q (q (w 0x39ec6af47e989f2 0x1d410784ac9013 0x222675087f3107e 0x18d43f4880906b6) (w 0x2ebc72482ff0c66 0x1a7427c85c315ca 0x187a3f4cbc102ca 0x37044c785f3045e)) (q (w 0x32c43b68bd31d2a 0xdb45ae84231112 0x18d432e8abd06b6 0x2b945d78e6105fe) (w 0xbcc5e087e90b86 0x5960b2869d09f2 0x46c1b28a7d0e09 0x27641e382f380d6))) (q (q (w 0x1bca3f4c07513de 0x1b4455386090796 0xcb4674818f049a 0x12443f8329065e) (w 0x29442bd8ccb0c4a 0x1ecc1f985db195a 0xddc3ce87a90f5a 0xddc26d87e89013)) (q (w 0x5945e38809185e 0x36246f989528fd3 0x222657588d09013 0x2ccc1a38935041e) (w 0x584404841505e6 0x9444248075037a 0x1e9c3f9883f1086 0x59426d8bc70fd2))))))) (q (q (q (q (q (q (w 0x105c633860882cb 0x434168420f8bb6 0x22dc0758b10882f 0x1fd46c783630e8e) (w 0x35c23f4c78105a6 0x1fa63c087e90672 0x3a9a404c4411969 0x1cb2450c11715d6)) (q (w 0x2b8c3ff48a788fe 0x5ac23f872e916f 0xbfc19a86f901d6 0x1f1c16987f50686) (w 0x3a1a469c78d0fbe 0x2a9a484c69d0bf6 0x1b4412686f30b72 0x15ec024818f19d2))) (q (q (w 0x332c1bb83f314a2 0x169c19783290bb6 0x16e66ab85db195a 0x1f5a48fc1af06f9) (w 0x20f404c87e98fd2 0x263e023891f0f7e 0x352c528868f090d 0x1b5465949a381fe)) (q (w 0x146420a87230742 0x18ac21f8579196e 0x1b561bb8879153a 0x1c8e1af806d073d) (w 0x93418581ff154d 0xc2e48f816483ff 0x32dc39087230d59 0x10fc2d283f50a32)))) (q (q (q (w 0x26dc0008a51090e 0xddc15780ff0dfa 0x177436a45199956 0x29441a785a50bbe) (w 0x28721a7c377153a 0x1b4436b86ad15d6 0xc943cb8cd08bbb 0x36c416982ff0686)) (q (w 0x1f341a780f50fca 0x6bc023851910be 0x1cba1a7c98f1212 0xb4c1d380eb1b1e) (w 0x1f7c3e383250fea 0x26445b85b911a6 0x24240d7830b069e 0x242461c8165131e))) (q (q (w 0x1d1204cc165131e 0x1be4075816b08fe 0xb4c686892f1622 0x3d407f87d90fea) (w 0x375c450434f8f06 0x16e604c884888ff 0xcb4450888515a5 0x33403283a70fb2)) (q (w 0x20fc3f981170236 0x16e418587c1069e 0x20c40b289091086 0x161204cc0470132) (w 0x46a0b2c5831446 0x3822185c4ad01fa 0x1ad4678434f97a6 0x45c06780d9166e))))) (q (q (q (q (w 0x34a2256c7b319e6 0x1ecc0b085b984a2 0x12b417f82ad10be 0x3d47048c3a895b) (w 0xd1c599811b04a2 0x1ad22efc2ff00ea 0x221a356caeb143a 0x1e6c3568277034e)) (q (w 0x10408b887d01f2 0x3343d48bd90f5a 0x1b561ed86868da3 0x1dd220bc1a7082d) (w 0x1bf600a815f1bea 0x407f885708fd 0x3e4356447f855e 0x1b8a391c11711a2))) (q (q (w 0x20d400087db0d5a 0x3f407c8311048a 0x1c641a1834501ea 0x27404c47f5822e) (w 0x221e2b182aa910b 0x24bc58a48d38d0e 0x3f42ee8e09104e 0x2ccc08d80cf01ea)) (q (w 0x1d42cf856f0c82 0x31c43eb891f84ee 0x1e043f7809900ea 0x1dcc02387a5110a) (w 0x1fa24c7c0470f4a 0x263c442883d025a 0x2c0a023c099008e 0xdb42b547e99796)))) (q (q (q (w 0x2f1c06084ac931f 0x377a256c2af0002 0x12b24dbc55d0b86 0x190415782dd01fe) (w 0x1a744db44ad910a 0x26417f892f095a 0xb743f48047110a 0x221427c8641055e)) (q (w 0x2e4457544ad808e 0x68c4fd8e850fd3 0x1ecc3cd87ad04ee 0x1f9250fc7a90f3a) (w 0x177a185c2ff0616 0x33cc03a830b04ee 0x26dc50f830b985e 0x24bc17f84ad0132))) (q (q (w 0x5ec4c745df910a 0x1e6c13b834e931f 0x19ec4c7830b069f 0x157449785df0d3a) (w 0x12b404c8047110a 0x289c59e83568617 0x197c19b895b17a6 0x1e6c1a7827703e6)) (q (w 0x1f7a1a7c0990aba 0x1d40de8251123e 0x5dc0bd834f185e 0x2b945818bc702c2) (w 0x13e432084ad0616 0xc2e04c8047110a 0xc2c256c0cd10f9 0xc7c599834e8bbf)))))) (q (q (q (q (q (w 0xd3e44280ed019a 0x2b94599879d0da1 0xc2c06685df069e 0x264023888509f2) (w 0x1b3465d83468617 0x177435682ff104e 0x33c07e80ff0556 0x2ccc035811b019a)) (q (w 0x1de46d9876d00ea 0x15bc185815d02b2 0xc2e04c8885050a 0x2a3c43d8233039d) (w 0x217a1a7c02d03e6 0x11fe10d812d08fe 0x1f945cb87e913f5 0xb423f87db0fbe))) (q (q (w 0x346c17f831d125e 0x11fe00081730aba 0x9ec13c834f06a5 0x261423f88d2869f) (w 0x242427c8479074e 0x5cc6dc834f008e 0xc2c6e88d1b110a 0x18fa23fc0990aba)) (q (w 0x36e41a785670cee 0xd3e2ae8d1b02e6 0x1fd41978723172d 0x12b43ed87df0fca) (w 0x67c1a78db10002 0x3ac23283530082 0x3744484847f019a 0xc2c44281731b72)))) (q (q (q (w 0x1e5a023c099008e 0x11e402386fd025a 0x1b9a023c0990616 0x1e6a04cc2550d66) (w 0x212a185c7b3065a 0x106c0ee434f8b32 0xb4c0e641dd9096 0x4400d872488ff)) (q (w 0x16542ba45df802e 0x1bf65d187c28da3 0x1c8e22184a1092d 0x1fa62d385a518c1) (w 0x1fdc08e80b5022d 0x13e440a80dd099a 0x2d640a80dd143a 0x2fec3af47f589f2))) (q (q (w 0x153425088150296 0x108c34e88250fea 0x271c25080b48feb 0x209434e87f514f6) (w 0x127c07a8118816b 0xe5c2ba883f0702 0x115c4cf8437071a 0x16942d1859908ba)) (q (w 0x1f0a3fac0dd0b4e 0x192465087a912ae 0x20543fa884f094a 0x213a324c4cd09f2) (w 0x154c252840b133e 0x16942d186490aa2 0x1d7c0888cd28aa7 0x16643498c49064a))))) (q (q (q (q (w 0x16a42a9869b109e 0x94430245538b4a 0x1a6c32246498f52 0x1d7a3fbc4a50feb) (w 0x16642d28c490296 0x212c2a987f7109e 0x1f6c4128857016a 0x1a4c19e8ace816b)) (q (w 0x16942d485a30cd2 0xd3e2fd834f10a6 0x15741c085ef0b15 0x164c3d4883f033a) (w 0x17bc55a45538b3e 0xe042ba883e8ebf 0x13ac40a872306e2 0x214c2d385a51a7e))) (q (q (w 0xd3e1a7884b0aa6 0x32142d285a30c91 0x29fa2a9c58f094a 0x12942a9883f0702) (w 0x140a2a9c34f109e 0x1a7c2a68111150e 0xec42a9884b0846 0xd3c42784a50776)) (q (w 0x1f6c4128857016a 0xd3e4de82d0816b 0x1bf2281c4a50c95 0x16a42d1850305aa) (w 0x167c582455390a6 0x6743d4856900ea 0xb440bf857d107e 0x127424c83710c7a)))) (q (q (q (w 0x6ea2bec5a70b4a 0x5fc03a859f067a 0x9dc68782d10f52 0x1f0c088833d864a) (w 0x168c55b866918de 0x1f6c41285a50b52 0x154c427885310ae 0x127a2a9c7db104a)) (q (w 0x112c41a86498716 0xb4c13b88ad0216 0x65414f82c88dfb 0x2b043fd892f0062) (w 0xb4c45686fd0e4a 0x177a14fc2770f0e 0x3a522efc4f309f6 0xb440d18cf30d3a))) (q (q (w 0x16a43c38693064a 0xd3a37ec2770b4a 0x1bf441f87e902fe 0x44413b85a50b52) (w 0xa7e2ef829f0f52 0x1a742e18cf70595 0x19040d78cf305be 0x20541348c04869f)) (q (w 0xa7c3e18111150e 0x209442b80b50aa6 0x164c41f46fd8fb6 0xb44391c19d13a6) (w 0xc941a787a90dfa 0x16a414f81110d26 0x1f6c41288570b4a 0x2d605a85530bbe)))))))) (q (q (q (q (q (q (q (w 0x154c05a87f7109d 0x2d7423740b5904a 0x209429180b4853f 0xc9408882ca816b) (w 0x16942d48693069f 0x20fc721884a8aa7 0x167c2c985990f52 0x1dac731863e8bbf)) (q (w 0x15d40ee883f0aba 0x169c2d287870bbe 0xb5452646fd84ee 0x127c2828c8a8fd3) (w 0x1fa442786fd06e2 0x2d842be46fd8886 0x1ea431c837100ea 0xc941698499093a))) (q (q (w 0x322c34985530a0a 0x16a442784af0bbe 0x20cc37e82770b4a 0x209408887871426) (w 0x9dc16a85528afb 0x2adc19e8af68aa7 0x214c0888553109e 0xcf641285a50afa)) (q (w 0x154e2d385a51881 0xb4413488910c61 0x1a4c19285a70e46 0x15f608885a50b52) (w 0x1f0c2be8a010f51 0x215c41280b5067a 0x44424d457d8fb6 0x1ea22efc4430946)))) (q (q (q (w 0x177c40a87c31cde 0x26f416545df909e 0x1bf616b85a50b52 0x212c52c879f107d) (w 0x20544f5885319b6 0x127c24d85050946 0x16a437e863b0c7a 0x213c3e185df0222)) (q (w 0x1bf648384568bbf 0x1ea2391c4cd05fe 0x20540718cdb1666 0x25fc425479f8f86) (w 0x27ac429879f09be 0x1414088845b102a 0x2634425479f8f86 0x1fa63d48c0900ea))) (q (q (w 0x6744b28491059d 0x212c6428a59107e 0x1fee2d482d717ba 0x1fa2413c6991105) (w 0x1fa61b887fb133a 0x1e7c3f48b6510a5 0x29fa2efc84f0bbe 0x15f42ef479f8a0a)) (q (w 0x215c05a8833067a 0x1aba05ac7db104a 0x34b4334433d81be 0x20ec34f885c8afb) (w 0x124453589888bbf 0x16142c382cd0bde 0x160c02e81a88fd3 0x2ebc21947fb8b0a))))) (q (q (q (q (w 0x153432e83b50776 0x10ce27985510296 0x20d608d8b750741 0x10c036826b16ad) (w 0x220e08b811d051a 0x47418681b306f9 0xdf606d88828367 0x22160ae815f0c7d)) (q (w 0x1ef2448c05d05a1 0x1ca2456c7bb09b6 0x1a4a469c04709b6 0x100c30f49078b56) (w 0x25964a7811c923f 0x1b765a984db0db9 0x1a5a219c51d0865 0xd4a4c2c50f0bc2))) (q (q (w 0x12024c6c1130216 0x45a4c7ca791bde 0x2de24dbc11b0046 0xd40e749bd848e) (w 0x11ba4e3c1750ad2 0x284e5ae89d389ee 0x18d43268ae10931 0x5ec54c8488943b)) (q (w 0x30d40918322943f 0x10c01389228247 0x45c08e845d08ae 0x28de58783449447) (w 0x46c138804519bd 0x28dc15b82bb136e 0xd5c24b404595aa 0xcb43964a7b86aa)))) (q (q (q (w 0x1f5426d87d294ff 0x1b9439b85c09583 0x2b862868b8a959f 0x68c3a5823b19c5) (w 0x193c5b3474b83c2 0x3d40668d8a95c7 0x2b4257fc11b023a 0xd44954ad185ae)) (q (w 0x18a4452856c9257 0xc3c148828d02c2 0xec41e98ce6960b 0x56c0af8586961f) (w 0x1ef402388ac9623 0x2cf6128870e962b 0x31fa442c4431109 0x2d5e0af815b002a))) (q (q (w 0x2d5203fc3cd00fd 0x226428b4b6783f2 0x2dd61968ccc9133 0x2de60af81590acd) (w 0x2e5e5ce83750735 0x15aa5cec5cf0ad5 0x2f2e0af81590b86 0xe2a5e9c43d08ad)) (q (w 0x2eac5284c0987f6 0x115a607c5db011e 0x56451d49f393e6 0x1d5429a4a3b82be) (w 0x1de45df8b450dca 0x180c12685db0f0e 0x106c2ed832d19d6 0x391c5de4c158b1e)))))) (q (q (q (q (q (w 0x33ac1228c150a1e 0x175a5dec58f0bb6 0x2a2a60ac5671476 0x234261ac15f02b2) (w 0x1e1c3bc8c3b8e1a 0x180c1ad8c349883 0x30d620d83f50b5e 0x91461a84e31881)) (q (w 0x242c4bf84b3068a 0x33aa61ac5990686 0x44410c82d7167a 0x642c78bbd0e7e) (w 0x1e5a59ec015001e 0x5642b44bbd8a1a 0x1e5c2ed8b3c9883 0x1e445de87390e8a))) (q (q (w 0x5400c800f186a 0x57c0ad8584967b 0x2ef45368b10977b 0x14cc0f485fb167a) (w 0x2d0439f41e98836 0x3c0ae8019065a 0x2cf6192815b002a 0x2d5c0f48bbd8f2e)) (q (w 0xc8c5b84c358f06 0x30d4570879698c3 0x30d45de8738986b 0x7a400a8019001e) (w 0x5640f18c1483d3 0xcc45a24bbd82be 0xd742da88708663 0x2d16192898290e3)))) (q (q (q (w 0x30560f781e318c1 0x26ec5dec5fb1779 0x191261ac1e90f02 0x136c39c8c61894a) (w 0x1e0434d8c350efa 0x540078bbd03d2 0x83c3cb4bbd8032 0xaac07884a109f2)) (q (w 0x5640ae834705fe 0x234c39c81e90f02 0x3c5de88050b1a 0x1532107c0150032) (w 0x10cc5ae8523084a 0x3c425084f9197e 0x3c0ae80190556 0x2cf41a14c3582b2))) (q (q (w 0x201446987390f2e 0x5400c800f18c7 0x29fc39f4c6785fe 0x3c4154834305a6) (w 0x746338c3498ff 0x7a43c0820f04a6 0x2ef440288d30e72 0x760078019002a)) (q (w 0x640078bbd18c5 0xe042c3420f802a 0x128465f843316ba 0x83c17f82ab01e2) (w 0x5640ae801d0f06 0x7a43c0815f02b6 0x2ef440288d30e72 0x7600a8019001e))))) (q (q (q (q (w 0x3dc35a853b0685 0x1cfc021806d14fe 0x45c3b682d3023a 0x3c3c387791666) (w 0xaac06680150032 0xa140ac815d16e2 0x234c442873881e3 0x31fc00a8019001e)) (q (w 0x19cc1a382510eda 0x57400e80f105fe 0x545de880502b2 0xc8c00ec00f0032) (w 0xaaa078c1e303de 0x78e0ac815d019a 0x1be439f832d0f2d 0x56459982f50eda))) (q (q (w 0x3c40f1801d0f26 0x760078019002a 0x3032078c4eb13e5 0x78e327832d0bfe) (w 0x234c3c989990e7d 0x7a60078019002a 0x1d240f4815b0905 0x3c5de8805003a)) (q (w 0x26220f4c0150032 0x1f3c3a441ef9c5e 0x5400c800f003a 0x7a439c8797167a) (w 0x7600c800f002a 0xd5c1aa8c97093d 0x33b20f4cced003a 0x141429186970f16)))) (q (q (q (w 0x93402280f5093e 0xd24392832d068a 0xecc1dc8355077e 0x83e396801d06ae) (w 0x7a2191c4e710e1 0xefc088849f0a46 0xd5c1d983b906aa 0x7a6107873f003a)) (q (w 0x83e20a840f1131 0x14ee06980e10d69 0x17da2ffc4a108e5 0x1be62c385830472) (w 0x24a23bcc4a308e5 0x1e0e1a983590bf6 0x22623c3c4a108dd 0x1c3a3c5c4b309ce))) (q (q (w 0x163c2ce87451b72 0x1be2438c01d06a6 0xee41aa83590bf6 0xecc3c14885803a) (w 0x2b843964783803a 0x1e0c52d8ced13e7 0x1ca4442874505b2 0x7a45a988710012)) (q (w 0x741df83b30772 0x27ce4f9874494b7 0x2e9433181eb17bd 0xb5413b863f167b) (w 0xd642b78e8b0e7e 0xb543254b718e1e 0x2dc43a28b7d177b 0xd541ac84a71826))))))) (q (q (q (q (w 0x2d4c1a9835714b6 0xefc1d983b903d2 0xd645be4b71803a 0x7452d835517bf) (w 0x22141fc8744986b 0x1d45b88ced0836 0xecc1dc81e916a6 0x1c3c438801d077e)) (q (w 0x296c59e43f994b6 0xefc0f483f90dba 0x18fc16a83b90766 0xd6400e835704ee) (w 0xd541ac85fb0df2 0x30d41fcc01d0772 0x21c4745874490e3 0x296c38783f90e7e))) (q (q (w 0xecc1dc81e916a6 0x1d221fcc01d077e 0x136c39583f91496 0xecc1dc81e916a6) (w 0x304a438c01d077e 0x27ca442cced094e 0x2d4c1fc8783013a 0xefc1d983b903d2)) (q (w 0xefc3c18885003a 0xd5c1d983b906a6 0xfe64388729003a 0x340426683191209) (w 0x1ca41ab8353050a 0x234c39585990012 0xecc1dc81e916a6 0xfe4402801d077e)))) (q (w 0x1cfc16982ce8f07 0x268c07a817f064a 0x3ac454e857b011e 0x16641bb85db14b2) (w 0x2014469872b0c9e 0xee40f48b5307f2 0x21c600e83bf0766 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,10847144930335655264275),(3,14563614787),(4,6980034645),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,1335409),(22,1040433780048076967),(23,62871669742819887916654734),(27,98967322140813),(34,3911007015290383204374),(35,139102516093015),(47,7305658333200229924999),(49,5838807047),(51,468400752277372935),(53,335877),(55,2751627281),(57,62126970707985),(63,57180846399558),(68,539804728798110070748749037703),(71,572025879736934462),(72,4685981958661636407358),(73,1819524075560099884),(74,1153060607996166317),(75,8375677594009993519254),(76,277330607474187983474303238160),(77,8523726907),(78,139103724535895),(79,6789226060324322844692),(81,7674566190327542120583),(90,7181353014),(93,572025879736934455),(96,8523317303),(99,972894631594926228),(100,117661972979867),(107,15089819494550180372486),(116,563003285440069685),(120,68725181480980),(121,1121523314164293729),(128,2576121063724932449364843182899244),(129,47834259185671),(130,25994340335139282386731012),(145,76170185799976885194768531),(149,563017029469773901),(150,127002116546615),(154,5839020054),(156,68725181423666),(157,7674638251220450508936),(159,124258908332187),(160,32989308690452),(161,8191174119527472611470),(167,9482747966750479745108),(168,66498779337617297465982984),(169,572025879535558743),(170,1130524467044843668),(171,32040297801484556246286402),(178,1071983720075542734),(179,1315075283132653572),(180,1315079681447600132),(190,810742502202318980),(199,10846928735012546469894),(200,3763527634444456624148),(201,10847144912193109417990),(212,819750800968704134),(213,1035923583082487942),(214,1035927981531652230),(216,1819516378978680887),(217,5838905364),(218,696328),(223,752161617890566214),(233,9187518997881305768086),(235,1819524076030214197),(238,131948576833633),(239,38085074311363111413989420),(241,572025879736582199),(243,4685941425713019543593),(244,968354193227153521),(246,4612235519711716900941),(247,77379554481079015601078406),(248,53332018856013),(249,102266259734690),(255,38387859393793700307288109),(261,69825498677335),(263,279806488954918483400961171522),(267,138554573168781),(268,101167352012950),(274,30239925592079),(276,30240126828564),(280,860289795288826018),(293,4026900497),(306,1116993323036344440),(314,72542301495949578361233460),(321,837769598330101906),(324,3837161484502868074504),(335,8117549295912521187534),(344,38388006882171852031696951),(377,26297235971934077015367688),(378,1024062),(380,8302007727800557535380),(381,972895731106570390),(382,619038331847659695132846284983),(388,8389361723),(389,100066832932904),(401,68727060734029),(408,69826370822199),(410,846777347407683732),(413,131949852041321),(414,14647012061239258005510),(415,981897982156013608),(420,80273342496835),(423,968375087236792383),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(433,1008906931979452512),(434,1459212463857246212),(439,116561924366468),(446,47283429670965),(447,12027736550504854511622),(452,1121527164602957950),(453,126457663250566),(467,100617462030484),(470,77380587638373575728373922),(471,15053020595190753755202),(473,923326993851793540),(475,7584096333),(476,932334193106534532),(478,68725584339012),(479,986377388634980484),(480,262474118076930293647676858374),(481,65894242622850078675615876),(484,21103644621068987272914609235778748422),(491,563017031214342189),(504,1842018981268070406),(505,69826572378191),(507,69827176570927),(508,1121476580557750385),(520,15053052129185513586754),(523,1040435979809603719),(524,68725986926609),(528,2271892347914856037619194541916176),(537,9445872500154771898583),(538,100067639189659),(551,981902380739747986),(557,1121518367436087446),(559,455617248347785985701014192191),(573,100615448461438),(575,6752323579278615953572),(577,12282282037),(578,32039855016569794759639046),(580,124259109470341),(585,57177826205734),(598,9999933495),(602,53332488593477),(603,52232909922324),(610,9187514498681872752846),(611,13221855373),(612,2271793298505211346592742542278665),(621,16979255381),(640,138553499295951),(641,136904298913976),(652,4649047937567345532983),(653,311992929939422362203222278210),(655,1117016417612955768),(668,906210496653181138926179958844),(669,1824004582758588422),(671,127008022798471),(672,14831984737),(677,33853944816841031409844268),(681,66527634972742),(682,163857),(683,633900261816956550506476077216),(685,26106183779),(687,76170591758970140204089492),(702,2535603291981519605144082547425326),(703,62125628530726),(708,69822218352273219801628804),(720,1564732),(725,554003234286264358),(726,5838921781),(727,57180980633668),(728,108308875436111),(732,62129386627108),(734,1639378441600868428),(735,1639371844329504812),(736,1639378441399271468),(742,69825297104947),(745,8744680027829260558468),(746,53332018872340),(747,1135039063399170220),(750,162182394429446),(751,9482761497890326970464),(756,906210496653181138927253831743),(757,13503584177088541343790),(758,13503584176538181550126),(763,131957436039342),(764,131407076245678),(767,8302003224201265709204),(804,69521425950599287017750662),(809,68726724984891),(813,120411020517526),(817,138555311210682),(837,1017932827092877461),(852,1751936540138848260),(853,5704704053),(854,222655533957126),(855,1787965337157812228),(856,9445854479158320095366),(857,1751958533056086060),(858,1823994134176776196),(859,1842008532686258180),(860,7748447747163028619411),(861,999919528296767638),(863,1040401339421220919),(864,981897982156128310),(866,1013431976379195575),(867,3350811),(869,3252517),(871,3350821),(872,4464607518428148318249),(873,3252519),(874,9335178522163913728188),(876,3350823),(877,1769972931565568044),(878,9335034403677772824780),(879,1783483730447679532),(880,572025878461669447),(881,1819512527466643500),(882,1842030525603495980),(884,4685981958661636603942),(885,126452293902441),(886,3350833),(887,69823657410009289765077124),(888,14352044320389790793794),(889,14499618272979467206722),(890,14794766178158820032578),(891,131957436039345),(892,1080990919330218182),(893,32988905766917),(894,414377898989232148),(896,3252549),(897,3318085),(900,3252551),(902,14942340130748496445506),(903,756685010740740136),(904,14610298737421724516418),(905,27381252195),(906,27112816739),(907,3187055),(908,1040443),(909,824256599484260375),(910,1139511872942579848),(911,12876304794493026664514),(913,995399427202392084),(914,80273342496875),(916,954843394345042004),(917,1134987379439861884),(918,80273342496894),(919,1080944183911415920),(922,1819515829424324652),(924,963850593599782998),(925,626470505961059945455115870368),(927,819735405523927094),(930,1035908187637710950),(931,1008886589873487968),(932,810728206269186100),(933,1040432681274695830),(934,12684615735),(938,15053034108739421585474),(939,8338811130758537650268),(943,132506654990534),(944,116561924366473),(945,131951059410985),(947,1134986279256858705),(949,139103388999853),(951,7674633757517434462344),(953,1220649),(955,2576128490155799620174094440783916),(956,9187446939739324186772),(957,2150098844208105591415719610859524),(961,657599221734449205),(962,130857387352239),(963,8302025743299115630788),(964,1117012568181407864),(965,2535563672762512274618840083185730),(967,3557138452),(970,572010484829167671),(975,972895730301067359),(981,68726725271643),(988,77380587593326034649776297),(994,508963938873499696),(999,507957),(1000,1035926876180766772),(1006,314468809722737116886476046340),(1012,596756922740541740939426021542),(1014,8855473082259450224692),(1016,7583809553),(1018,139104932864216),(1019,139104932864215),(1020,572025877991931983),(1021,8781690634856698331304),(1022,77380144799411771899838671),(1024,508967238012370989),(1026,1116972980930379896),(1028,6308945939),(1030,9187518950048657055799),(1035,2150170654704944627616123445100548),(1043,9335174030110903410785),(1050,8191322758102626467848),(1056,436899747094741069),(1062,69825297104943),(1064,549493036112388155),(1066,69827176546359),(1068,88255421988844984502124548),(1075,56631157776466),(1076,10884056434532395089986),(1077,855785096552554646),(1078,69827377741886),(1079,51682885672982),(1080,448185376724239202045662208103),(1081,69825297276990),(1082,122604070346862),(1083,46733271162933),(1084,56631157776406),(1085,130857387319462),(1086,5838921748),(1087,572024230469492798),(1088,1153060609606951132),(1089,387345855864545300),(1091,8744644003431160627348),(1092,3911007014740023222278),(1093,1040401338749927479),(1094,8389492795),(1095,434226),(1096,7342659925882862485639),(1097,1040432681274671254),(1098,1067452076055724084),(1099,1067469668241768532),(1100,262472306053458114634320543810),(1101,4464621033075656753200),(1102,139104396001476),(1103,9335047913926496256052),(1104,34156065411124715673796614),(1105,69827176415287),(1106,130300517498933),(1107,455617249159708469210972717182),(1108,1153060609002799292),(1109,262470492037476332793191841836),(1110,1139528367697461300),(1111,959370087072440467),(1112,563000534983155732),(1113,9445872508950931939516),(1114,1080963973643952181),(1115,1080933736537448515),(1116,140754199945385),(1117,972895730301034646),(1118,124259042361493),(1119,47834460618772),(1120,69825498669118),(1121,1139543212849635536),(1122,8191322751510926254246),(1123,9335052421375286984858),(1124,77380587521269540660576461),(1125,382843355748802580),(1126,131407076188334),(1127,8389533793),(1128,222108462850094),(1129,9334710100518767632471),(1130,569517405619501529370367164550),(1131,696361),(1132,47833453879334),(1133,68725651447861),(1134,69827377766453),(1135,7583809577),(1136,69826572116009),(1137,3691053063),(1138,8892407117650882560162),(1139,138555311251631),(1140,69827377725500),(1141,15168315597),(1142,1080988170416955598),(1143,8523276336),(1144,990910679573217485),(1145,1080963972637319222),(1146,69822679760934),(1147,69827377725493),(1148,32989040255012),(1149,77682782190773638266167432),(1150,636377653089677302541762052244),(1151,1017933926403367090),(1152,81917643235364),(1153,68723033915428),(1155,4685968447862754230310),(1156,1139543211977121961),(1157,7584096350),(1158,69826572460119),(1159,4026867729),(1160,1121499673590669476),(1161,13540387581146570522690),(1162,2271904730338006202848682145497134),(1163,29139474219027),(1164,69825297047574),(1165,69825297047590),(1166,68723033915412),(1167,77380144848943670346965168),(1168,833265998501306502),(1169,32039670540121858879045636),(1170,2150190453584585897409895756611588),(1171,5838635027),(1172,1135039062660972740),(1173,623994324093684069876196778117),(1174,636377653089681806139644616873),(1175,1139514621721690274),(1176,8389042226),(1177,109408386940996),(1178,8523210793),(1179,98964435861556),(1180,53332153114644),(1181,1237000),(1182,436895898602676292),(1183,8389402704),(1184,9298240001319292731525),(1185,828762948898160788),(1186,15168209005),(1187,572010484829167686),(1188,108308070047826),(1189,68725986787381),(1190,139103389196452),(1191,11275468809),(1192,1121500773102297238),(1193,57179973910569),(1194,81919790981188),(1195,7583735849),(1196,6789226077373598974100),(1197,1126024165750956215),(1198,140754200305877),(1199,1017933926738911415),(1200,9187302802008508219542),(1201,69827377856604),(1202,11275468820),(1203,1139534965237235890),(1204,131406002446487),(1205,508963939007643716),(1206,139103388934308),(1207,563017029335531597),(1208,69822679752751),(1209,108311895253074),(1210,1548350),(1211,7583793193),(1212,1450044),(1213,68725987065941),(1214,4095641094161963606038),(1215,7584096348),(1216,140754200223957),(1217,8389115957),(1218,572019281593229374),(1219,8389042224),(1220,117661570228358),(1221,14026547292),(1222,7932987261437885997188),(1223,69821590973803184872153170),(1224,1080987062314016806),(1225,62128917102633),(1226,109408991060009),(1227,51682885550135),(1228,8389058613),(1229,463901001746030614),(1230,14831853662),(1231,544997684701659216),(1232,72542264363739312596639814),(1233,4685941425714160517175),(1234,999917878962200726),(1235,68727664943149),(1236,434184),(1237,98414813962278),(1238,47834460618805),(1239,633901772789628503022449770646),(1240,2751643665),(1241,75868175800576053846638739),(1242,68725181440053),(1243,180229),(1244,47834460635191),(1245,139104932864213),(1246,8388976681),(1247,1017933926738911410),(1248,6510329941),(1249,38387896282777701094899756),(1250,1237012),(1251,1017910284151734405),(1252,69827176153135),(1253,277331515939624790701357154348),(1254,37480722203628425615786028),(1255,846777897297813668),(1256,1017928977325973682),(1257,8302007727800893153476),(1258,67707520536675951590867080),(1259,1315111018065862660),(1260,57179973926953),(1261,1080990361252012126),(1262,1121496924677243028),(1263,1080956276055965736),(1264,14966071388),(1265,68726724927508),(1266,6641584539998488272936),(1267,32989040254996),(1268,68723168157716),(1269,68725986992181),(1270,468430989786751023),(1271,468430991934390313),(1272,79173293711441),(1274,563000536661000252),(1275,1157562001888608368),(1276,8389492828),(1277,1819524076030214204),(1278,382843355278901268),(1279,1548336),(1280,434217),(1281,1121499673590669445),(1282,46733808017444),(1283,990909030103941253),(1284,1220630),(1285,6510256196),(1286,13221240917),(1287,1139534964297474181),(1288,47834460635158),(1289,68010121106633660036661453),(1290,508966138500743185),(1291,990910679572709509),(1292,67625669918740),(1293,3556835333),(1294,9261238420729274294334),(1295,959367887847587973),(1296,963862685744357416),(1297,3911124121526622322708),(1298,11275321397),(1299,1126024165952250003),(1300,69827377766487),(1301,7583793169),(1302,7047484998006234005652),(1303,828761849185075333),(1304,16912982191),(1305,124258572869796),(1306,140754199961781),(1307,34088551833622),(1308,77379554490089513927573649),(1309,1679523),(1310,1024048),(1311,91816804614185),(1312,450613),(1313,972895731307806868),(1314,91812912341014),(1315,2150158270771006118244577354039340),(1316,8389320789),(1317,68725315903541),(1318,136903627808952),(1319,8523404687681584226503),(1320,4058752127208035762198),(1321,508963937195270152),(1322,68725181661237),(1323,8892267488468502978696),(1324,572024230469492830),(1326,136905372737720),(1327,15503769766),(1328,8302007728900404797638),(1329,1013430327178879174),(1330,972895730301067411),(1331,9150553435095270719608),(1332,8389304402),(1333,896317493198864519),(1334,131957435981998),(1335,314473646016437503046470615084),(1336,1319612968828518444),(1337,490949539357368390),(1338,569516195697485668369336287366),(1339,4686026999605779816518),(1340,69827377872990),(1341,67103352950414751847989380),(1342,1842020080779714564),(1343,657599221734039607),(1344,1040432681274720431),(1345,68726725238869),(1346,69827377668156),(1347,1013431976379195542),(1348,846777897163235461),(1349,124257968619629),(1350,1153060609606951100),(1351,127008760733831),(1352,572025879736934494),(1353,130857387475110),(1354,124255820914821),(1355,1022420481855627428),(1356,1022418282630906004),(1357,8523224525002509566087),(1358,56630687973398),(1359,1076461478293684399),(1360,828762948898250902),(1361,572019281995628561),(1362,1819524075560075305),(1363,4686017992406793510960),(1364,1017928977191755954),(1365,8191183131675536392342),(1366,1080961229026295973),(1367,14228299911),(1368,1121500773102297223),(1369,9335065929974743187604),(1370,15973802182),(1371,69827377872958),(1372,138550679412790),(1373,138553900974141),(1374,5192923327529446914987331302170805),(1375,6493974569610130817105),(1376,1139528367697477686),(1377,508963939007627272),(1378,968378385838825653),(1379,1787965339640979460),(1380,1139540462862303411),(1381,1130522268155822230),(1382,65541),(1383,37480722275684918933962796),(1384,9187518980837935972488),(1385,572024230469156911),(1386,4161200147),(1387,8523620443),(1388,69825498669141),(1389,391851654649405462),(1390,77380587498728999716487330),(1391,1139534415213011077),(1392,572019281996030039),(1393,8523849825),(1394,1139543211977179324),(1395,8117540287063797440645),(1396,1117015317564457080),(1397,222655533981702),(1398,119860593524862),(1399,9335137992517187502225),(1400,62128917225549),(1401,62871706577752443080212613),(1402,335894),(1403,16912310332),(1404,8389484636),(1405,69827176046639),(1406,999917878962176135),(1407,101167352160264),(1408,1220616),(1409,9150431836806961201300),(1410,107760528564244),(1411,33539064520742),(1412,7583752239),(1413,98410317652004),(1414,9298127387684947132540),(1415,72846488530924826143359150),(1416,15503769763),(1417,8389361709),(1418,1139528365549494324),(1419,468430992672219143),(1420,5704589317),(1421,468430992672809039),(1422,57177356419108),(1423,14610393321811267534914),(1424,262470492037476332790708486148),(1425,77380587498732848476881044),(1426,8523702366),(1427,8523595835),(1428,990910129817288852),(1429,123314344747334449559617602),(1430,69827176439887),(1431,8523849787),(1432,108312969494662),(1433,335892),(1434,57181114761233),(1435,3691323399),(1436,468396903785209861),(1437,76170185763930494244798588),(1439,92368641335345),(1440,968378385771675814),(1441,972895727079120967),(1442,12818817077),(1443,131957436178606),(1444,68725181653069),(1445,277332120402588641210264829996),(1446,1819512527466668073),(1447,8523218991),(1448,1085494518957400239),(1449,981902380337037398),(1450,2576128491365168170659189658861612),(1451,15503900835),(1452,121504558719036),(1453,3837386668332527419400),(1454,119861063303365),(1455,1153060609002537147),(1456,108308875231240),(1457,981897982156251301),(1458,8389402718),(1459,21103644601263457654040081686400999470),(1460,122408425186410819356295234),(1461,119688342092277903713206338),(1462,1121517267924459668),(1463,1080987069898653895),(1465,999917328870326343),(1466,69826370789398),(1467,7859209291242790887558),(1468,1933475),(1469,972895731106570438),(1470,8523413684433464918150),(1471,14966071376),(1472,7969961829224420221008),(1473,7969952822025031950483),(1474,138555311235258),(1475,887308094182588581),(1476,6493974569610130817159),(1477,572019281996005463),(1478,131957436063918),(1479,57181114851396),(1480,712711),(1481,436899747228983351),(1482,972895731106242695),(1483,468430992672677956),(1484,56628540227631),(1485,17614360195764928077450771906454241284),(1486,1139534964297597092),(1487,5436383252),(1488,9335137995813507465384),(1489,68727664902197),(1490,138555311210687),(1491,1747458235386396716),(1492,6510329873),(1493,828762947890700311),(1494,9335178533710866424028),(1495,1139548160853287132),(1496,5704589329),(1497,13154680941),(1498,131404995559591),(1499,124255820685381),(1500,69521204589670402033369222),(1501,8486475169637499846790),(1502,136903694672053),(1503,572019281996005438),(1504,126455112474729),(1505,455617246650654000223711969343),(1506,132506319233197),(1507,131952670613609),(1508,4026744837),(1509,139104395755683),(1510,1121527164602957921),(1511,15839584420),(1512,15839584452),(1513,50583239294995),(1514,959367887847833733),(1515,972895731307823254),(1516,7859128219301800099880),(1517,127006882062471),(1518,139104932995256),(1519,69822771813145524778877060),(1520,136905171460193),(1521,3837206520499544596488),(1522,1035925232349929606),(1523,9445872506202488479932),(1524,7969961830873688367239),(1525,68725987041367),(1526,5839020087),(1527,9187519004481194483847),(1528,5704802357),(1529,1139537711398051893),(1530,57430728687705873198104658),(1531,137454457340082),(1532,6979870728),(1533,696337),(1534,990910679573217413),(1535,696342),(1536,8523849813),(1537,1237077),(1538,5704687666),(1539,15503753380),(1540,126457864577158),(1541,434198),(1542,69823015346224),(1543,30575955995045014382189142843037769798),(1544,549493036112338997),(1546,138550814466100),(1547,65592084914379326806704292),(1548,8523849820),(1549,4169459613796068098093),(1550,139105067212996),(1551,1139534415481462938),(1552,69822679760918),(1553,544974042382540808),(1554,69822679785494),(1555,727940178971584252433408524294),(1556,57430765657755210121388052),(1557,1139548160517439581),(1558,131952670801969),(1559,8120721449),(1560,262474118076966323544475885574),(1561,127006882062505),(1563,1040453574143393927),(1564,131956831363177),(1565,32039854985043497655443502),(1566,69824827285557),(1567,508967238012370985),(1568,15168209059),(1569,136905372737752),(1570,779215655408902277),(1571,136905372737751),(1572,62129789796369),(1573,69827377741879),(1574,1135039063399170237),(1575,101717040758837),(1576,999917878962151559),(1577,14832099453),(1578,8523849783),(1579,77682819084261787967070377),(1580,139104396001444),(1581,1121518367436087431),(1582,123615875171906914477318165),(1583,1017930077709828228),(1584,140754200305879),(1586,9445872513350387859624),(1588,12080816263),(1589,180241),(1590,47833252274185),(1591,8389484597),(1592,5838921736),(1593,572025878663061559),(1594,8191322758109539254407),(1595,1237033),(1596,7584096341),(1597,828759099802157076),(1598,131406002446470),(1600,544958097450631176),(1601,1080990919329956006),(1602,136903694672041),(1603,1139512421825306709),(1604,140754199961769),(1606,46733808074805),(1607,9445818463007295275182),(1608,116561924366501),(1609,1139543211977056432),(1610,1139534415213011092),(1612,8389533741),(1613,123314344747336099095494722),(1614,468430988847120391),(1615,1139547611097366716),(1617,9445872508950932005070),(1618,47832447131668),(1619,121510263562405),(1620,109414628261896),(1622,495453140528414807),(1623,8892168410377017901201),(1628,5132046384833039917103665514881186),(1630,508963937866604583),(1631,1139534415213011140),(1632,2515298598550982996049172416266306),(1633,117661570228375),(1634,68727664771117),(1635,999917878961578119),(1636,1040455223477985427),(1637,69826371084375),(1638,572017629976780822),(1639,2576128491667288936085707345477676),(1641,8301967182756507205777),(1642,1022438075987951764),(1643,6510329933),(1644,139104932995288),(1645,1139547611097129129),(1646,252559716987521837668862312452),(1648,136349106503689),(1649,8781690611767021191318),(1650,130857387352233),(1652,262460819745340580137078677510),(1653,508967238012510256),(1654,1008926177124515936),(1655,262470492037476332790507159556),(1658,77380587570810235804811452),(1659,1153060608667254963),(1660,549710667369995814319500083332),(1661,4686022496006420889679),(1662,69824827506767),(1663,12685050031),(1665,1040455773166289031),(1666,1040455773166313607),(1667,119687567288493311217205314),(1668,13503521126143398363185),(1669,8389304373),(1672,1040455772025577607),(1673,20771378196846996932004104412875571244),(1674,1071983720075411495),(1675,130857387704359),(1676,1080990916444274857),(1677,139103388934313),(1678,109414628261968),(1679,130857387704455),(1680,4685981958661636628528),(1681,468400752277233669),(1682,4464575966839121977352),(1683,2576168108166508387948204992708652),(1684,57177826205732),(1685,572025878663045180),(1686,309519165997544756919495245870),(1687,7181320242),(1688,122105344938054601393897476),(1689,76473302838228012712444084),(1690,126457663250575),(1691,68723033800724),(1692,116561924366485),(1693,1062973768954380456),(1694,57181114834952),(1696,1116994424695840936),(1697,69825498636343),(1698,2150170653798360943369593620054020),(1700,572008833883758630),(1701,47833453936695),(1702,98967321214996),(1703,572019281391763503),(1704,9187491977934352736390),(1705,9334935305787561263156),(1706,11879309367),(1707,4685981958661636546622),(1708,1652879341253935148),(1709,126457663250599),(1710,572013783833829438),(1712,69827377856572),(1713,2150158270771006118243477641109550),(1714,3691151379),(1715,4685981958661636546615),(1716,69826371108919),(1717,109408386940936),(1718,34088820334630),(1719,572024229798355023),(1721,1139534963693428900),(1722,4169459613798215843917),(1723,69825297096763),(1724,1842034377115516977),(1725,1153060609002856636),(1726,4021858608821228085256),(1727,663558832861343966823993966596),(1729,10847144917140509089798),(1730,1040432681274720391),(1731,1139534964834541732),(1733,828762948898046100),(1734,981897982156111924),(1735,855785096552456327),(1736,1819512527802261548),(1737,38387305919408949462474773),(1738,1035947774888738918),(1739,8781690634850322235414),(1740,132506319167657),(1741,132504305901737),(1742,6641507992001781465140),(1743,819754093932625941),(1744,727940178971584252433408524311),(1745,77380033916260051200114740),(1746,69827176136751),(1747,1819512527668027438),(1748,1135006070466060309),(1749,1062973771706212565),(1750,139104395755684),(1751,572025878663061589),(1752,103366375415977),(1754,1080962874132307989),(1755,8389115963),(1756,127006747828393),(1757,6494042131851214160008),(1758,6752319071825194180660),(1759,1085469776657326242),(1760,105015642783906),(1761,891805643408457782),(1762,418881500093194260),(1763,1085494518957334694),(1764,9150598490336890331256),(1765,572010484829167636),(1766,9335137992517053178016),(1767,100064014557204),(1768,127007888580741),(1769,1017930077240066180),(1770,121510263562372),(1772,56630687997974),(1773,116562259910788),(1774,1062971022658674852),(1776,9298240001319225622660),(1777,954875284410409125),(1778,139104396042404),(1779,72846304045459243500118178),(1780,76473819441644812828483746),(1781,9335065932723052249140),(1782,1476558855),(1784,75264155630643656852258966),(1786,8523413693229625057414),(1787,1040449173949063319),(1788,860288146289762466),(1789,9297978738109106020405),(1790,60150848751903525773131908),(1791,75566387103578757971460242),(1792,1135007721545826428),(1793,2535563671855448907461402672087084),(1794,9445818464105330507949),(1795,1116971880479072316),(1796,1040432131183337622),(1797,8855477587511768064150),(1798,103909553528885),(1799,8523413693229625057431),(1800,101166882300067),(1801,572019281995980887),(1802,139105066655913),(1803,10773137257317103992836),(1804,837766848812695697),(1806,1139543211977179300),(1807,72846303851796762539081878),(1808,77380144848951916751347888),(1809,9150598458994835988540),(1811,69826572509201),(1812,8892267504412428337297),(1813,9224371956933029675195),(1814,824256599484973116),(1816,8818584112558756855958),(1818,72241841135667322746634374),(1819,20605326119331164377463208779991875628),(1820,1022421581367271574),(1821,1040455772025315463),(1822,16979878000),(1823,1035926878462746676),(1826,127005875380399),(1829,6641377364520427208759),(1830,77380587593312832791683092),(1831,9445872508950126633136),(1832,8892407130847169839230),(1833,368681),(1834,8855473082259047522356),(1835,1153058406019793064),(1836,9445818463005819134127),(1837,4685981960860659482665),(1838,1080963974248079414),(1839,1062973768954421416),(1841,76473819441644813566705826),(1842,67102135271651103980306574),(1843,131956831748201),(1844,4685950429614880497685),(1845,72241841135667322746634373),(1846,1121523308392357929),(1847,5704687657),(1848,1080962874736451636),(1849,76472896973821895287046276),(1850,76472896973821895287046279),(1851,83021651173429),(1852,1463706163987136516),(1854,38387564205351728073662512),(1856,9335047913926496157736),(1857,1017934476562047109),(1860,463918595073040425),(1861,56630687752233),(1862,72544367760985911259971734),(1863,1040455772629491847),(1864,98966181159044),(1865,515036255277526834930159779856),(1866,77380587593326032837787810),(1867,2251609936497372893390938084573223),(1868,6510305367),(1869,222108462800937),(1870,794701),(1871,32039855025576994484535337),(1873,14905541226990418763825),(1874,34156065519223753128034359),(1875,1819516378978639918),(1876,11953958580309893677126),(1877,34156065550755547723612215),(1878,1842008535035191302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610896 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd4c4388db90e89 0x1e0c3a4872d003a 0x1d463847838e1e 0x1dcc629847490e3) (w 0x24394835706a6 0x1cac39687830b32 0x2d4c1fc880511a6 0xefc1d983b903d2)) (q (w 0x148457e43f9803a 0x221628e8afc8f07 0x19a2469c59d10b5 0x24163728d2d0636) (w 0xc6c1248d7d0cd1 0x18cc1ec86d48493 0x27ce74587e48dab 0x1096212842b15d9))) (q (q (w 0x136c21c8a5510c9 0x296e26e886494ab 0x2cf63cb847b12c1 0x20ba5b8c1730f99) (w 0x192c2518c1390e2 0x30d614e87b310c6 0xbc45588a270e59 0x2f8454f81f3145a)) (q (w 0xa5c106817b0aba 0x1f9414e82a30f2e 0x217a516c863186a 0x28b441e8a5d12ee) (w 0x1ecc431829d05fe 0x2a7e14e864a945b 0x1f944ac8a1f08f5 0x128c41783771d12)))) (q (q (q (w 0x21243d98797153e 0x218c14e82a3145a 0x1cb46fc8ab08547 0x1f9416a8a03115e) (w 0x20bc3cb83771d12 0x373a457c7b30946 0x11ec1664959834e 0xa6c39689591b9e)) (q (w 0x33407580ed0542 0x1f9214dc4a3105e 0x1d416a895998e2 0xa9c13b8958945b) (w 0x1d4251882f145a 0x22bc424829b0f66 0x104c27085348537 0x25661c0875e915f))) (q (q (w 0x18fc47e84bd0abd 0x110c23985610c8a 0x23f6295882f16da 0x23f407f8af50f65) (w 0xa4c15082d50fca 0x81c1088c8e91fb 0xa6c47e420783c2 0x218a47ec81f0f9a)) (q (w 0x2ccc3d94a2d8c96 0x23f414d8a2c953f 0x218c3e68b710546 0x16740de429b903e) (w 0x257434f885f04a2 0x1ecc14d883d00ea 0x207c431816116e2 0xa8e06d8d368537))))) (q (q (q (q (w 0x23e247ec5c50ac9 0x58447c4a2d861e 0x30d6285848691f3 0x1cb2631c4430ef1) (w 0x1de2633c109021e 0x1de6221803f0076 0x5bc59e88f90fc9 0x218c14d8a2502ea)) (q (w 0x28962948b5c91f3 0xa6e14d830d11f1 0x1eca47cc1750e59 0x1bac2cf855d1a0a) (w 0x2d744e98aec967b 0x274e22185210a3a 0x167c59e88f90f65 0x7cc17b82d091f3))) (q (q (w 0x2d4413f8a27033a 0x5cc54f4b3d8216 0xc341484a9f819a 0x3340b08a9f0f9a) (w 0x12e42008b5c953f 0x31c622186ef0936 0x18fc25e895916b9 0xcec47c8c710186)) (q (w 0xfc22187970dd6 0x101c24b4c7f8ac2 0x242c42f4c8b8b06 0x11cc01f8c66991f) (w 0x325e40f8a9f0886 0x187403a82630f65 0x12741b88403073e 0x25fc205850510be)))) (q (q (q (w 0x13d45ae85350a62 0xd6c59a8769099a 0x32ae35186189943 0x32c620184070939) (w 0x32ce3b484271955 0x32d61cd8b430a5d 0x33e40428cc70149 0x12e40f0825b047a)) (q (w 0x32ac6588b630bf2 0x32d4205841b10be 0x14ac59a87691942 0x158c1ad80c70c82) (w 0x31c414d8c7f099a 0x11cc238803f192e 0x1e5c40f8a9f0886 0x20f44e98a8698ff))) (q (q (w 0x274e40f8c9718fe 0x1aba5adc07516b5 0x31fe032806d015a 0x104c25880ad19dd) (w 0x1cb4032806d081a 0xe1c1cf839b16c6 0x215c24f83710702 0x325e01f835b1016)) (q (w 0x110c1ad8b73073d 0x36c1144b73903e 0x63c25888689943 0x23342bd8b630436) (w 0x98c30e85d90806 0x103420d841310be 0x127c1b8839b0816 0x21241ad880b10ae)))))) (q (q (q (q (q (w 0x5cc3e68ca10f66 0x2dcc03a80650f66 0x2cd43b4856302c2 0x20f41b38c9706b6) (w 0x207c22189d30942 0xa5c14587cc8963 0x188c339863f04d2 0x323c299823f0816)) (q (w 0xa2e0b082ff068e 0xa2c343865d1449 0x1584250883d0886 0x141440f84670ac6) (w 0x101c659428b93a6 0x19cc2938b628ce7 0x2cd42b18641191e 0xa2c41e850506b6))) (q (q (w 0xd9c250829b0962 0x32a145c9d3103e 0x32843f240cb8c6e 0x5bc258c7cd167a) (w 0x23e42cf87b302e6 0x158414586eb0676 0x207c14d81610f2e 0x8440b984b08517)) (q (w 0x167c2ae8bd10f66 0x1e5c375833b11f2 0x27e4432433b82c2 0x2ca426685b30b86) (w 0x12c640f828b153e 0x158603280490235 0x309c11480d10679 0x1d0c39e86d90ac2)))) (q (q (q (w 0x15e42ba82270bd6 0x141458d849f06e2 0x6bc0b987cd0a62 0x133422181611016) (w 0x5dc16f433d8bf6 0x1f9416882cd1b82 0x1d40dc817f030e 0x1564424833d0f66)) (q (w 0x12c42b28bd10c76 0xcec32081610f2e 0x20f41458a9f1652 0x207c14d89d30942) (w 0xcec4bf885e8677 0x2a7c1458b29099a 0x207c4e984a1107a 0x1f344cd87b28517))) (q (q (w 0x4440bd81750fca 0xcee14580f518ce 0x370c3e68a450b0d 0xa2c24880f502e6) (w 0xcec424855d13a6 0x12c671d8b7c867b 0x212419e81110aba 0x274c14584910676)) (q (w 0xcee1c08a608517 0x4f6052813d0155 0xe441c68b7f1069 0x8140fd8346867b) (w 0x19ce03288e28ac7 0x1eca39ec4471705 0x1b943aa48698b3e 0x238e1458c128eab))))) (q (q (q (q (w 0x238c3d98a2d16e1 0x207c023886502c2 0x238e14d828b105e 0xb4c3cb80eb114d) (w 0xb9c11181de914f 0x58442b81b7068a 0xc141738342836f 0x215c2df87310d66)) (q (w 0x20bc40f804710ca 0x254a173c29b0516 0x90417383cf0796 0x167c47181b704a2) (w 0x91c69441b78536 0xa6c0b0859f036e 0xd0c10f81de836f 0xc3c1368563068e))) (q (q (w 0x6dc3d981730f9a 0x207c023886510ae 0x238c14d828b105e 0x6dc18a8668836f) (w 0x207c02388650c52 0x6de14d828b105e 0x11c173c31510c9 0x207c14d828b105e)) (q (w 0x167c69443cf868e 0x35fc575873491f3 0x2da35ec6af0d7a 0x1af407c8441019e) (w 0x194c17483d100c6 0x91c03581df0612 0x215c3d9824f04a2 0xc541a1821f1016)))) (q (q (q (w 0xcd205bc04710ca 0x229c23d872d0246 0xb4c0b581711b1e 0xc541a18325016e) (w 0x6dc48187cd079e 0x21940b088e30fca 0x207c145882f008e 0x1cdc2df40b78536)) (q (w 0x6de1e383648247 0xa2e6f28de317a1 0x116422b835b1c99 0xcd628e86ba8537) (w 0xf3e211869f0a99 0x194e45f835b1609 0x11c235ec52716b9 0xe2239ac44701d6))) (q (q (w 0xf8c2b643898aba 0x14d2453c085098e 0x116a471c4dd1692 0xcb434b85050212) (w 0x32143a487cd0f6a 0x17643de84a31a0a 0x2f842ae8dd1013a 0x163c3cc87c90f82)) (q (w 0x36324cdc59d0b32 0xf5625c83fd07aa 0x1eea17cc36705f1 0x22ec16849d38012) (w 0x15dc2ba817f06e2 0x27e604e87c09177 0x1f345ee87c715c2 0x26746324a258f96))))))) (q (q (q (q (q (q (w 0x2b843e3899d8d32 0x27e43e587cd0a1a 0x350c3da49f98f96 0x1f3451289f905ae) (w 0xd542a08bfc93f3 0x2bf422d84970212 0x1f343b886970a0a 0x27e43de84430946)) (q (w 0x1f1c2b787cd0fda 0x27e43de84a319b2 0x363c5dd4a258f96 0xcb43da82d70222) (w 0x128c2218a25064a 0x15bc4fc87bd0f9a 0x289463c87ba944b 0x291617f8c9e945b))) (q (q (w 0xec421384ff0f71 0x10b472744ff8a56 0x1ee427f8d8c8f73 0x33fc2fc44ff84c6) (w 0x13fc1dd8cf50c36 0x15bc29582630f72 0x13fc2aa875089ff 0x1f1c34c80dd112a)) (q (w 0x28943dd87cb145a 0x1ee61c08b7a89ff 0x128c3e5846f113e 0x24cc5c04a258886) (w 0x110c4cd8a2506b6 0x1f0463c87bb0946 0x27e43de87cb09fe 0x338a499c7c70836)))) (q (q (q (w 0x1d2e248874b14da 0x1bbc087810914f5 0x282c1ad8d529337 0x17ec34c89810f76) (w 0x1ef43e584ff1266 0x3746a684ff93f2 0x128c6b584969267 0x167420d8b7f0886)) (q (w 0x13fc3cc80750f8e 0x128c66c89f90f7a 0x1ef43e589330f76 0xcb43da44ff93f2) (w 0x108c2148d8c9267 0x1f2c4dd88ac93f3 0x1a6c63084ff0f7e 0x13fe3e584ff0f7e))) (q (q (w 0x13fa456c2511479 0x28963cc8251147a 0x28b62bd817f181d 0x1ef2530c4051a69) (w 0x129425389d393a6 0x15a41ed892a953f 0x1ed2495c1750ace 0x14a435e4b3d8222)) (q (w 0x161402e81ee8d7b 0x24820f7c55d156a 0x24862c1858500ba 0x11c2509ca131b19) (w 0x284c27883350172 0x1e646828dd10e92 0x38fc2cf855d0676 0x18fa5a4c4430942))))) (q (q (q (q (w 0x2e405e84990986 0x31c4061863e96e3 0x2dc42388473097a 0x2f42061c55d0886) (w 0x363425ecb5d0b8a 0x37443a480c312b2 0x15743cc87c71a0a 0x1dc471f859f0b32)) (q (w 0x49406584ca96e3 0x11ac2338b5d0a4e 0x139433340cb8886 0x1f2c265c5b30c9e) (w 0x32c5b9cd530aca 0x1d2408489590b26 0x167c3cc8d051ba2 0x38fc2ae85990f8e))) (q (q (w 0x1efa5b8c7cd16e2 0x36725a4cb711692 0xcd4442847117fa 0x110c19d8a1309e2) (w 0x2dc600680c29427 0x18fc2fb81eb0505 0xe1c261858b17d2 0x162e2218b9515fa)) (q (w 0xdb4239803b180d 0x1dc45b8858b0e92 0x15922c5c55d0886 0x36345ae846f07be) (w 0x1ee42ae84430b16 0xcf4561458b8886 0x110c3cc80751326 0x162c25087bf1692)))) (q (q (q (w 0x6645a3433d8f8e 0x157424685870b06 0xf144df8d8c8f73 0x1bfc0168ea90502) (w 0x1942ec86a90b0a 0x1edc1d0899f00da 0x1f1c20d8b4908a2 0x301c0b78371015a)) (q (w 0xe0406585650b66 0x1ee40848443093e 0x37443a484a10f7e 0xcf42ae858b1a0a) (w 0x32e08480ca8503 0x15bc25087bf16e6 0x1d243e689590bf6 0x15741408d051ba2))) (q (q (w 0x1efc5ae8b72867b 0x15bc19e8a130186 0x1d243e689590bf6 0x15741408d051ba2) (w 0x32c5b8433d8ee2 0x17142b48d8d0197 0x15743b88d3b02fa 0x3419e828112b2)) (q (w 0x15940658b5c8b17 0x15743b8858b0b8e 0x11d2065c28112b2 0x258c0be84cd0076) (w 0x15a43e585b30b8e 0x15742b78d5317a2 0x25c436f403b8bf6 0x1ed4198870903ee)))))) (q (q (q (q (q (w 0x17641bf81bb0372 0x160c1f4817f034e 0x1d41cf895314be 0xdb43a48041070e) (w 0x11e43e1803b06b6 0x32c2ae856f0886 0xa0419e87990f9a 0x1284509403b9692)) (q (w 0xdc449d849c8197 0x1d41ad8b49073e 0xcf6088849e8503 0x193465884670d0d) (w 0xd0c34980f505fe 0xcf43da832d199a 0x109c30e85d90806 0x1f3459a875104c6))) (q (q (w 0xd6c22189090f7e 0x1aba213cb490a52 0x262a2c5c06d00ca 0x300c3dd4709899a) (w 0x1efc29e84f9093a 0x2c541fd83d50e12 0x170c145879887ab 0x1efa384ce3f0b3e)) (q (w 0x102c1ea8deb0a6a 0xd7422e43d5899a 0x1f2c26689368f73 0x314c27f43d587aa) (w 0xf563e683d50f92 0x24de2518443092d 0x288a49dcbb30cd9 0x284e3e1898b81ba)))) (q (q (q (w 0x2bf6343860d0d09 0x2d1e29385291b19 0x127a5b8c0610235 0x27825b9c63d058e) (w 0xa422c49e1899a 0x402014c16906c2 0xd7449e4101964e 0x17a62f48694927b)) (q (w 0x2dee287840d0a5d 0x109a5c0c3870935 0xb32213c7c7112a 0x12625c1c27f0216) (w 0x314c5fe4b9596fe 0x260406586a49767 0x1ed2065c4ff0cca 0x193c5128c8510aa))) (q (q (w 0x32c3f684ff0f8e 0x116c05c83548197 0xd52601c93718b6 0x24dc62d845b0212) (w 0x11cc1b68b470ee2 0x2d9427f4c0f818e 0x32c4c0869f0f7e 0x2ecc60140cb8a0a)) (q (w 0x13fc22187710196 0x3632065c443181e 0x27843df852109ee 0x278622184710972) (w 0x227c29a841b084d 0x188a213c4cd0f96 0x227e33282630d46 0x16d4284821f148d))))) (q (q (q (q (w 0x1fb45488ceb011e 0x16cc102889f0f8e 0x1d4421388e912c6 0xa0459a8b7b0f32) (w 0x1f0c3db803b0f82 0xd6c06587c91692 0x27843df83d5099a 0x3a5a01dc44308e2)) (q (w 0x2adc15b82bb04e2 0x32e62585090eee 0xee221803b08e5 0x110c5598c190f95) (w 0x110c238803b099a 0x3d40658b3c8077 0x141424c87c30f6e 0x23a418d8531165a))) (q (q (w 0x13f43df87cb0c9e 0xf1422184cd09ee 0x35dc18988aa8197 0x193c34a8a790456) (w 0x32c22188f08503 0x109e56387108197 0x33408b80f51349 0xee0658b470076)) (q (w 0x45c74e8b8f084d 0xdc419e87b515ae 0x1edc1d1839b00da 0x1f245a484430f86) (w 0xec25087bf0946 0x1b438083648197 0x3a7408e853316d6 0x1efc22887c30f6e)))) (q (q (q (w 0x32e065803b0942 0xe2c0ce8c451c3d 0x1dc4043808d0e92 0x2344049884c86cb) (w 0x4c4097852d0622 0xcf41b280a500fa 0x2b1c05680b10f6a 0x18403682630d5e)) (q (w 0x1c343cc80f50086 0x2ccc08b811d0e22 0x110c3e187b715ae 0x1f1c20684130816) (w 0x32c20e87510836 0x1f601d84a10f7e 0x11406081f90689 0x2dac58f40cb865a))) (q (q (w 0x33c74e86af025f 0x1edc4db811b00ca 0x12843df807d0f86 0x6dc1cf43658076) (w 0x1abc02581b78742 0x1f0c3db8b6b0e02 0x45469e80af08a2 0x12843df807d06ca)) (q (w 0xec25187c91692 0x12c5b08b28884f 0x14c458f84cd0d5e 0x1efc5a487c30f6e) (w 0xec25187c90942 0x2bc06680d9084e 0x1f603e8365022a 0x230434b822716cd)))))))) (q (q (q (q (q (q (q (w 0xcb4060891b068a 0x14143e187b70f6a 0x1c347514365878a 0x109e46083450686) (w 0x2d742b680970ac9 0x1e646b087cb0b92 0x30ec1a381fb169a 0x14a4293870d16aa)) (q (w 0x2c9c20d83650f8e 0x1034213832f064a 0x14142478b47078a 0xec25087bf00fa) (w 0x1efc56b87b70f86 0x1414299803b0942 0xec25087bf00fa 0x1f61b68b288077))) (q (q (w 0x128c5fe8c0316d9 0x43c63a40978886 0x109e2ed890686cb 0x346a11dc23b0bed) (w 0xf741b7448f8aba 0x824118452d8072 0x72e0e5823185d6 0x286c06f80250451)) (q (w 0x6ec0bf8a92804b 0x254c1cf860106e2 0x3452300c0750b3a 0x94461f81bb0bb2) (w 0xdc40df8b408e03 0x44424c849d0c7a 0x12043158da08eef 0x20c1f2484d890e)))) (q (q (q (w 0x11c3f3408386d2 0x113447f43e5900e 0xa9c16186b8889b 0x31f42c346b984ee) (w 0x227e22580130aba 0x9dc17582c1054d 0xa746e98568854f 0x342ae82fd10d6)) (q (w 0x31422584470c6a 0xa9c44f8584818b 0x2fe2ae80bf018a 0xb44201810b1311) (w 0xbdc00985870b0a 0x157413b80bf0c7e 0x21ac15088bc818b 0x31435c80eb0172))) (q (q (w 0x18fc09f82f105ee 0x2fe13b855d017e 0x85415580eb1179 0x68c0f981770ace) (w 0x2fc00c82770aba 0x159c2e3823a818b 0xb4416681f30542 0x6413b80b91c12)) (q (w 0x16142c38403017e 0xaaa05cc55d018a 0x3160bb8567042a 0x3140f981071c11) (w 0x157400c80bf0172 0x22f451740b984ee 0x69c1dc40bf82f6 0x2fc6fe85870df2))))) (q (q (q (q (w 0x4fe05c82770aba 0x1ce439689470e8d 0x113c55442158e52 0x171c1dd82ab03e6) (w 0x5ec2b38989117a 0x5410a42a78016 0x16454d42eb801e 0x2fc6fe82150b0e)) (q (w 0x2e417582770aba 0x2bf46ea856480b3 0x17dc49785c31cc6 0x161402d83851c12) (w 0x1dac13b81a70b0e 0x321c39c42158aba 0xb4c05c82150e52 0x746f2878c842b))) (q (q (w 0x54c3a342eb82b2 0x161c0d387390e5a 0x9dc2ae80bf1bfa 0x167c00446b98172) (w 0x54c40887a5113f 0x36bc41c48f185a6 0x22aa478c8f11036 0x1424287831311c6)) (q (w 0x25ec194832f0cd6 0x1fac4108ab709ba 0x193c4788825101e 0x207c44f886291e3) (w 0xb4c478882f0f66 0x1ae41b88b1091e3 0x1e4a02cc8f100b2 0x398c17e42eb85d6)))) (q (q (q (w 0x2a0409f892f03e6 0x15743b58dc104ee 0x17d44c48586827f 0xaac49781a30f0a) (w 0x854005817b117a 0x4fe13b855d027e 0x14344298d931b95 0x219440e882d1076)) (q (w 0x16602c82eb027e 0xaac2eb831d03e5 0x159c45e836b018a 0xd540bd82a70ad2) (w 0x160c3c2815b034e 0x2e413b855d0b0a 0x5dc45e80c4842b 0x1532153c2770aba))) (q (q (w 0xdbc2b2860d0c1e 0x113c26084bb076a 0x12ac02c82f70c7e 0x16c53682d505a2) (w 0x15740d3858714d6 0x8542ec80b904ee 0x28d444f880485fb 0xd4c37c85650c1a)) (q (w 0xee439487390e1e 0x157417e858906aa 0xa9c0f982150172 0x130425d854c85fb) (w 0x1834307863f0022 0x12ac2eb82f10bde 0xb541b582ab00b2 0x2fc2b48567117a)))))) (q (q (q (q (q (w 0x15740f982fd02f6 0x4fc10a85d904ee 0x330c2c34059854e 0x1640d185f51c12) (w 0x16610a82770aba 0xdc455b871b1421 0x1dfc3be8b1105d6 0x176402c815b0f2e)) (q (w 0x5a02cc277042a 0x18fc2228b5d11fa 0x262402d82d105ee 0x2f140f982770b02) (w 0x1645ab855d16a2 0x167c58e40bf8bde 0x5ec09fc70f100a 0x8560d3817f02c2))) (q (q (w 0xbde2b4848906a5 0x30cc3068a350429 0x2fc2c381a705ee 0x1645ab855d0172) (w 0x69c17b8b310aca 0x2e42ae80bf0b0e 0xbda05fc05916ae 0x160c0d3835502f6)) (q (w 0x2d5c05c855d0b0a 0xfe4397421580b2 0x12ae17b817b05fb 0x69c2c3805b1d19) (w 0x2e413b855d0956 0x2fc10a805916ae 0x32044024059842a 0x18340bf8075146a)))) (q (q (q (w 0xd542b28a5f0b06 0x5cc0bd8b310e1e 0x2e417b84ab02c2 0x1d461140bf8aba) (w 0x85423f870e842b 0xdc41ad8a350f22 0x15a42c2860d0c22 0x743c68b791622)) (q (w 0x2fc007815902b6 0x344205fc55d0172 0x17bc2eb42f7870e 0xaac2b38011063a) (w 0xd4c01e8b3106d6 0x28d409f447f8aba 0x5ec0f4872f0c1a 0x11fc2b4856502c2))) (q (q (w 0x68c15381f3137e 0x30cc2c18b1102fe 0x2fc05c82770b0e 0x4fe2ae805905ee) (w 0x68c6e386770bad 0x26fc22481f30c7e 0x22f41b582ab0022 0xd540bd85690ace)) (q (w 0x2fc05c8277054e 0x4fc1c0855d05ee 0x28ec62f40b980b2 0x2fc05c800f02b2) (w 0x1662ae805905ee 0x258a05cc01d0f19 0x11244b340bf89d6 0x441b58b9c827f))))) (q (q (q (q (w 0xc7c15541e982f6 0xeec2fb42a782ee 0x374078447f8cc6 0x1e8426d87a281e3) (w 0x16260bb8d728983 0x1eba307cb5d0ac9 0x20aa35ccbc711a6 0x301a38dc81b09b6)) (q (w 0x15745ae860f0ba6 0xf8c1ee8bd08ba7 0x29b40f5866287bb 0xb446a082ce87c7) (w 0x13c427b833e8e5f 0x234e1278a3c8f1b 0x19b410f83cb1155 0x2c4c18483470686))) (q (q (w 0x1ac03186ae91e3 0x2f446538de491ff 0xf4448949478b86 0x193c47486690a72) (w 0xfd4327866b0966 0xaaa29ccab710da 0x38c22987710eae 0x57c0ac815d019a)) (q (w 0x360c15c415d86b6 0x1574380415f856e 0x30fc1b885730f82 0x94424980750742) (w 0x18042b987c08e03 0x23143da46018bb2 0x58454547579a4a 0x196442883409227)))) (q (q (q (w 0x1acc2f6843b0652 0x1b2438b855b0de2 0x156e3db87c302d2 0x89c2ad81fd12ed) (w 0x1f042ae89130c0a 0xd6c1288d290926 0x103c1cf836106ba 0x156e03a85990742)) (q (w 0x15b42d98aa70f99 0x1d41cf835b0ab6 0x9442cc8d2902c2 0x182c1c686008ab7) (w 0x17f438045ed8c0a 0xfc421d84588c03 0x182e383870b0de6 0x182c1bf85230ead))) (q (q (w 0x1efc20a840f071a 0x17b43008ceb0c12 0x5fc2ad8371009a 0x1f0c12882df0926) (w 0x11444e980090f6e 0x1d432081af0b32 0x63e0c7857a871b 0x22c34382ef03e5)) (q (w 0x51c0a28deb03ea 0x52c0888cd3139a 0x16cc20a840f0a46 0x181430487510f7e) (w 0xc943468c4919d6 0x19343db8771068a 0x193c3e585990caa 0x103c567860285df))))))) (q (q (q (q (q (q (w 0x35d422a43a5874a 0xe94455835d082a 0x934122879904ea 0x193c32a82ef04a2) (w 0x1edc3e186270cae 0x9d601d87bb0bf6 0xbbe68489711ab1 0xc4c1a081fb0cd1)) (q (w 0x258c1e58a72874b 0x8ac53c455b80fe 0x13dc3c445ed90da 0x7471e460189e2) (w 0x182e5e580b8803b 0x334a32bc5230d89 0x3b450f46598296 0x1b1622488848d1b))) (q (q (w 0xeb22ffc4430bfd 0x168c567401d803a 0x1c061c08c8a875b 0x2d2a383c59713dd) (w 0x163c6ab47178b4a 0x21462ae8c828eaf 0xa2a442c3db161d 0xdcc61a428b8b86)) (q (w 0x244e2cb8b5a86e7 0x1a2248bc0d1122d 0xcac51b4953957a 0xbce1a582f292cf) (w 0x23c2140cb250501 0x164c42348f195f2 0x26de2c987d8934b 0x16a42d38e4b0fb5)))) (q (q (q (w 0x27be07f8d9693c3 0x284419280f517e9 0x287e21c864f156e 0xd6c07a8d9b1c3d) (w 0xdc40ce88bf1422 0x28be26d87931866 0x4ac2d3835102ad 0x144c665864f143e)) (q (w 0x1fea2d3c4390902 0x28de30e8585045e 0x28ee26d8a4910c9 0x136c523ca490fc5) (w 0xe9c4b9856c94e7 0x16cc6b0497382e6 0x25ce6d8897305fe 0xe9e06683a71b51))) (q (q (w 0x2172125c3130495 0x25246dc4a818b32 0x190435c8d0b1ce2 0x252654084eb1872) (w 0x18c2540c01105f9 0x25220abcd2f02ae 0x252621c800909b6 0x15746dc81731ba5)) (q (w 0xdc42ec8a1e9517 0x22fa50fcc3319ca 0x27841d7848501ae 0x4ac3fc8511143e) (w 0x18b43148439131e 0x28ba549cbf104de 0x2a4c3f183a7874e 0x2a2c0cf804109b6))))) (q (q (q (q (w 0xe9a517c4510016 0x33941b885d90b4e 0xe9e2b784db1866 0x33f44c785110e19) (w 0x4ac2d3c6310e2a 0x43f187db0c9e 0x136c52a8a2f074e 0x67c2b789490872)) (q (w 0x4ac4f085a6874f 0x42b784390c9e 0xc1e488be8b4f 0x413586d918ba) (w 0xf2621c8cfd055e 0x19541d7835d1359 0x33f41e487131822 0x40d780410872))) (q (q (w 0x169c26d8853055e 0x2c545819f0ade 0xe9c157826b08a2 0x39445f43a794aa) (w 0x1ed413986b7090a 0x55c1d78715143e 0x263c67e85110e1a 0x1f2c3db864f0256)) (q (w 0x2a2c1d387c30f9a 0x10e426d8451033e 0xe9e020800b0ade 0xeba1e4c59f0f61) (w 0xac22d3c7a907e2 0x167c2d384d50a22 0x1fe4327812b0082 0x136c1e48bed0872)))) (q (q (q (w 0x1212158c3a70012 0x55c139889f0f52 0xac445f845709aa 0x4ac020856f17da) (w 0xe9c1e487f90c9e 0xac621c800909b6 0x167c3cd80590f31 0x136c32983c88b4f)) (q (w 0xeba329c0090b4e 0x18c4288828715ee 0x35c3a187130bd2 0xac42d3865317e2) (w 0x10e4327812b0ff2 0x1042b789490bf6 0x2426d83a70792 0x35e00483a710d2))) (q (q (w 0x19ac3548205174d 0x13ac07280d512c6 0x2cc24240d58c9e 0xe3c26a8a1102ae) (w 0x4ac21c88bf08ae 0x193c45f834b0012 0x2192059c4390ff2 0xf246fa87e3025a)) (q (w 0x35c004855d08f2 0x2ca06bc4db1492 0x4ac3f9810301aa 0x269421c883f0c9e) (w 0x164c06b86eb09b6 0x2ce4a485fb0012 0x26dc4b98d0b1c7d 0x269421c8bc10166)))))) (q (q (q (q (q (w 0x35c00486eb09b6 0xebc32789048167 0x35e18d8d6081ab 0x14446b083f71a59) (w 0x19aa072c64f0a26 0xfc2081c6510966 0x4ae08e811b01f6 0x143c5b583af0b16)) (q (w 0x7c620981f0850f 0x19435b83f11ac9 0x1922095c12b00da 0xada158c0130216) (w 0x1d7a171c2e305c2 0x157447e8017070a 0xd2e34e8be68637 0x5ec0b98ddb146d))) (q (q (w 0xe3e5e88bcf0aba 0x204a1d3c2d90c95 0x22621e4c4db008e 0x162c36f45e9896e) (w 0x19261f786e08c63 0xfb61f683eb14f1 0x18ec13e8d9903e5 0x1ec402387a08ca7)) (q (w 0x88c115857a8dc3 0x20742c780088457 0x321442385df094e 0x3fc3f18df11912) (w 0x20b43d8852b0f26 0x1c5661287ca8e27 0x21942ae892b1516 0x376442381d30fc6)))) (q (q (q (w 0x1c4c40e87b10bf6 0x297442e4713905a 0x129c32547138e26 0x1f8a389c7130ebf) (w 0x24ac7078a8b0e2a 0x20746ec88470aba 0x1c4c07a87b10ebe 0x20b432388650d3e)) (q (w 0x1f3c3e545038a06 0x1f8c432832d05b2 0x140e3d8850305ae 0x140a389c3df17a1) (w 0x12c4718471590e2 0x1c54623882c8f9f 0x5ec16d47f990ba 0x21a6325899b180e))) (q (q (w 0x211c4348ca914bd 0x148c2bf817f030e 0x1e4c3fc82510b3a 0x129403a82af035e) (w 0x1c562818715105a 0xb340d58aaf1b15 0x16413b80f51542 0xb5402c8847153a)) (q (w 0x1c543f181af09fe 0x129441684390a06 0x140a3c9c4a7103a 0x129c40e80e31666) (w 0x195c3f147938f26 0x1d5a434c7150ff3 0x20b4700886b064a 0x21945ea884710d2))))) (q (q (q (q (w 0x1f8c16a827700b2 0x255c28147158e2a 0x6da38ac7150f96 0x29ac46a48699cf2) (w 0x207446b8502913f 0xb546c545038e2a 0x23564c486f88e2b 0x1e4c28185df0c89)) (q (w 0x18e45be45038a56 0x1e4e0ce87e88bbf 0x1fa628180b310c1 0x2445f83990239) (w 0xfa42678b208733 0x14cc43785310096 0x201c429848119ae 0x3843f4883b0872))) (q (q (w 0x46c1ca8a10899f 0xeba1cac00914fa 0x141c1ca8c9b1082 0xe6407084cf0a16) (w 0x20ec21c880710a6 0x2c6f043958fd2 0x157437c8b7d0762 0x133e57088468733)) (q (w 0x1fa62ae892b1515 0x149c24f833d0961 0x341c20848418892 0x14345e18d5c8823) (w 0x10f4242486f86ee 0x22fe22e84570876 0x207247ec2770599 0x2bac6b2490589be)))) (q (q (q (w 0x1ac74d86b51293 0x9544c28eaa92e7 0x2bac373811d00d2 0x25c446886b30d6a) (w 0x3ec07b88ef1182 0x30406583030622 0x32c07d8973065a 0xabc000885300d3)) (q (w 0xabc00080688197 0x108412489ca80d3 0xa0442683a11ac2 0x179438886d30b16) (w 0x1edc3e1855b1346 0x189c23c8b150f96 0xddc2ba8441087e 0x9263e685930c56))) (q (q (w 0x13b418a870d13f5 0xc5427f428189b2 0x29a427f44218686 0x1dc46fb8df08883) (w 0x213649987cc8c57 0x163c54f4933990a 0x24ce21087c11266 0x11e4499862b1099)) (q (w 0x1102210ca250842 0x32ba21cc7bb0872 0x257421c444184c2 0x108621087c70d3e) (w 0x1eea21cc53b0dc5 0x1ef43e6803b1802 0x13fa210c4ff0842 0x1f3421087bf15c6))))))))) (q (q (q (q (q (q (q (q (w 0x13fe20685328843 0x1cdc1d785bf1505 0x21362b18d608c57 0x1e64499c59f13b1) (w 0xb424b9c4210f92 0x3d44b9819d10f6 0xfb419285d9090e 0x1f2c4368a790c92)) (q (w 0x194a243c513013a 0x6743b8863b1b8e 0xc9420b8df490f7 0x11e42c285d90d26) (w 0x1f2c327855d033a 0x105e3e3887b013a 0xc5403580630fb9 0x270a3eec7b70f86))) (q (q (w 0x19ac194832f0eaa 0xc5417a8e531ac2 0x1edc3e184170f32 0x2743e5864f0ade) (w 0x26c4554417890e 0x176410d855b1996 0x269c6728d191b7a 0x17ec32787b70f86)) (q (w 0x2743e583f30b32 0x10843e487cd082e 0x2743ee87ca882f 0x105e20b87990f9a) (w 0x8cc13f89c70e91 0x339468c853f1c16 0x121e088819d0aba 0x1ef2054c14b0151)))) (q (q (q (w 0xb42243c417090e 0x112c085827f13a2 0x5d40b7874903e6 0x194c5a047dd8ee2) (w 0x37943e58ab7064a 0x14fc6e385d90fba 0x674243855d19ca 0x1f3420b87bd0ee2)) (q (w 0x1084088872e890f 0x354c3e58ab7064a 0xdc403a839f06b6 0x15bc1578a5f0b4e) (w 0x17ec21087990f92 0x34ec0bc8bce8a7f 0x363422585c50e92 0xbdc4ac8841067a))) (q (q (w 0x5e653c85050aba 0x2cc457284af14c9 0x354c6f28ba1128e 0xbdc2fd856f0842) (w 0x5e43e547dd8aba 0xec29f85810fba 0xe343e341798bb2 0xec3dd81790a7f)) (q (w 0x1f243e684170f7a 0x5e621084870f32 0xec3dd853f0f31 0x1f243e684170f7a) (w 0x18aa29fc421090e 0x5a43e586cf07da 0x7dc1ae83611bca 0x6ec499839f02c2))))) (q (q (q (q (w 0x160c0bf83710372 0x1d429f85fb0b0a 0x1f0c2ae81790b4e 0xec3dd82af0f6e) (w 0x1f243e684170f7a 0x5e621084870f32 0xe8c38583e906fd 0x6ee08a83f1073e)) (q (w 0xf9c06e87b91425 0x2b941bfc4cd1bd6 0x2c4c4e5896287d3 0x137456c8d6f11c6) (w 0x5e471f43f18c9e 0x327220bc4210f92 0x2bcc6c6448782d2 0x2fec3a886590296))) (q (q (w 0x66c0e181c50e92 0xb4416589f905be 0x44431e844b0892 0x1084228841713a6) (w 0x7165fd87508387 0x52c0e2453f8cb2 0x14fc1c58057028e 0x4440bc81c3093e)) (q (w 0x114420b89d30a46 0xd6c6cd87988387 0x1c41a2839f049e 0x14fe2e3861c838b) (w 0x7143a8842f04c2 0x274c24f8371119a 0x71619287bf08a2 0x160631e82df113d)))) (q (q (q (w 0x23342c08dbf0a7d 0x11244fc81790ee2 0x1606210845113a6 0x8fc12780a90ea1) (w 0x14402a817f0926 0x1e6416f8a75118a 0x11244fc85811b32 0xce46e081c50c72)) (q (w 0x1efc29181c3066e 0x274c08881790ee2 0x2a62108451082e 0x1e7c1ea88cd0a7d) (w 0x7c450e81010d0e 0xfc43e585cb095e 0xd0c0fa823f05fe 0xc9419c8dc1068a))) (q (q (w 0x17ec3db87c30ee2 0x114420b89d30222 0x1f040548ad90a56 0x4063e6842102f2) (w 0xb2c16f81c118b1 0x70e31e863905a2 0x70c24c85051381 0x1f0c1f887cb095e)) (q (w 0x17ec0bc87c10f6e 0x114420b89d30222 0x404054852b0842 0x31e43e340a98f9a) (w 0xe440df41018152 0xc940da845905a2 0x1fb413a887f01ba 0x274c088863d086e)))))) (q (q (q (q (q (w 0x2a472a87c708a2 0x1f240bc87c10f9a 0x21c1c541bf8842 0x24419281470cb2) (w 0xcf20e1c14b06e2 0x31243a881c3037e 0x1efc29181110fda 0x1f0408087cd0f8e)) (q (w 0x5e40548e5513a6 0x2a621084510f92 0x2e2c07283290ead 0x1f2c3de87b7062a) (w 0x1f243dd803b162a 0x3963e387c10842 0x35c080c1fb1479 0x38fc3e8855b199e))) (q (q (w 0x26c53c8693065e 0x193c3de87b70f86 0x1eec01d8b150f96 0x5e405484210f92) (w 0x1f24124886681af 0x1a3c17a41bf8842 0x1f2c29585fb037e 0x1ef421087c9162a)) (q (w 0x1f0405487bb0076 0xbd43e541bf82f2 0xec21087c9162a 0x3940df80d68387) (w 0x1ef206bc1790152 0xec58a87cb1452 0x10843e480a90f76 0x2a406b87be8153)))) (q (q (q (w 0x35e47885348153 0x1f32072c4e5062a 0x8842bd40a98152 0x8ac1a28179843a) (w 0x716372862a837f 0x272a115c32b0d65 0x8145bd87b70f86 0x238c327866b12c6)) (q (w 0x1efc01d87bb0bf6 0x157468b8b068493 0x1f1c3f685e31a5a 0x258c55b85d90492) (w 0x2dec3db864f0cd6 0x2a43da87bf1182 0x160c68e85648493 0x93e2ec87ed0aba))) (q (q (w 0x330434986271279 0xec3dd87b7049e 0x93e3e3841b1182 0x303213ac1f11399) (w 0x1edc13a81fb040a 0x2a43da88c10492 0x1efc01d87bb16f6 0x2bc58b848484eb)) (q (w 0x63413984848657 0x156419582bb056e 0xd6c6a985650b26 0x1f0c22b8455112a) (w 0x1f243dd80a90f6a 0x9ce2fd87cb0842 0xe7c20980231245 0x297c3e040238736))))) (q (q (q (q (w 0xcae0bf83710ae6 0x1c242c983c51229 0x10843e487b70f86 0xcac01143398bf6) (w 0x12424288bf0672 0xad415b8693044e 0x9cc3178627087a 0x23045bd87bb0f86)) (q (w 0x2a43da87bf0076 0x4fa011c2490f96 0x5fc6c682b504d2 0x160c2c285cf0702) (w 0x17643f6855d049e 0x1f1c738841b133e 0x9243e582750046 0x1f245bd80a90f6a))) (q (q (w 0x1ed419687bf0842 0x385434340238152 0x1eec26f80228493 0x1f2a011c7bf0076) (w 0x8c3de8b1518e6 0x1f243df80a90f6a 0x141c07240238842 0x8e01187cc849f)) (q (w 0x2a43da832d0385 0x1c5c10d87fa8387 0x17641fa83050aba 0x2adc1d2886d0a72) (w 0x17ec3db87c30c9e 0x1f0405487b5065a 0x9d65d088a884e7 0x9cc3e5869d06fe)))) (q (q (q (w 0x70c3dd80230f82 0x1acc364802884e7 0x7dc120862f04e2 0x61c4898d2511ea) (w 0x1ed43e1807504e6 0x2a43cc81c30f76 0xa63e684210f92 0x380a0d6c0510359)) (q (w 0x179c2f28963111a 0x193c55b85b3074a 0x1edc3e18da30c36 0x1eec19687c10bf6) (w 0x70e05487cd0f6a 0x7de0548d550f69 0x155459786730871 0x9ce196864f074a))) (q (q (w 0x1c9c28b83a90c55 0x9541828c0c856f 0x9cc15b86ed0dca 0x21b41d285e70bca) (w 0x1a743e5864f156e 0x14ac3db87c30386 0xa40d785fb0046 0x7dc23c832d0f82)) (q (w 0x2a401d87b50f76 0x25f46a541c38f9a 0x2c5407f87cb156e 0x1ed421087c90f7a) (w 0x25d41f442738152 0x1eec2ec8ab70f96 0xcb4139803b0386 0x8c3da87c10f9a))))))) (q (q (q (q (q (q (w 0x6ec50c41c38152 0xcb45ba869301f6 0x7dc649828a84e7 0x70c0118b150076) (w 0xa621087c90052 0x7de1fa82ef11dd 0xc2427384d51229 0x21b41fa81f703b6)) (q (w 0xec3dd8ab7074a 0x1f2c327888b0f7a 0x1edc3e1832d0052 0x15bc05485fb0f6a) (w 0xe8a014c7cd0386 0x36646f341c380da 0x37b20edc55d0cc2 0x7e430241f781f6))) (q (q (w 0x2ffc3dd428b8cd2 0x18240fd85c0856f 0x1ccc20785e10c06 0xd8426b8ac7090a) (w 0x3ec22c8457079a 0x10dc24f42ef81ee 0x1f0c06e852305de 0x1eec3e380230f6e)) (q (w 0x1ed43e68b150076 0x1f243e58e710152 0x2ffc07a80290842 0x1f3458a803b0f76) (w 0xbbe21087c90f96 0xa42108e710f91 0xbbc18a81e28657 0x1f1c3e680a90f6a)))) (q (q (q (w 0x9c40ab41e38052 0x156c56d80d508fa 0x1edc3e187bd0a22 0x193c2b781e306e2) (w 0x2a43da85e10bc6 0x1f3443680290f8e 0x45417186de82af 0x17f41d08ad50b16)) (q (w 0x2a0c25b81030b6e 0x14ac3db87c31132 0x1ed42f085e30046 0x21b401487c70152) (w 0xec3dd855b08f2 0x55c0f183710f9a 0x1f3405487b5065a 0xa421087c91ce2))) (q (q (w 0xb8e1968ab682af 0x1f3405487b502ae 0x2c5401d82b682af 0x1f243e681570f96) (w 0x49460f42b78842 0x5d42e787491b1a 0xd6c2ae85690aca 0x78c1c383810046)) (q (w 0xec3dd838d0f32 0x1f340ab87cb162a 0x10843e480290f8e 0x1b449184588047) (w 0xe7c0dd85e1082a 0x3ec01182730736 0xdc43db87c3056e 0x1eec23c856f03c6))))) (q (q (q (q (w 0x1f341958b150076 0x2a43da80290f8e 0x10843e481570f96 0x15d431288548047) (w 0x8c3e087ed1caa 0xa43e681e306e2 0x10843e480a90f6a 0x13cc27d8b528047)) (q (w 0xee0758b3a8053 0x2a63628783002d 0x2f12092cd3d025d 0x2b1c57a41578aba) (w 0x1d40928b3301b2 0x2a5c34582ac824b 0x78e34e88c88377 0x8a003c0071005))) (q (q (w 0x29dc52c427380b2 0x20b41ca881c856f 0xcae3088e5e85df 0x1f5219cce0d193d) (w 0x27b4116437f93ce 0xccc11285e70316 0x960128ac68317 0x9c1e380fb1a89)) (q (w 0x14d408e843d0876 0x175450589c1022e 0xcf2013c4df01ba 0x42c17e42258a52) (w 0xc646b0422d8226 0x1e8c5d8875a8667 0x2cc40f438d901e 0x13c1674391905e)))) (q (q (q (w 0x804148404f80a2 0x208a18bc3171ac2 0xccc3f243a38792 0x1f8c0b785670b66) (w 0xb64011855d1a36 0xd9c2eb43a98c96 0xf262ae8c070ace 0x13c4222890108e1)) (q (w 0xc3c32286a502c2 0x1f8c32582d90046 0xf34452860e879b 0xb6401187e30c9e) (w 0x161452f84030fca 0xf362ae864b0382 0x1b0430783df1a65 0x1f5468283f90186))) (q (q (w 0x161420183cd013a 0x1dd42ae81c114be 0x37443ef864b05b2 0xfe405e863e879b) (w 0x1f54682844316da 0xf243378679013a 0x15746e883cd0ace 0xea432582d90c8a)) (q (w 0x282c3eb40bd8fbe 0xd6c1ed85d70d36 0x19142ae8c070ace 0xea605e87d30752) (w 0x19bc31f8269051d 0x15543a943cd8046 0xf342b2852d014a 0x34141fc88ed0896)))))) (q (q (q (q (q (w 0x1f7c322869b1582 0xb6405e87d31b3e 0x71c0e4817502c2 0x297c536823d0806) (w 0x192c1d481c10b0a 0x34dc3f141c78aba 0x367c1d48161038e 0xb6401180bd0fa6)) (q (w 0x2c2c31f40bd8c96 0x183c0b081db088a 0x18342f787d30ace 0x1f5c1878bcd13d6) (w 0x2f434c869f0fc6 0x1dd42ae82d90046 0xf2205ec64b0c8a 0xb6c32541c782fa))) (q (q (w 0x1f9216dc0bd03b7 0x22b43cd43a982a6 0xf563f187df017a 0xa8423884450c1d) (w 0x25ec2b384cd0fa6 0x2f3430685ef0a62 0x1a7c3f287d70a1a 0x15743ea82db07aa)) (q (w 0xb6e3f186450c96 0xf561c384b11701 0x1b045ae873d0ba5 0x1c043ba873f0186) (w 0x157405e844307aa 0x30c3bc84888187 0x235c3cd40c38aba 0xb6c06183d58fa6)))) (q (q (q (w 0x39b43eb40c3817a 0x30c34c869b0fbe 0x2f632280bd0f36 0x23ca061ce6d0f35) (w 0x2f425187d5104e 0xa0e141813e85b7 0x293c53686c103d6 0x39cc006800b16fa)) (q (w 0x34ea1efcac10aba 0xec42e785f703c2 0x22021efc55d07be 0xfa62478de9128e) (w 0x161c0e08a0d180d 0x2b043e9855d0702 0x123452f43f18c8e 0xbb421a802d118e))) (q (q (w 0x173c360813f0892 0x2f42ae86850d02 0x28ac3a94417891e 0x1a2405282ff0843) (w 0xf744a685cf0392 0x17dc37b86c1047a 0xfc447684170cba 0x191c2ae8bcd0a56)) (q (w 0x2b0472b83e90fbe 0x1f7c2a0877505b6 0xb6c3ba8e5707d2 0x1cfc22583cc8393) (w 0x2f44603816102ea 0xf7c68287d31b3e 0x14ac5e681c90d32 0xb6c560855d017a))))) (q (q (q (q (w 0x72616d87d3141a 0x1a6462b80c30fbd 0x72416d8ac10aba 0xf3673687de8187) (w 0xf341efc94718c9 0x72406188b90f36 0x129456040c385b6 0x2f406187d7094e)) (q (w 0x1f5c25383d48187 0x248431041c9817a 0x34ea1e6c54705b7 0x175c1b7856702f6) (w 0x6944c483b11252 0x1fec2c2858303c2 0x16c0a343d58aba 0x29b411d8d51047a))) (q (q (w 0x342c01143f18806 0x190c4958a8b082f 0x1f4c06187e30aba 0x72405e87d7094e) (w 0x10e645c8416886b 0x1f4c06187e3086a 0x72405e87d7094e 0x10d434f8438886b)) (q (w 0x1f5c25387d30392 0x72606187e3017a 0x1f8c45c89eb0045 0x8a21ac1c90186) (w 0x159c1ad817301d2 0x30c3f1860d0aca 0x10d42ae81c9179a 0x7244f587e281d3)))) (q (q (q (w 0x190c4958a8b0046 0x1f4c21a855d01d2 0x1f8a074c0bd0186 0x2f342ec80c30752) (w 0x128c3ea855d0392 0x19b2074c0bd01d2 0x1f4a1d4c30f09ca 0x2f4251843591ae)) (q (w 0x1f9205ec0e90f36 0x2f43ea81c90416 0x72406187e309ca 0x30e41383de817b) (w 0x3a649a8da71549 0x1640e4ca010045 0x194c3c944398f62 0x10e416b8c8508ab))) (q (q (w 0xbae2ae8b5105d6 0x32243098e1108a9 0x10e62ae8b5105ae 0x16401182691205) (w 0x2d14165445582c2 0x11546c28353020e 0x190c2b28567007e 0x8c2ae8bcd0c1a)) (q (w 0x26cc513445580b2 0xdbc5b1846b08c2 0xfc59883d3020e 0xcac2f785670c46) (w 0x15745e680590872 0xf4e226801a8657 0xdb400889bf0951 0x17140f983d306a6)))))))) (q (q (q (q (q (w 0x2d44295832b0b8e 0xcae2ae8bcd0bde 0x69c5ed805b1c59 0x164011830f0656) (w 0xccc05b432b88aa 0xcac5e88c070b66 0xcae02c802313d6 0x171c2b381611205)) (q (w 0xcac134827d03e6 0x164011855d16a2 0x1df42518b568657 0x16401189eb0656) (w 0x28043d1432b85d6 0x1264261866287a7 0x2cc413f844b17ee 0x54c1e982f7131a))) (q (q (w 0xfc0f289eb016e 0x15942b38d3b02b2 0xcac64286450c1a 0x176402c802305d6) (w 0x2062175c55d179a 0xdb43d0832b92ee 0x115673687a2889b 0x3a0c4a0836d0e25)) (q (w 0x39b440c447d8aba 0x130e3528644891f 0xbf226ac52b05d6 0x141e2ae8a2708fa) (w 0x74a29cce6d0f61 0x11fc51341d39c1e 0x71c0f281e10aba 0x29b45ed453f80b2)))) (q (q (q (w 0x71c0f0853f05fa 0x14ac02c81d30952 0x1354175855d179a 0x14fe2eb8d3a838f) (w 0x38246f083b10bed 0xbdc11682fd04fe 0x15745e681c70946 0x20620e3c4d505d6)) (q (w 0x14e2116c85d13d6 0x2941168b3f130e 0x128c2fb86f7047a 0x23b41ee84d5179a) (w 0xbac2ae852b0762 0xdac60381750066 0x235402c8023038e 0x2c175855d0762))) (q (q (w 0x10242fb43dd838e 0x10c226ac55d179a 0x1354052443187fe 0x14ac2ae8bcd0862) (w 0xc3c4f5844c8863 0x2b444a0822d0a72 0xf744948b31006a 0x2c00682eb0aba)) (q (w 0x71e02c8023038e 0x3214619874b03a5 0x74e2ae82d7033a 0x224a116cbb50e95) (w 0xbae3378bf70916 0x191c598856712da 0x14ac32584a905ee 0x74c02c8e73001a))))) (q (q (q (q (w 0xbaa1eec55d038e 0x2dcc1ee8bd10ba2 0x161c37c83b1080e 0x192c32384a9045a) (w 0x71c2ae8bcd0a56 0x106c303422d83a6 0x2ab4175c431167e 0x301c2d980370066)) (q (w 0x39cc5e685d917a2 0x15740e381d300b2 0x16cc13382ea87bb 0xd401c856712da) (w 0x39cc22583dd1662 0xb0c1d88407093e 0x17642c386f90346 0x1640e981c7179a))) (q (q (w 0xe62ae82f7045a 0x12340a484bf135d 0x4fc15f865b0c86 0x34ec2e78e730022) (w 0x29b411d81e1047a 0x2f3401c8381176a 0x1640e981c70aba 0x39b42604039845a)) (q (w 0xe60e381d30072 0x8c0e98e6f0f59 0xb0c658422d80b2 0xe41168818857f) (w 0x74c22a4039817a 0x289c74182fc845b 0x78469d866f0cf2 0xbdc22187010bee)))) (q (q (q (w 0x1640e984a31302 0x8b441442eb8aba 0xbac02c81c7013a 0x71c2ae8bcd0072) (w 0x336c0614039817a 0x2f40e380390d32 0x336c5d08c9e8073 0x112c5fb40c380b2)) (q (w 0x157417b8b3104fe 0x8b621c8c84838f 0x1e8440c80730eb1 0xec400588d485d7) (w 0x301c494821102fa 0x20421eec55d17a2 0xccc41d44319a16 0x16e2199c4a5107a))) (q (q (w 0x36d469b44398b3a 0xa42226c0231032 0x113222ac30f01c6 0x5f43bc85030872) (w 0x2f4460381610422 0x11543d0443980b2 0x191435285030872 0x5842d980230666)) (w 0x2f44108817d0ef2 0x199cc0700b2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,10847144930335655264275),(3,16644776003),(4,6980034645),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,9445872514449899380905),(17,1474612),(18,1787965339641225239),(19,477434892520013879),(20,9335065932723589333078),(22,1040433780048076967),(23,62871669742819887916654734),(27,98967322140813),(28,136904700600374),(29,9298118379386046562428),(34,3911007015290383204374),(35,139102516093015),(39,855785096552194183),(44,15503646901),(47,7305658333200229924999),(49,5838807047),(51,468400752277372935),(52,69826102698039),(53,335877),(55,2751627281),(57,62126970707985),(62,990910129816895621),(63,57180846399558),(65,71334740884036637108084869),(68,539804728798110070748749037703),(71,572025879736934462),(72,4685981958661636407358),(73,1819524075560099884),(74,1153060607996166317),(75,9187478468785342161058),(76,277330607474187983474303238160),(77,8523726907),(78,139103724535895),(79,6789226060324322844692),(81,7674566190327542120583),(84,8302007728900404772999),(89,8120885333),(90,7181353014),(91,11073994836),(92,1966243),(93,572025879736934455),(94,136904701296694),(95,69827377856597),(96,8523317303),(97,9335174030110903402679),(98,1017913033534840980),(99,972894631594926228),(100,117661972979867),(101,1134976933408022583),(106,21104030014092484674631916113218715694),(107,37782510945688110338949180),(114,563003285775695938),(116,1819524075560017961),(120,8389304380),(121,1121523314164293729),(128,8389500973),(129,68725852823612),(130,25994340335139282386731012),(145,1837530227933806636),(146,38387305950935794711978025),(149,224855832674359),(150,127002116546615),(151,14610393321811267387458),(154,5839020054),(156,68725181423666),(157,7674638251220450508936),(158,8228184702363708260488),(159,1139534965237276850),(160,32989308690452),(161,8191174119527472611470),(167,9482747966750479745108),(168,66498779337617297465982984),(169,572025879535558743),(170,1130524467044843668),(171,132506654777517),(174,734155464442945557),(175,88859811125191751070040070),(178,1071983720075542734),(179,1315075283132653572),(180,1315079681447600132),(188,468430990793383983),(190,810742502202318980),(197,4685941425712012869679),(199,5963300801718105542842176212631558),(200,3763527634444456624148),(201,10847144912193109417990),(212,819750800968704134),(213,1035923583082487942),(214,1035927981531652233),(216,1819516378978680887),(217,5838905364),(218,696328),(219,11953958580309222031364),(221,8006846298077017841828),(223,57181517430831),(225,57179973910533),(226,20771459326483900381411281915747876908),(227,9224412486579420324005),(228,1474601),(229,472950223541155074972583215240),(233,1121528264114233513),(235,1819524076030214197),(237,1121515066686341288),(238,131948576833633),(239,38085074311363111413989420),(241,76473450434700799750308045),(243,4685941425713019543593),(244,9335070434673412186245),(246,4612235519711716900941),(247,77380034145970576674177184),(248,6510256205),(249,102266259734690),(251,3691151367),(255,38387859393793700307288109),(259,1153054011194450085),(261,69825498677335),(263,279806488954918483400961171522),(266,66525151658025),(267,138554573168781),(268,101167352012950),(274,968389382498730167),(276,30240126828564),(277,14352044305545041469484),(278,9187564047624696160425),(280,105016045478050),(285,131957436039359),(292,9335115471767989493929),(293,8388976657),(295,4612122919823884271682),(306,1116993323036344440),(313,15503646772),(314,77380587593332082769035432),(320,38388006967747941935726658),(321,626465972267852926118792691858),(323,21103644608692609489789277285833433106),(324,3837161484502868074504),(325,37783433377478385121165357),(333,77380587593251809158144020),(335,8117549295912521187534),(337,8389042212),(339,1139510223473844372),(344,69521425950599287018021011),(347,4685981958661636603974),(351,72241287683801667469762727),(365,633898146676437117014570901686),(369,69827377872951),(371,16912465981),(373,8855392010870228418628),(375,138552828133500),(377,3210111812980233805832),(378,1024062),(379,1040455773166428295),(380,1013428677710028948),(381,972895731106570390),(382,131951194325124),(388,8389361723),(389,100066832932904),(395,572025875709927444),(397,1085494518420635783),(401,68727060734029),(405,1080980464439099433),(408,69826370822199),(409,5111783786803857607233095689633888),(410,1013430327178879126),(412,76473745654658066790408245),(413,8523409190731657134287),(414,999917328870719671),(415,981897982156013608),(420,80273342496835),(421,9335137998564702724284),(423,968375087236792383),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(433,1008906931979452512),(434,999917328870793351),(439,116561924366468),(441,53332153065494),(446,47283429670965),(447,7896026165962896482324),(452,136905171460222),(453,126457663250566),(454,963886879765299286),(455,72846562344937013403631797),(456,117661972283513),(458,138546787311701),(460,76171182113325094035439784),(465,1139537163924217958),(466,68727664525357),(467,136903694655657),(468,68726725287989),(470,4575283464424686731308),(471,15053020595190753755202),(473,923326993851793540),(475,7584096333),(476,932334193106534532),(478,68725584339012),(479,986377388634980484),(480,262474118076930293647676858374),(481,65894242622850078675615876),(484,9298240004068071538852),(486,42540184515161070490359503445657305249),(487,75264524615086170844102863),(489,117659019165749),(490,623994324130699164561282875560),(491,563017031214342189),(494,76171182113326193412833448),(495,77380587629366378084597928),(497,9298289548613520146631),(498,558512880086581315),(500,77380587593332082232074402),(502,69827377635407),(504,616566683931853353859925205152),(505,69826572378191),(507,69827176570927),(508,80273342496881),(520,1010278759882453748156994256962),(523,12080619605),(524,68725986926609),(528,819734304602423350),(530,1013429776952729726),(531,4685981958661636341798),(536,1008922873152929845),(537,9445872500154771898583),(538,116560446799913),(544,1085469776657268881),(551,981902380739747986),(557,1121518367436087446),(559,455617248347785985701014192191),(573,100615448461438),(574,9298240004068273201285),(575,9298289548613519884462),(577,12282282037),(578,32039855016569794759639046),(579,722988418814235551456429137924),(580,124259109470341),(583,75264487748614115375611945),(585,57177826205734),(597,72543888064565304504762502),(598,9999933495),(600,8523413684433464918167),(602,53332488593477),(603,52232909922324),(606,8892371094902989766861),(608,1139528367697362984),(609,1135044011402985688),(610,9187514498681872752846),(611,13221855373),(612,2271793298505211346592742542278665),(613,130300651741281),(615,76170812710020874381303895),(621,16979255381),(639,6510329935),(640,138553499295951),(641,138555177050236),(643,623997346519035178528636592262),(652,4649047937567345532983),(653,311992929939422362203222278210),(655,1117016417612955768),(662,14228693133),(669,1824004582758588422),(671,76171182090802696644034728),(672,14831984737),(677,33853944816841031409844268),(681,66527634972742),(682,163857),(683,633900261816956550506476077216),(685,572025879132741702),(687,76170591758970140204089492),(688,319495),(689,892973),(702,2535603291981519605144082547425326),(703,62125628530726),(708,1139534963693494445),(709,218257487446025),(720,1564732),(725,554003234286264358),(726,5838921781),(727,57180980633668),(728,108308875436111),(734,1639378441600868428),(735,1639371844329504812),(742,69825297104947),(746,53332018872340),(747,1135039063399170220),(750,162182394429446),(751,8523346130439054360710),(756,2150173131189781296628164591108116),(757,13503584177088541343790),(758,69827377741871),(763,131957436039342),(764,131407076245678),(767,1013428127954141332),(768,9150598491986426708088),(773,16980148387),(775,1062973771504853198),(792,32038969451239472898392073),(804,69827377619015),(811,123709488275639),(812,1013423728363749521),(813,120411020517526),(817,138555311210682),(825,450567),(838,117110337872005),(852,1751936540138848260),(853,5704704053),(854,222655533957126),(855,1787965337157812228),(856,9445854479158320095366),(858,1823994134176776196),(859,1842008532686258180),(860,136355549347945),(861,999919528296767638),(862,122609976647877),(863,1040401339421220919),(866,1013430327178879111),(867,3350811),(869,3252517),(871,3350821),(872,4464607518428148318249),(873,3252519),(874,1139535514053419196),(876,3350823),(877,1769972931565568044),(878,9335034403677772824780),(879,1783483730447679532),(880,6198664521646495924264),(881,1819512527466643500),(882,1842030525603495980),(884,4685981958661636603942),(885,126452293902441),(887,69823657410009289765077124),(888,14352044320389790793794),(889,14499618272979467206722),(890,14794766178158820032578),(891,131957436039345),(892,1080990919330218182),(893,32988905766917),(894,414377898989232148),(897,3318085),(899,56630687858729),(902,14942340130748496445506),(903,756685010740740136),(904,14610298737421724516418),(906,1121496924677128340),(907,33854018585804027250196524),(908,1040443),(909,1139547059529613432),(910,1139511872942579848),(911,12876304794493026664514),(913,995399427202392084),(914,80273342496875),(916,954843394345042004),(917,1134987379439861884),(918,80273342496894),(919,9150440845105727586454),(922,990910679572979859),(924,963850593599782998),(925,626470505961059945455115870368),(927,819735405523927094),(930,1035908187637710950),(931,1008886589873487968),(934,12684615735),(938,2211045118801780238390740591689772),(943,136904298897592),(944,116561924366473),(945,131951059410985),(947,1134986279256858705),(949,139103388999853),(951,7674633757517434462344),(953,1220649),(955,549710667369923768267649646695),(956,1121514519010779269),(957,2150098844208105591415719610859524),(962,130857387352239),(963,8302025743299115630788),(964,1117012568181407864),(965,2535563672762512274618840083185730),(966,8302030245798761267240),(967,3557138452),(970,572010484829167671),(981,68726725271643),(994,508963938873499696),(999,591805162583355191540070023328),(1012,76171182113325093095907497),(1016,7583809553),(1018,139104932864216),(1019,139104932864215),(1020,9298172441277567565878),(1021,8781690634856698331304),(1022,77380144799411771899838671),(1024,508967238012370989),(1026,1116972980930379896),(1028,6308945939),(1030,9187518950048657055799),(1035,2150170654704944627616123445100548),(1043,9335174030110903410785),(1050,8191322758102626467848),(1062,69827377463341),(1064,131956898906278),(1066,69827176546359),(1068,88255421988844984502124548),(1076,257516918196412422182571917316),(1077,855785096552554646),(1078,69827377741886),(1079,55617339782618253926080599),(1080,5838921769),(1081,69825297276990),(1082,122604070346862),(1083,46733271162933),(1084,56631157776406),(1086,5838921748),(1088,1153060609606951132),(1089,387345855864545300),(1090,8892366584155462828206),(1091,8744644003431160627348),(1092,3911007014740023222278),(1093,1040401338749927479),(1094,8389492795),(1095,434226),(1096,7342659925882862485639),(1099,1067469668241768532),(1100,262472306053458114634320543810),(1101,4464621033075656753200),(1102,139104396001476),(1104,34156065411124715673796614),(1105,69827176415287),(1107,94569006997636),(1108,1153060609002799292),(1109,262470492037476332793191841836),(1110,8389533737),(1111,8389402701),(1112,563000534983155732),(1113,9445872508950931939516),(1114,1080963973643952181),(1115,1080933736537448515),(1116,140754199945385),(1117,4381532846036382140717100620898402),(1118,124259042361493),(1119,3911124121526621863942),(1120,69825498669118),(1121,1139543212849635536),(1125,382843355748802580),(1127,8389533793),(1128,222108462850094),(1129,8388943889),(1131,696361),(1132,47833453879334),(1133,68725651447861),(1134,69827377766453),(1135,7583809577),(1136,69826572116009),(1138,8892407117650882560162),(1139,138555311251631),(1140,69827377725500),(1141,15168315597),(1142,1080988170416955598),(1143,8523276336),(1146,69822679760934),(1147,69827377725493),(1148,66523675041828),(1149,77682782190773638266167432),(1150,828762948898177174),(1151,1787976885251416082),(1154,1135023662652203101),(1155,4685968447862754230310),(1156,1139543211977121961),(1157,7584096350),(1158,69826572460119),(1159,4026867729),(1160,1121499673590669476),(1161,56628540153892),(1163,3557064723),(1164,69825297047574),(1165,69825297047590),(1166,68723033915412),(1167,77380144848943670346965168),(1168,8781690634856899723441),(1170,2150190453584585897409895756611588),(1171,5838635027),(1172,1135039062660972740),(1174,636377653089681806139644616873),(1175,1139514621721690274),(1176,8389042226),(1178,8523210793),(1179,1121518367436087494),(1180,53332153114644),(1181,882795695307456572),(1183,8389402704),(1185,828762948898160788),(1186,15168209005),(1188,1823994136659910662),(1189,68725986787381),(1190,139103389196452),(1191,11275468809),(1192,1121500773102297238),(1193,633901773380059437864664465589),(1194,81919790981188),(1195,7583735849),(1196,132506655056079),(1197,1126024165750956215),(1198,140754200305877),(1199,1017933926738911415),(1200,9187302802008508219542),(1201,69827377856604),(1202,11275468820),(1203,3691372566),(1204,131406002446487),(1205,508963939007643716),(1207,563017029335531597),(1208,69822679752751),(1210,1548350),(1211,7583793193),(1212,1450044),(1215,7584096348),(1217,8389115957),(1219,8389042224),(1220,117661570228358),(1221,477432143741042764),(1222,7932987261437885997188),(1224,1080987062314016806),(1225,62128917102633),(1226,109408991060009),(1227,51682885550135),(1228,8389058613),(1229,8523395679932774629508),(1230,9335174030106674602078),(1231,544997684701659216),(1232,72542264363739312596639814),(1233,4685941425714160517175),(1234,1135033558257049705),(1235,68727664943149),(1236,434184),(1237,98414813962278),(1238,47834460618805),(1240,2751643665),(1242,68725181440053),(1243,1035927977974374454),(1244,47834460635191),(1245,139104932864213),(1246,8388976681),(1247,1017933926738911410),(1248,6510329941),(1250,1237012),(1252,69827176153135),(1253,277331515939624790701357154348),(1254,37480722203628425615786028),(1255,846777897297813668),(1258,67707520536675951590867080),(1259,1315111018065862660),(1261,1080990361252012126),(1262,1121496924677243028),(1263,1080956276055965736),(1265,68726724927508),(1266,6641584539998488272936),(1267,32989040254996),(1268,68723168157716),(1269,68725986992181),(1271,8781690634850322235447),(1272,79173293711441),(1273,819724408326905897),(1274,563000536661000252),(1275,1157562001888608368),(1277,1819524076030214204),(1278,382843355278901268),(1279,1548336),(1280,434217),(1281,1121499673590669445),(1282,46733808017444),(1283,990909030103941253),(1284,1220630),(1285,6510256196),(1287,1139534964297474181),(1290,508966138500743185),(1291,990910679572709509),(1293,3556835333),(1296,963862685744357416),(1297,3911124121526622322708),(1299,1126024165952250003),(1300,69827377766487),(1301,7583793169),(1302,30575955898485086412284305518407376966),(1304,16912982191),(1305,124258572869796),(1306,140754199961781),(1307,596759038729724021500877914280),(1308,77379554490089513927573649),(1309,8456429653),(1310,1024048),(1311,91816804614185),(1312,450613),(1313,972895731307806868),(1314,1139547611097366589),(1315,1135007167494660150),(1316,8389320789),(1317,68725315903541),(1318,136903627808952),(1320,4058752127208035762198),(1321,508963937195270152),(1323,8892267488468502978696),(1324,572024230469492830),(1325,1134976381840236629),(1326,136905372737720),(1327,15503769766),(1328,15436669071),(1329,1013430327178879174),(1331,9150553435095270719608),(1334,131957435981998),(1335,314473646016437503046470615084),(1336,1319612968828518444),(1337,100061397295158),(1340,69827377872990),(1341,67103352950414751847989380),(1342,1842020080779714564),(1343,657599221734039607),(1344,8855419053362740609158),(1345,68726725238869),(1346,69827377668156),(1347,1013431976379195542),(1348,846777897163235461),(1349,1040448074303217796),(1350,1153060609606951100),(1351,127008760733831),(1352,572025879736934494),(1354,124255820914821),(1355,1022420481855627428),(1356,1022418282630906004),(1360,828762948898250902),(1361,572019281995628561),(1365,8191183131675536392342),(1366,1080961229026295973),(1367,14228299911),(1368,1121500773102297223),(1369,9335065929974743187604),(1370,15973802182),(1371,69827377872958),(1372,138550679412790),(1373,138553900974141),(1375,6493974569610130817105),(1376,1139528367697477686),(1377,508963939007627272),(1378,968378385838825653),(1379,1787965339640979460),(1380,1139540462862303411),(1381,1130522268155822230),(1382,65541),(1385,572024230469156911),(1386,4161200147),(1387,8523620443),(1388,69825498669141),(1389,391851654649405462),(1390,77380587498728999716487330),(1391,1139534415213011077),(1392,572019281996030039),(1394,1139543211977179324),(1395,8117540287063797440645),(1396,1117015317564457080),(1397,222655533981702),(1398,119860593524862),(1399,9335137992517187502225),(1400,62128917225549),(1402,335894),(1403,16912310332),(1405,69827176046639),(1406,9335178533711067709628),(1407,101167352160264),(1408,1220616),(1409,9150431836806961201300),(1410,107760528564244),(1412,7583752239),(1413,98410317652004),(1414,9298127387684947132540),(1417,8389361709),(1420,5704589317),(1421,468430992672809039),(1423,14610393321811267534914),(1424,262470492037476332790708486148),(1425,77380587498732848476881044),(1427,8523595835),(1428,990910129817288852),(1429,123314344747334449559617602),(1430,69827176439887),(1431,8523849787),(1432,108312969494662),(1433,335892),(1435,3691323399),(1436,468396903785209861),(1439,92368641335345),(1440,968378385771675814),(1441,972895727079120967),(1446,1819512527466668073),(1447,8523218991),(1449,981902380337037398),(1451,15503900835),(1452,121504558719036),(1454,119861063303365),(1455,1153060609002537147),(1458,8389402718),(1460,122408425186410819356295234),(1461,119688342092277903713206338),(1462,1121517267924459668),(1463,1080987069898653895),(1464,1122326),(1466,69826370789398),(1467,7859209291242790887558),(1468,1933475),(1469,69825498677327),(1470,8523413684433464918150),(1471,14966071376),(1473,968375087236694163),(1474,138555311235258),(1475,887308094182588581),(1476,6493974569610130817159),(1477,572019281996005463),(1478,131957436063918),(1479,57181114851396),(1480,712711),(1481,436899747228983351),(1482,7969961829221198995536),(1483,468430992672677956),(1484,56628540227631),(1485,17614360195764928077450771906454241284),(1487,5436383252),(1488,9335137995813507465384),(1489,68727664902197),(1490,138555311210687),(1492,6510329873),(1493,828762947890700311),(1494,9335178533710866424028),(1495,1139548160853287132),(1499,124255820685381),(1500,69521204589670402033369222),(1501,8486475169637499846790),(1502,136903694672053),(1503,572019281996005438),(1504,126455112474729),(1507,131952670613609),(1508,4026744837),(1511,15839584420),(1512,15839584452),(1513,50583239294995),(1514,959367887847833733),(1515,972895731307823254),(1516,7859128219301800099880),(1517,127006882062471),(1518,139104932995256),(1519,69822771813145524778877060),(1520,136905171460193),(1521,3837206520499544596488),(1522,1035925232349929606),(1524,7969961830873688367239),(1525,68725987041367),(1526,5839020087),(1527,9187519004481194483847),(1528,5704802357),(1529,1139537711398051893),(1531,137454457340082),(1532,6979870728),(1534,990910679573217413),(1535,696342),(1536,8523849813),(1538,5704687666),(1539,15503753380),(1540,126457864577158),(1541,434198),(1546,138550814466100),(1547,65592084914379326806704292),(1548,8523849820),(1549,4169459613796068098093),(1550,139105067212996),(1552,69822679760918),(1555,727940178971584252433408524294),(1556,57430765657755210121388052),(1557,1139548160517439581),(1558,131952670801969),(1559,8120721449),(1560,262474118076966323544475885574),(1563,1040453574143393927),(1564,131956831363177),(1566,69824827285557),(1567,508967238012370985),(1568,15168209059),(1569,136905372737752),(1571,136905372737751),(1573,69827377741879),(1574,1135039063399170237),(1575,101717040758837),(1576,999917878962151559),(1578,8523849783),(1579,77682819084261787967070377),(1580,139104396001444),(1581,1121518367436087431),(1585,1121514519011033236),(1586,9445872513350387859624),(1587,118207634505854),(1588,12080816263),(1589,180241),(1590,47833252274185),(1591,8389484597),(1593,572025878663061559),(1595,1237033),(1596,7584096341),(1597,828759099802157076),(1599,218262923657225),(1601,1080990919329956006),(1602,136903694672041),(1604,140754199961769),(1606,46733808074805),(1608,116561924366501),(1609,1139543211977056432),(1610,1139534415213011092),(1612,8389533741),(1613,123314344747336099095494722),(1614,468430988847120391),(1615,1139547611097366716),(1617,9445872508950932005070),(1618,47832447131668),(1622,495453140528414807),(1624,1076479072627450006),(1628,5132046384833039917103665514881186),(1630,508963937866604583),(1631,1139534415213011140),(1634,68727664771117),(1636,1040455223477985427),(1639,2576128491667288936085707345477676),(1642,1022438075987951764),(1643,6510329933),(1644,139104932995288),(1645,1139547611097129129),(1646,252559716987521837668862312452),(1648,136349106503689),(1650,130857387352233),(1652,262460819745340580137078677510),(1653,508967238012510256),(1654,1008926177124515936),(1659,1153060608667254963),(1660,549710667369995814319500083332),(1661,4686022496006420889679),(1663,12685050031),(1665,1040455773166289031),(1667,119687567288493311217205314),(1668,13503521126143398363185),(1669,8389304373),(1673,20771378196846996932004104412875571244),(1679,130857387704455),(1680,4685981958661636628528),(1681,468400752277233669),(1683,2576168108166508387948204992708652),(1685,572025878663045180),(1686,309519165997544756919495245870),(1688,122105344938054601393897476),(1691,68723033800724),(1692,116561924366485),(1693,1062973768954380456),(1697,69825498636343),(1700,572008833883758630),(1701,47833453936695),(1703,572019281391763503),(1704,9187491977934352736390),(1709,126457663250599),(1712,69827377856572),(1713,2150158270771006118243477641109550),(1714,3691151379),(1715,4685981958661636546615),(1716,69826371108919),(1718,34088820334630),(1719,572024229798355023),(1724,1842034377115516977),(1725,1153060609002856636),(1731,1139534964834541732),(1733,828762948898046100),(1736,1819512527802261548),(1738,1035947774888738918),(1739,8781690634850322235414),(1744,727940178971584252433408524311),(1746,69827176136751),(1747,1819512527668027438),(1749,1062973771706212565),(1750,139104395755684),(1752,103366375415977),(1755,8389115963),(1756,127006747828393),(1757,6494042131851214160008),(1759,1085469776657326242),(1760,105015642783906),(1762,418881500093194260),(1763,1085494518957334694),(1764,9150598490336890331256),(1765,572010484829167636),(1766,9335137992517053178016),(1773,116562259910788),(1774,1062971022658674852),(1776,9298240001319225622660),(1778,139104396042404),(1779,72846304045459243500118178),(1789,9297978738109106020405),(1790,60150848751903525773131908),(1791,75566387103578757971460242),(1793,2535563671855448907461402672087084),(1794,9445818464105330507949),(1795,1116971880479072316),(1796,1040432131183337622),(1801,572019281995980887),(1803,10773137257317103992836),(1804,837766848812695697),(1806,1139543211977179300),(1807,72846303851796762539081878),(1808,77380144848951916751347888),(1809,9150598458994835988540),(1811,69826572509201),(1812,8892267504412428337297),(1813,9224371956933029675195),(1818,72241841135667322746634374),(1819,20605326119331164377463208779991875628),(1820,1022421581367271574),(1826,127005875380399),(1832,8892407130847169839230),(1833,368681),(1836,9445818463005819134127),(1837,4685981960860659482665),(1838,1080963974248079414),(1839,1062973768954421416),(1842,67102135271651103980306574),(1843,131956831748201),(1844,4685950429614880497685),(1845,72241841135667322746634373),(1846,1121523308392357929),(1847,5704687657),(1849,76472896973821895287046276),(1850,76472896973821895287046279),(1851,83021651173429),(1854,38387564205351728073662512),(1856,9335047913926496157736),(1861,56630687752233),(1863,1040455772629491847),(1864,98966181159044),(1865,515036255277526834930159779856),(1866,77380587593326032837787810),(1868,6510305367),(1870,794701),(1871,32039855025576994484535337),(1874,34156065519223753128034359),(1875,1819516378978639918),(1876,11953958580309893677126),(1878,1842008535035191302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2610896 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e634d84a50865 0x294226c5550eb9 0x10e440888ed01c6 0x7cc7228785047a) (w 0x4432e844912b6 0x8c05c855d0b9e 0x5f40198779006e 0x301c02c8bd10422)) (q (w 0x1ba199c3330702 0x1e94408875d01c6 0xafc325406f894a 0x2e3420480a500de) (w 0x160c0d18aad0df2 0x1de401983330b0e 0x301c01b821102fa 0x164011855d17a2))) (q (q (w 0x4fc19a86a48067 0x1be1b58010806f 0x2044071813d0899 0x34ec0f286630d36) (w 0x112c1ed863f1cbe 0xdbc03d8ddb0dde 0x2d74296806f05fa 0x191432582bd006e)) (q (w 0x16401182f70172 0xe042c281110066 0x1e9201bc55d0b06 0x5fc01b84a51322) (w 0x161a01bc55d0b0a 0x16741cf8371147e 0x1e9441b825100ea 0x2b2a108c55d094a)))) (q (q (q (w 0x34ec0e381e114da 0x71e02c855d0ace 0x29b215fc65b19d9 0x1a6c29f86f903c2) (w 0x32c40e383db057e 0x44401b82110c8a 0x1642ae803306b6 0x522019c0bd0072)) (q (w 0x1024283863f0192 0x2f6c15e82c1080e 0x29b442885f708fe 0x14fc01bc1e103ca) (w 0x164325855d0d36 0x27435240c98c8a 0xf6c06441c79042 0x32401b8d3a8193))) (q (q (w 0x19142ae81c70d36 0x297a01bc0590c96 0x192c01b82c312d2 0x32602c83dc806f) (w 0x71e04e869b1041 0x141c227800d1bc1 0x14fc0f286630c7e 0xaf44c483b10776)) (q (w 0xdc2c28583034e 0x191432581c70192 0x51a01bc0590aba 0xb1c16286470a92) (w 0x198c31f80c9857a 0x14fc00681e5089e 0xeec202840106de 0x129c6a883dd0762))))) (q (q (q (q (w 0x16140d3858300b2 0x79433141c78aba 0x118429f821197ee 0x1ac41ee83b10776) (w 0x191c15e84310aba 0x8c01b81c70d4a 0x16140d3858300b2 0x140c41d41c78aba)) (q (w 0x113c0648bf6857f 0x37840f2800d08fe 0xeec20384090a7e 0x161c37c81a30762) (w 0x32625380590aba 0x78469d83db0a7d 0x15741ee80c914da 0xf6c1ee40c980b2))) (q (q (w 0x29b40f08d3b0a7e 0x118431f42c18aba 0x7944d6847f1022 0xec4494853f06b6) (w 0x161c37c81a3057a 0x32435286470582 0xafc01b855d038e 0xe401980590046)) (q (w 0xd6c1ee40c9817a 0xc3c253880f191a 0x16401180c91042 0xafc05e8033006e) (w 0x136c41040378072 0xdc04e83d28193 0x2f402c80230066 0x31946d580c28067)))) (q (q (q (w 0x157434c85c319b2 0x1640e487a4806f 0x1e820d1c4a70187 0x16401184171402) (w 0xde0d18037057e 0x68e33084bb17ed 0xcc01b8c430185 0x74a019c039017a)) (q (w 0x2f40198ce5045a 0xde5b481d68067 0xcec24e86390961 0x1b9201cc3810a42) (w 0xdcc38840bd8626 0x30e06881150b16 0x1cb20e3cc771729 0x28ec41741c9951e))) (q (q (w 0x7964cc803283a7 0x39cc576800d0505 0x7ac2fa8d3b0b9e 0x39d2006c55d03c2) (w 0x29b42fb8b7d0762 0x1a641ef422d8aba 0xe24006822d0507 0x74c2288033055e)) (q (w 0xa140d781e510ca 0x1fd409c8502801b 0x28ac3b44139894a 0x31e409c883c83cb) (w 0x4e6019826b03a6 0x27ac43289f707d1 0x4e442f84510f2e 0x20f2006c00d0f66)))))) (q (q (q (q (q (w 0x4e442f800d188e 0xd447d400d83a6 0x22e45458db918ae 0x235c3d941398aba) (w 0x8c0e984510272 0x3ac155400d801a 0x27a401941d384f6 0x25a116c3a70046)) (q (w 0x2fcc20d882f16fe 0x8c116886513ee 0x1dcc3d983a70c8a 0x207c3cb80cd08d6) (w 0x73a116c83d001a 0xda41ab819f151e 0x27bc35286131ca2 0x18e42238445013a))) (q (q (w 0x11c41d38645086e 0x2db441780b70f2e 0xcc006881f045a 0x25e45b881d4857b) (w 0xa1404e8865061e 0xd40e442c181fe 0x754104802c8393 0x9e413d81c903a2)) (q (w 0x8c54c82a9055a 0x2dc01986430582 0xc3c4bc402d801a 0x5fc5b881ce8413) (w 0x9ac43282090572 0xb445c8023013a 0x2dc3d980ff057a 0x8b45b6882f0066)))) (q (q (q (w 0xca016c00d103e 0x2db4417809d90e2 0xb4006881f045a 0x18f44ff82aa805b) (w 0x1ecc12880b708e2 0x129c621885f074e 0xca104c00d103e 0x2d72116c7b3194a)) (q (w 0x8b4417833b0d8a 0x334232803d0e5a 0x129c1d387350412 0xf6006881f005a) (w 0x3344dd891d10c9 0x9ac016800d103e 0x826019803d0046 0x153c3b785250bed))) (q (q (w 0x365c0f284250296 0xcc42f81c901fe 0x18e421b8b6d105e 0xc3c2388445088e) (w 0x26ec432803d0046 0xb42538c430412 0xf40ed800d103e 0xcc157802d094e)) (q (w 0x19b2016c00d103e 0x19e443284cd05ce 0x2dc2ae85670b66 0x159a01ec02d001a) (w 0xf432241c98c1a 0x3440f802d08ce 0x110c251846e805b 0x2dc0168c06807b))))) (q (q (q (q (w 0x16ec336400d801a 0x76e1938db6805b 0x344a0f2c1730375 0x14f40f7420987ae) (w 0x157401982af05b6 0x20420f7c6450c8e 0x17dc3fd40c98192 0x28cc603422d83c2)) (q (w 0x2fdc14b86868573 0xa5e32e84f5088a 0xd1215eca491021 0xf0a160c32d185a) (w 0x306415f42c58022 0xb6e18a87b0858f 0x19142c2860d16f1 0xd6417e835501e6))) (q (q (w 0x3b450b40f38e8e 0x2b9a079c73501e6 0xe9c01982af0bbe 0xabc0798bdf01e6) (w 0x3ce39a83a70066 0x159c337860d0d49 0x11c414a82a117ee 0xb9e2ae864b0c8a)) (q (w 0xc6e2f78b5d0635 0xcce31e8465110d 0xda623b82a1180d 0x1a9418e83330d0d) (w 0xda423280c503e6 0x18d431e84450636 0x2ad452f81a505ce 0x5432586450aba)))) (q (q (q (w 0x2d741b441a581e6 0x6941c284450c96 0xb9c2c2431b81e6 0x69402e831b0aba) (w 0xa841e440f381e6 0x214422281e108e2 0x12ac1c2805d16ba 0x310c05c87350aba)) (q (w 0x6963fa864b06d2 0xa8414a82110791 0xb02108c64b08e2 0x119406282670112) (w 0x3a3c1ff82110c7a 0x69437c8ab50776 0xd9c54787f5001a 0x1574255864b06d2))) (q (q (w 0x2e41d387350066 0x22601180f31886 0x1fec5fb81eb1709 0xabc17e8e3504f6) (w 0x1f3a062c55d0066 0xcec0628d1f070a 0x11f4494846316ba 0xcc15785430aba)) (q (w 0x13dc2788c43074e 0x5c54040c589f2 0x316062864481e7 0x159c231829317ed) (w 0x1574338867917a2 0x8464388828834b 0x19140d280c50d49 0x7cc14981a2834b))))))) (q (q (q (q (q (q (w 0x18345bc8bcf0c1e 0x68e0ab855d0be2 0x13340d18be1058d 0x3364322800d0a02) (w 0x224062864b034a 0x6c07940898046 0xf547358de0818b 0x29241ca40f38aba)) (q (w 0x68e26087a10f46 0x2240d188ad05dd 0xcc1088023074e 0x22401183a70346) (w 0x8467368828834b 0x32410884db091d 0xe9c04481a3034a 0x176442a41a38046))) (q (q (w 0x193c01982af07aa 0x1fd41d3808905de 0x68e01181a3001a 0x301a0d2c4b10939) (w 0x46a108c17b00de 0xf8c3fd4267929e 0x9ec2258bf711ce 0xcd410882fd19f2)) (q (w 0xcc15780390172 0xa562ae8bef074e 0xf8c33181eb0ff5 0x378413d83b517ee) (w 0xabc1cc855d05fa 0x8b42eb42a18066 0x5ec1088567076a 0x2fbc14a84950542)))) (q (q (q (w 0x157435283990072 0x19141d38033055e 0xe60d180230112 0xabc00082870d2d) (w 0xcb457a80f71182 0x1764425881903e2 0xcc0448be11cda 0x195444c422d801a)) (q (w 0x8b446f8836850f 0xcc19686450d36 0x99a116c039001a 0xd435d80a501ea) (w 0x7a437b823d0a5a 0xe045368c0716de 0x266c0d2817b141e 0x2f842ec86970a0a))) (q (q (w 0x2e4196822d0f4a 0x15740d18033055e 0x191401c869b001a 0xe601183a70112) (w 0x2f3c0ac817b1335 0x14143228be10c1a 0x4ec4d8875c8347 0x185c296803501ea)) (q (w 0x159c60386bb0c2a 0x15744cd817b0422 0x1e943c0850512b2 0x19141d38c430346) (w 0x336462582be8277 0x68e09d800d0066 0x68c5f085d91ad1 0x4ee019800d0276))))) (q (q (q (q (w 0xca0d1c5d905c5 0x4ec177800d101a 0xe466c80890046 0x69415e8820834b) (w 0x310c66c813b05de 0xe601180890072 0x22600681a30065 0xcc15783cd03dd)) (q (w 0xafc044869f0aba 0x297434f82d907be 0x22601c84a90046 0xe6209dc55d0571) (w 0x4ec1498bf707c6 0x4c07983b5089e 0xabc2ae82d91c6a 0xa7434440f38066))) (q (q (w 0x4ee4a685cf09f6 0x1a142fa865d0db9 0x19d46ff41a395ba 0xa4c14e81a309e6) (w 0x4ec1b78c0717a2 0x4c00580f30ed6 0x157401982af1c6a 0xd12005c2d916ae)) (q (w 0xcb404280a50ec6 0x1304490838900f6 0x161411b813b0ed6 0x347c6a883fb0ff6) (w 0x2c1ea8ab50aba 0xb6401c84a90c86 0x3ce0118033055e 0x136c41480730eb5)))) (q (q (q (w 0x14b401a80a505d6 0x3cc0bd8c0706b6 0x13046a8823707f6 0x347c3fd85851242) (w 0x190c00583d5156a 0x8c01982af05b2 0x2e01c84a90aba 0x1fa41cc83f107a9)) (q (w 0x191c34d85490a6e 0xabc25480890016 0x2e01c80230066 0x1e9403a81b51021) (w 0xe425280230272 0x21c43d2400b8016 0x129c01984a31042 0x305a039c0390016))) (q (q (w 0x36e40b98de705da 0xb642ae815703ca 0x20dc3c0802300e6 0x22601c800b094e) (w 0x1e9412888ef0019 0x2c253802305b2 0x3ce04480330072 0x22e409cc55d1259)) (q (w 0x2c01180f300e6 0x1a9445c40738072 0x129c03980890bf6 0x3ce011800b0072) (w 0x129c07988ad0f49 0xafc04480390016 0x7245f0400b80e6 0x22e4005855d02e6)))))) (q (q (q (q (q (w 0x5c16240738046 0xc2c5811a8113 0x3fc15780010ade 0x438886d30066) (w 0x3a743d48033055e 0x3fc04e83731d32 0x20b2001c00b0066 0x20a4413800d05c6)) (q (w 0x1e8c5f08e6d0bb2 0xe401984a90006 0x2072001c00b0a56 0x27603a82e3036a) (w 0x32079c1b51031 0x2f842ec8033013a 0xa0c079409d8016 0x1d401c84a3013a))) (q (q (w 0x27600580031cda 0x17643d882e30019 0x2c0198be10506 0xe400184a3013a) (w 0x1e8400584df13be 0xe400184a3013a 0x1ab2006c0730007 0x12a2039c8d101f6)) (q (w 0x1a942ae813918ae 0xb64005852b0072 0x3400180231172 0x2e4bf88188007) (w 0xe0018a410065 0x3627a84fd0189 0x5fc1e0821b1905 0xc3c06040338ade)))) (q (q (q (w 0x27616c80228073 0x31622581090931 0x8aa079c4210fbd 0x6344504139864e) (w 0xc2c1a282bb048a 0x1ea43ce81110f36 0x1e9c34c87ad01ea 0x191209dc7b10006)) (q (w 0x4ee332813b0922 0x63622485271c55 0x198a0d1c42f0e9d 0x2ff438741a585e2) (w 0x136c52487b08393 0x7a63c6829e83cb 0x25a0f7cafb0c11 0xdb452142118d7a))) (q (q (w 0x8b627287b08457 0x288a11ec4df0f41 0x37450584df096a 0x36456342678f52) (w 0xa4e4ac8bc08507 0xd0c1a2817911a1 0x6dc63f812882f3 0x6ac08f8bc903d6)) (q (w 0xcbc397814911a2 0x1c4437f8179064a 0x3a7456b86f10e1a 0xeec32087a90f3a) (w 0x101408fc7a707ce 0xcf41b883810706 0x110c22885290222 0x1e8400487a2852b))))) (q (q (q (q (w 0xa864268092853b 0x2ddc011830d1105 0x1f438742b9819a 0x1941d786b7015a) (w 0xd6c1cf8b8f00da 0x1ea43ce82b91652 0xdc403f84cd0eda 0x8f4269838708f2)) (q (w 0x2427286e080fb 0xc3d7807d0f46 0x8f6186837c80fb 0x1661a180590615) (w 0xd6c5988c7f073d 0x3a043d98b2916d6 0x1e7417f82db1606 0x104c29883710f52))) (q (q (w 0x99c3d083870702 0xc03e8535081a 0x8f401182b900b2 0x1db43ce8479070e) (w 0x14d420682670f42 0x93c370405980fa 0x1e7413380590f46 0x1f429a840d0a62)) (q (w 0x5e202cc0030f5e 0x3a74386851b0d1e 0x93e00486e080fb 0x3745058b9f0a69) (w 0x1a43d9426789be 0x2da40bc42b98f52 0x1e6c39783250f66 0x12445bb805d0572)))) (q (q (q (w 0x14d4266846f1652 0x19043b687a9072e 0x3a741b880590f4e 0x110c3ce823d0046) (w 0x93c3d182670f42 0x47c3cd42b986b6 0x3a043d9838300d2 0x46c06680f51652)) (q (w 0x1ea41ad82b9023a 0x1e8c02c8a6106e2 0x1e843d8824f0a0a 0x6fc0c7411f84ce) (w 0x2da4034807d0dae 0x2e3c03287b30a12 0x1e7474e811f073e 0xdc402c87a70f52))) (q (q (w 0xa546ad407d849e 0xc9418580f50e5e 0x2c840bc81170f66 0x270426987a10e1a) (w 0x19041b887a90f3a 0x93c3d180590f4e 0x14cc206853119ae 0x47e032806d00fa)) (q (w 0x3342298b290f41 0x47c1cf811d06b6 0x1e8c03e8531099a 0x1eaa03ec371049e) (w 0x104c45586e50246 0x14d41848b13081a 0x1f40df84e512fe 0x1ea41b880590f4e)))))))) (q (q (q (q (q (q (q (w 0x16603e8b650f3a 0x1f633282db1509 0x1c3a08fc2db11d1 0x10a40f1412386da) (w 0x170c5ae8bd0831f 0x9a46ad82d0837f 0x2f5c1a18325051a 0xc4f3879b0222)) (q (w 0x3343d8830f0762 0x31e2518443018e 0xc3c0638d2b0f41 0x1e6a063c7b10f66) (w 0x143c1d78bbd0256 0x1e8426e85310a12 0x78e01187a90f3a 0x78c262850516c9))) (q (q (w 0x1ecc00183c50762 0xc4c1828d2683c7 0x93e26e864f11d2 0xc9418582d51589) (w 0x13742988509049e 0x8c0f184a30f42 0x1ec43ce87b3018e 0x31e1e280030f4e)) (q (w 0xc9455884ad0f35 0x1e8c18a8bd90686 0x28845b241e38046 0x13fa063c7b1018e) (w 0x24e43d142b98a16 0xb0618788b0857b 0xb1617d8527067d 0x1ec403ec07d0f65)))) (q (q (q (w 0x110c162845a858f 0x1e6c01c8022858b 0xb14087811117b2 0xb1c3d080c70f66) (w 0x254401142c58f62 0xaf40f187a0858f 0x78e18a894b019a 0x128c03ec07d0f41)) (q (w 0x78e3d881e3058a 0x93a15ec1110e29 0x1e743d9830b1182 0x279415e80030f4e) (w 0x78c0f887b109ba 0x14a419f424f8f42 0x48a162c4b9057b 0xb1422d8c5b0212))) (q (q (w 0x93c5b68c63018e 0x9ec01140c783c6 0x45c061811a8247 0x78e15c83ae8187) (w 0x14c2127c4d10a61 0x31c116c22d1442 0xb16501802284f7 0xd120f7c5e303dd)) (q (w 0x11c40a42d99cfa 0x164c4d142e390a6 0x36c3c742e786ee 0x3dc01086b485d7) (w 0x45c08e813701f6 0xba40ef40218362 0x8451e8343048a 0x8618a81331932))))) (q (q (q (q (w 0x8a09bc16b0045 0xaa4011416b854a 0xa96435802283bf 0x8a154c2d50045) (w 0xab401142ab8556 0x3be14280ee855b 0x8a075c0eb0045 0x5c401140ed81da)) (q (w 0xb4e169802282e3 0xc8213bc2770045 0xa6401142d5850a 0x9e613c80228533) (w 0x8a174c31d0045 0x5dc011417382e6 0x5ee0bd802282ef 0x5f216fc28505bd))) (q (q (w 0xc7c011417d850a 0xc4e45c802285db 0x8a18dc9cf0045 0xa144f2431d9222) (w 0xc866c58022863f 0x8a19dc9dd0045 0x2a240114369946a 0xdce497802286d7)) (q (w 0x8a1c1caa10045 0x2a640114385952e 0xe265918022870f 0x8a1cccab10045) (w 0x250c01143a795ce 0xf261428b868787 0x8a1e6c28519fd 0x1c7401143d39b62)))) (q (q (q (w 0xf5e65c802287ab 0x2fca1eec76b0045 0xa145d043df850a 0xfa64a9802287c7) (w 0x8a1f8ce950045 0x1a3401143ff95fe 0x10161428e908803 0x8a204c7350045)) (q (w 0xa9c01144178956 0x10861428c68854f 0x8a212cbd50045 0xa1413a44318b12) (w 0xa161c7802284eb 0x8a1c7c8fd0045 0x6ec0114437977a 0x74e0e980228377))) (q (q (w 0x8a01dc03b0045 0xa5c011415782ae 0x8e1998022852f 0xcce40d80031025) (w 0xe8221cc3f51131 0x8221f6c3ed0c92 0x8263278a8319f6 0x113608681070e71)) (q (w 0x26a2227c573036d 0x119c322445380e2 0x118660e8a8c88ab 0x2b0a231c24511dd) (w 0x2e6c455806d06be 0x9ac2c78ad50662 0x176c34b85090a1e 0x163c2318ceb049a)))))) (q (q (q (q (q (w 0x358a1afc32d0bb6 0x18143d582e115f6 0x29e455b8d6119f6 0x208a231c64f03da) (w 0xa7a232c33309b6 0x15a223bc4a10886 0xc1405e447d870e 0x16dc53889d6817b)) (q (w 0x11fe0678926860b 0x122e23f880311fd 0x204a246c4ed12c5 0x123e40782e7025a) (w 0x207441d87f91059 0xe5626d83948923 0x32fc17d833516b9 0x145224ac4430942))) (q (q (w 0x1ad2255c6f30e42 0x3440748597193a 0x3a603a811d01be 0x19ac5d183d10b7d) (w 0x1b9439b84ad861e 0x3a40b18935165e 0x342c40740e98c9e 0x106c2ed8c3e82c7)) (q (w 0x4962cf81248963 0x22225ac6290cd1 0x2242044c447088a 0x5dc2b6444580b6) (w 0x36c14844b98b8e 0x19f472c83728977 0x13162728860897f 0x144c08181011395)))) (q (q (q (w 0x35841e8879d0f52 0x29ba268c64f0cd6 0x35841e8879d0202 0x1b82080c64f0cd6) (w 0x4b43cd44d3872a 0x158c3aa44d584e6 0x1ea416d866b1ac2 0xcbc32786650f3a)) (q (w 0x134c53c85130652 0x10fc18a810089e3 0x13c434783770902 0x40626982f509a6) (w 0x1e9c269830f09a9 0x17ec26984d10202 0xa861508342887f 0xc545c886ad0f66))) (q (q (w 0x134c404879d0f52 0xa4c25e833e8903 0x87c31842939782 0xbd451e8b130236) (w 0x33c23884cd0612 0x2acc3d8879d0f52 0x45c2508443019a 0xc262918a8701ea)) (q (w 0x1ecc1f9828111d1 0x134c3ce87a90f5a 0x1eca140c3090f46 0xb6c1408481087e) (w 0xa0618487a3008e 0x1e9402384790459 0xa4c5e3422d8502 0xc26284824e8527))))) (q (q (q (q (w 0x1e8a15ec5270579 0x2d92149c22d0526 0x194429a80e507d6 0x1e7416d84e50cd6) (w 0x39633282810f4a 0x10fe116879d0479 0x164282833d0f35 0x1ea42cc890b00d2)) (q (w 0x162c2828b1e88e3 0x1643cd811b067a 0x12063ce87a900d2 0x170c14bc2971bc9) (w 0x3943d88bc10526 0x1ecc23887ad087e 0x1e9411687a30886 0x12c0a842938502))) (q (q (w 0x33c2408115020a 0xa5474080cd01b2 0x1e8c22180690f36 0x1ea43d98293045a) (w 0x1ec43ce82810f4a 0x7d40f9415181ca 0x5e434380930cbe 0x69c0d087a706e6)) (q (w 0x20c386870f00be 0x1724056840d0726 0xaf40828533085a 0x1b44a780650a0a) (w 0xcf4088811700c2 0x3a040a8811d1d3a 0x1643cd829515ae 0x11c43d6829300d2)))) (q (q (q (w 0x1db43d4843f0f66 0x8b43d184430f3a 0xa043d280e50f62 0x42474081c880bf) (w 0x24dc24d8529021e 0x17c3d784a30886 0x14a4740829e81cb 0x1ebc25184430a4e)) (q (w 0x4ec24c410f80be 0x128c22180e5021e 0x1ec2072c05f0f5e 0xb6c26687b311d2) (w 0x17c3d7876d012e 0x14740f4409781ca 0x128c22180970a42 0x1ebc07280c70f4a))) (q (q (w 0xcbc2be409780be 0x26c3498e130a26 0x25c3d1879d14b2 0xc3d385db0c9e) (w 0xe72072c05f0f5e 0x2241bb846f06b6 0x52c2058429129e 0x1e9c1e785510a9a)) (q (w 0x129c04b87a30006 0x43e02f87af0d3e 0xb6c07287ad16b2 0x1eca072c7b30cca) (w 0x52c59f874f1546 0x13e408785510f5a 0x1e9c07285030d36 0x17c3d784a70006))))))) (q (q (q (q (q (q (w 0x2b844ce87ac81cb 0x9ec3d180030f4e 0x28843d9805f0f5e 0x39607287a5012e) (w 0x1eca087c69918c9 0x1ebc00187a71716 0x1e8c072850500be 0x101c30c413b812e)) (q (w 0x170c6328e8107fa 0x4ec3d6869901ca 0x1e9209dc05f0f5e 0x1ebc09d827b12ba) (w 0x2e2c3d6415180be 0x1e940a8869f0f66 0x394282813b04f6 0xc3d380970f46))) (q (q (w 0x9da02fc05f0f5e 0x1345a08ce903fe 0x18a4192830b065a 0x1a5c15b817f0446) (w 0x16343748b2714b2 0x1e9204bc5db0f52 0x1ebc45d84a51216 0xc9452c8625012e)) (q (w 0x176c34b830b0222 0x17c3d083950f46 0x1360268ce8812f 0xdcc0f981770639) (w 0xd02072c2a90706 0x4ee1268605040a 0x399a04bca91012d 0x25e04b85fb0ade)))) (q (q (q (w 0x54602f89c10f41 0x31e62380c70f49 0x16cc12581a30c31 0xda418f8ba31c06) (w 0x17642f287a50d3e 0x29e4185832904f6 0x17b443687af0c9e 0x1e8c2608101072a)) (q (w 0x17c3d0879d0f52 0x1ea4701811e8203 0x1ec402f87a10f3a 0x47c2758cc4823f) (w 0xca419787b10c9e 0x29e42f2805f0f42 0x187a08fc7b110da 0x127c02e8c0917ca))) (q (q (w 0x1764291811105a2 0x1a5434883250616 0x2eb467b86350c9a 0x170c0a887a50d3a) (w 0x1eb42b78101023e 0xb6c078405d812e 0x25e3d8805f0f42 0x1e8202ec05d0f65)) (q (w 0x472078c05f1a16 0xcbc6a741018b16 0x9a41a785cc823f 0x38c16f830d051a) (w 0x17c3d0829d04e6 0x11620a8c7a70006 0x178466e848501c2 0x21cc56a86550092))))) (q (q (q (q (w 0x228c48d89190d2e 0x1e743d4811f0616 0x1e6c3d9805f0f42 0x1eb435c87b302a2) (w 0x12602e87a70006 0x230c13a823307e1 0x1574475869d1926 0x47c13387a4823f)) (q (w 0x37945e8803f06de 0x17c3d0876d0b86 0x12602e87a70092 0x342c43682730615) (w 0x1ec43d9805f0f42 0x12602e87a70092 0x1763d9830b156d 0x9ca08fc5d90f62))) (q (q (w 0x1e8408f815193d6 0x1ec208fc7b100be 0x54602f87a102a2 0x25aa0bcc9630f65) (w 0xd6c0d0c7ad0d72 0x5e42d98565050a 0x160c1b8815113d6 0x1374001855d023e)) (q (w 0x47e02f87a10f62 0x7ec2de859919d5 0xf1437889cd0e62 0x15942b3803f06de) (w 0x106c4cf41518b66 0x14ac257899a82f3 0x170c2b28de5007e 0x14240a881790f5a)))) (q (q (q (w 0x17c3d4879d0cca 0x47c2ae80030f5e 0x1db402485050a1e 0x6820a8c7b30bb2) (w 0x11740738273050a 0xdc42b2835b09be 0xc0a8855d0b06 0x1e6a0d0c05f0f42)) (q (w 0x7cc3478785056a 0x19740c6817904d2 0x170c19f87ad027e 0x6842d985d10b9e) (w 0x16141c0817f0f66 0x1db408f81510b06 0xc3d7855d0092 0xcfc4d5813e823f))) (q (q (w 0x10e209fc55d0b9e 0x1ec42ad84631506 0x1243ce87a9027e 0x1eb435c85b308f2) (w 0x1ecc001805f0f42 0x82209fc17f0f36 0x5462ad84630bc6 0x173c0f9895f067d)) (q (w 0x5e62ae876d0ba2 0x12ac1fa840f0c05 0x1ec4541832302a2 0x4fc139878502f2) (w 0x1e743d487ad0d72 0x1e8400184790092 0xdc42c2811f00be 0x16cc2ae85830702)))))) (q (q (q (q (q (w 0x1ec405f87b2827f 0x1e842d9813f0b86 0x18474940bf80be 0x1ae41cd839f083e) (w 0x28dc11782370f5a 0x161468f80030352 0x9ca09fc58306e2 0xfc6ed813f140a)) (q (w 0x159c1ad852d02c2 0x17c3d080bf0aca 0xf8c57240bf8aba 0xd6c0b089fc827f) (w 0x54607185650ace 0x5442d9820f0c05 0x1e743d480e3096e 0x1eb435c805f0f42))) (q (q (w 0x12407887b1027e 0x1e94001855d08f2 0x3c605f85d9023e 0xcc3d686b90275) (w 0x193407d88f5175e 0xc2c42a8b750c52 0x1ecc198855d0f52 0x47c3d280030f36)) (q (w 0x3c413980bf0bb2 0x2fc2ec805c8067 0xcc3d880f104e6 0x1b9464d897e8067) (w 0x17c3d0879d0f52 0x1741268cea80bb 0x143c3d385db0b1e 0x180c0fd86da80bb)))) (q (q (q (w 0x145c20a87210c12 0x11e43ce87a91132 0x12da05fc5db0b1e 0x17c3d0804901ba) (w 0x12402e80bf01e3 0x180a02ec0330f4e 0x103c1ad8559128a 0x12402e85af1636)) (q (w 0xcc3d385db0b1e 0x298c362838a80bb 0x176c04d40bf894a 0x32f42d5411f8f4e) (w 0x163c20d813b83de 0x4ea09fc7a70bb6 0x3c444c413b8bb6 0x1ea409d83eb082a))) (q (q (w 0x1e9c2c784790f3a 0xcc08f805d027e 0x12bc3bb405d8092 0x31e08780c681e3) (w 0x193408fc9750d0d 0x3c4185413f8d26 0x1ebc2c9813f064a 0x3c6295805f0f4e)) (q (w 0x17c2578059092d 0x141431a852b0f5e 0x47c3d387af0b26 0x12428280f10d1e) (w 0x1eb42e18033018e 0x18bc14d403380ba 0x259202cc0e7180a 0xcc3d280dd15de))))) (q (q (q (q (w 0x1743d680490a0a 0xce04b805f0f42 0x12657d821d0b55 0x1e82019c0330f65) (w 0xcc3d1805f03ca 0x17652583948067 0x25e00183bb017d 0x1f205fca490729)) (q (w 0x10c45f407d80be 0x1ea406e8117023a 0xcfc1f3805f0f42 0x1f43d884fb09e6) (w 0x2ada03ec033099a 0xc3437e40c78bce 0x234208fc0e701e3 0x4fe3d480931392))) (q (q (w 0x76410181210261 0x1c3421e8627027e 0x11741ae86f50d86 0x2dec3d485d50876) (w 0x1f43d28033099a 0x1e743d9805f0f42 0x76409081328263 0x5460498342827f)) (q (w 0x1c343618131027e 0x10f421d835d0dea 0x1e743d485d508ba 0x1e9401984cd16f6) (w 0x17c3d087b300fa 0xce02f87a101ba 0x17e22e83c71445 0xaaa03ec9550555)))) (q (q (q (w 0x167c0334131819a 0x4fe27d88b280cf 0x36520bcc5251471 0x1ab20d0c7890006) (w 0x86c0a141a381ee 0x69e2e4861e8287 0x136c023812d103d 0x11c19683908393)) (q (w 0x7241d183771a96 0x1e403b88048393 0x8fc12880a10066 0x72e0e582c88143) (w 0x7b404d832f199d 0x269c2ed808f1522 0x339401941d98c9e 0x7a61e9803283cb))) (q (q (w 0x3ee07b80fb0d51 0x1f4a0f7c4e51209 0x136c3ad41fb89be 0x370416541ff8eb2) (w 0xc6c1628177089a 0x27fc154877f04ee 0xaa45ee882904a2 0x20a43f881fe8407)) (q (w 0x5cc0e68dbf1c32 0x5fc0c382b30066 0x11945ff82e90efe 0x7fe40786410006) (w 0x1a642b386330d05 0x313c5ee42098b86 0x12fa107c1af055e 0x82408780290846))))))))) (q (q (q (q (q (q (q (q (w 0x6bc107877f0b86 0x20a42c88426843b 0x8b619680031046 0x81c4618b5f11c9) (w 0x83c10e8423097e 0x1dfc2e1810f0052 0x83e00181af0d32 0x242440786ab0625)) (q (w 0x83e34c820f0066 0x38c64f8723021d 0x1a641b489bb101e 0x83e10787d519b6) (w 0xf2210ec04b0209 0xc1048461040e 0x81e0d782ff0d32 0x203a119c0db0522))) (q (q (w 0x15b426684670dfa 0x8cc0b085c3021e 0x1a64322820701b6 0x119c2544207835e) (w 0x43c2e1856d0c8a 0x43e34c81af041e 0x43c107c1611225 0x208c10383690faa)) (q (w 0x4ba087c6990006 0x45c74e806d158e 0x5cc019412f823a 0xc34119c10f040f) (w 0x220400e8ca2849b 0x8cc12684ba84cf 0x11546d6423382c2 0x1a6413382330d32)))) (q (q (q (w 0x2914119c10f0066 0x203c43b8312849b 0xcc66d87d50d32 0x43e1268233021e) (w 0xcc08789571051 0x8cc10180328467 0x61c116882e8407 0xcc08780031046)) (q (w 0xc4c101c2030faa 0xb1c08382fc845b 0x5cc15642338732 0xdba126c203013a) (w 0x15a41b5864b08d6 0x5cc1ea8385129a 0x936101809d049a 0x99e04e83870acd))) (q (q (w 0x192a134cdc10465 0x23d40ff856d08d6 0x208c2ed88550c52 0x5cc133809d0006) (w 0x20bc116824d0cf6 0x7fe08788290406 0x65413480310395 0x99c14c81ff0faa)) (q (w 0x19ec176837302e6 0x1dfc04e822d049a 0x2582018c203021e 0x72e06d8173938a) (w 0x1d6c0e5825d18f5 0x36c17f877f1456 0x1dfc0e5820d05ae 0x72c52087d48397))))) (q (q (q (q (w 0xc4101810f1052 0x290464487d48397 0x32120ffc8210d36 0x1f5429584510952) (w 0x1fac001882306be 0x1744124420d904a 0x36c3bf8172845b 0x20943f5835f0faa)) (q (w 0xc411882f0062 0x5ce101810f1052 0x17440b78ddd0459 0x1f540e58c8502e6) (w 0x1fac001882306be 0xc4106880f104a 0x43c4148203105e 0xc6101803103fe))) (q (q (w 0x1d6a087c41f1429 0x22a417f814b121e 0x155a0b9c69d09f2 0x19746e68b530852) (w 0x72e018869d1102 0x187c02c85f306e5 0xa42118347047e 0xbfc34e85c30efe)) (q (w 0x5520e5c80f0396 0x197459980cd0e76 0x13e448488810066 0xf5a0aac69d0396) (w 0x52c06e838d0dfa 0xa426682ff0efe 0x72e0aa84f9101e 0x5ce48481730065)))) (q (q (q (w 0x746df8c9316a5 0x197c0b9814b071a 0x5540e588810cba 0xe320aac69d0efe) (w 0x14b421841738296 0x23422081f3014e 0x5cc02c838d1c52 0x18cc27d8b5f0efe)) (q (w 0x2b94014801d0846 0xd2c407869d151a 0x2d3a00ec5c302aa 0xebc15080bd15f6) (w 0x193c20c83090e1a 0x1660ea80328053 0x712053c2ff1509 0x5840b540bd92de))) (q (q (w 0x5ae2cd800882ab 0x5ce2ed83771459 0x33b20e2c1d10065 0x3ca0e5c5290a4e) (w 0xfd438b40f39572 0x7441441d190aa 0x7fe1e583ac83ab 0xd0c175821f0ef5)) (q (w 0x47408b83470086 0x208a101c0db061a 0x1664422420d8006 0x1a7409f422d8b1e) (w 0x1f540238ac0827f 0x16cc18a8d608493 0xbf462c8b790e56 0x1e5c1a98b3106b2)))))) (q (q (q (q (q (w 0xbfc098424d86a6 0x1cac126860a8263 0xd6444e82fc84cf 0x369a134c72b049a) (w 0xe541f242759732 0xa061ca82e284f7 0x632133c01904cd 0x14a4628418d8cc2)) (q (w 0xa56088844c8527 0x72a14cc3a308c9 0xec425e41cb8a46 0x5e60a581788537) (w 0x152a14ec44b0561 0x2e420b42a18b46 0x12611080488173 0x3692110c5a30609))) (q (q (w 0x19fc25f42b18c9e 0x97612e8032856b 0xca12fc25f0065 0x4dc019416d82da) (w 0xade16b8032826f 0xca131c2630065 0x95c019425984b2 0x1e603c803284af)) (q (w 0xca03bc0770065 0xb4c019417182e2 0x6560ca8032857b 0xca0cbc1970065) (w 0x67c01941998332 0x6760ce8032833f 0xca0b7c16f0065 0x704019417582ea)))) (q (q (q (w 0x66e0cd80328383 0xca04ec09d0065 0x73c01941cd839a 0x6a60d781a88067) (w 0x5f20d5c1af0355 0x6bc16e417d835e 0x1ee0d7807a839f 0x6be26689630e59)) (q (w 0x1ca2169c0ef0bfd 0x5842b442d7936a 0xb6e12683591226 0xcf42828b650395) (w 0xd5c1aa82db0e7e 0xcf216dc2690766 0x176411c81a910ea 0xd642c385830e5a))) (q (q (w 0x6a61ab835504d2 0x6a60d482db0e89 0x342c16dc2070ad1 0xb761348359049a) (w 0x16cc12683a905b5 0xd6416e87290c1e 0xb7613483bf0772 0xcf416982d70e7d)) (q (w 0xb6c16e87470396 0x9a412683590352 0x6a61d9835706aa 0x161a169cd0b04d1) (w 0x70432342d7833a 0x33408042dd900a 0x13842f284750e22 0x245c1058153099a))))) (q (q (q (q (w 0x1d1c3968beb040e 0x293439c82dd0d3e 0x9a439283490382 0x6841ab8161049a) (w 0x5641d983b9077e 0xb6a080c2fd100a 0x318a0a9c359049a 0xb4c394824d01de)) (q (w 0x1cb415882a081df 0xa4410083d104da 0xc3c16089e3051a 0x68606d826907f2) (w 0x1cfa016c4e10059 0x1a7c0d08e8b06d2 0xb6c001874505fa 0x7060d08359049a))) (q (q (w 0x10dc39f87950e59 0x11e425487470342 0x54a0e0c1c108a2 0xc3a28e8b0342) (w 0xc740d5810082a7 0x198c0d282c903d6 0xd5c1df863f174a 0x1cfc13b82a9182a)) (q (w 0xd640e0872902a6 0x201400182690cca 0x31040d441018342 0x1ce40a9c359049a) (w 0xbd413441018202 0x4c41a141a594fe 0xb4415e83251666 0xd5c0ac815b0432)))) (q (q (q (w 0x1cfc13b8523093e 0x852098c1a1034a 0x1ca410c82bd02ba 0x4c4543837106aa) (w 0x47408d80f50a46 0x68413481a50e7e 0x2bec04c41318202 0x93403a82da8133)) (q (w 0x4c609881a106b2 0x14d41f5810301ad 0x40206bc531062a 0x40e0a987390166) (w 0xf1c0adc07505e5 0x1d141bb87070742 0x40c2cf807504e6 0x9341ac81a105b6))) (q (q (w 0x57608081530e72 0x5641ab81af08e9 0x3345e885b30ad2 0x1cfc7458ca50e8a) (w 0x40c39482db02ba 0xd640d081530e72 0xca081c269049a 0x2f3a0a9c25f02de)) (q (w 0x29c470b41598b8e 0x97403c80aa8343 0x1bec10140818102 0x5720d2c0db061a) (w 0x38e41678a270336 0x214c0d2415d856e 0x37401041a9900e 0x9640f94021909e))))))) (q (q (q (q (q (q (w 0x13ac01041af84be 0x148c40740219006 0x17141b3856c8383 0x86622187868407) (w 0x15a416d81610545 0x33540668b04849b 0x81c1d189a50c1e 0xec4101829b0b8a)) (q (w 0x13dc1b38219076a 0x217212ec59f0b26 0x210c023855d049a 0x16642cf825d1052) (w 0x13dc1b382190b26 0x8ec5858444849b 0x1f8416b81651312 0x81c430830f0b5a))) (q (q (w 0x15a42ce85cf02c2 0xa6c2ae885b0aca 0x86441583b50762 0x129c12684f706ce) (w 0x21840668d368477 0x183c3198cd5175a 0x80c2e28161040e 0x8b42cb885b0407)) (q (w 0xec4126823b108a 0x129c27b8367076a 0x1d946708a528477 0x6aa126c84506ee) (w 0x1c140db425d810e 0x364067886884d3 0x111c1ab8041023a 0x8ec228877308ea)))) (q (q (q (w 0x1d41bb88030f22 0xd9c10c882b108a 0x13dc04184a709ee 0x22b443040838856) (w 0x17142e7885b0547 0x20aa041c4a70106 0x234c430424d849a 0x216c48782ff027e)) (q (w 0x8ec0418765049a 0x129c27b83670432 0xed41d882028107 0x20c25384f706ce) (w 0x29f42c58acc8107 0x14441d7871101f2 0xf14401884f0a26 0x218c2ed8a511716))) (q (q (w 0x21141bb808310b6 0x13dc1b382191056 0x261a041c4a70476 0x15c052876504a6) (w 0xec416b898900a6 0x59202bc85b0aba 0x16b43f080570dee 0xb6c2e7821710c2)) (q (w 0x20ac1d8860f11d6 0xa6c27b82190aba 0xd9c2538083076a 0x5846c382a280af) (w 0x15c03a8251037a 0xa6c42d855d0476 0x15e25383b50106 0xa62041c0b3091d))))) (q (q (q (q (w 0x2ce23c83df008e 0x20da09fc2ff0559 0x98c02c416592ee 0x85e5dc8bd68407) (w 0x8ee2ae81750911 0x9365df8b430121 0x402129c2270781 0xcea14ccdfd17d2)) (q (w 0x85a151c0ed0ef2 0x14c5eb42178886 0xac600184431776 0x2e0c16582350355) (w 0x7ca085c27f0216 0x58410442d3832a 0xa34147883b05fe 0x396a104c26b13d2))) (q (q (w 0xa362ed85971c6e 0x2462ed845f0121 0x502147c2070785 0x36446b64141860e) (w 0x297a123c247169a 0x370415242d7833a 0x1e040b8813706c6 0xc741c18372854b)) (q (w 0xb763c082a506c6 0xa9416e80ed0675 0x20f2152c4790192 0x163c60580f50122) (w 0x20c41bb8bdd106e 0x2e22048c2a50006 0x8c40e642a580ee 0x1e410142c98592)))) (q (q (q (w 0x31e19780c685bb 0x247a048c2b70121 0x388424f42df87f6 0x3c00a826685c7) (w 0x7cc09b805884cf 0x30a2028c19700a2 0xb7c171413781ea 0x6660cc8dc685c7)) (q (w 0x4400b801b0261 0x3242098c4fb09e6 0x6bc2b28c591926 0x22a444082f10c66) (w 0x99e2e1866504ce 0x3162175c5210ff9 0xfc0be42f19af6 0x5f6103856c807f))) (q (q (w 0x40a028c0510399 0x4600d80170022 0x56200bc08b04b9 0x44c1c7401b82de) (w 0xeba045c2bd0336 0x1b2c39941139af2 0x139406b415982ce 0x3a9c33981a281af)) (q (w 0x59e06e81171612 0x12b20d1c5a10595 0x9408b415982b2 0x1f2012c2af0002) (w 0x15b42b3835b0c76 0x24ea12ec5b300fb 0xc54179c9f506b6 0xbfc12e42f589d6)))))) (q (q (q (q (q (w 0xc160ce848284bb 0x2afa012c0250dbd 0xc1e3028603047e 0x19a184c3db1899) (w 0x8dc0d540678312 0xef45db8a82846f 0xc4e1c288bc8617 0x216213cc279137d)) (q (w 0x2ce407d81150d92 0x15602a823681f7 0x435a853b1ac9 0x2d40d24237855e) (w 0xc7603884c88637 0x1e603b807905f9 0xca17ec4f50021 0x54081431f840e))) (q (q (w 0x340a007c019001e 0x25243564015833e 0x77c0b88b0c8033 0xaf413b803b0642) (w 0xa2459941718116 0x233c3ef419f80ea 0xc8e00080d68513 0x2ca219dc6730031)) (q (w 0x2494618433f96ba 0x348c17081fd0446 0x25dc24988f9068a 0x88e599859f04a2) (w 0x2d2170c4df103d 0xd062d485a510aa 0x17941ba86250da1 0x9f416943499ade)))) (q (q (q (w 0xb4e16582cf03ea 0xd2e28785e50d2d 0x3ba1a7cba90ec9 0xf3457e40ef8212) (w 0x183c30e86330bf2 0x172421682630536 0x2ba42938529069e 0x53473241098a0a)) (q (w 0xa6e007826304be 0x100c1a7c5c30c39 0x1f8419e838b1812 0x63416a868686a7) (w 0x170c19f81530cba 0x10841b2819b00a6 0x14ac530829b06a6 0x3043f0833d0222))) (q (q (w 0x14e4318443061a 0x14c0ce801b1c3d 0x3043f081090222 0x14e0078863061a) (w 0x4261368113068d 0x213c01bc0371215 0x14c42d88631006 0x133426f84e31036)) (q (w 0x54e060881e80a7 0xadc0fd8339061a 0x138c01b418d97ba 0x137c40a87e71032) (w 0xde029818d05c2 0x2ff42028421042d 0x63622184a316da 0x13340298003006e))))) (q (q (q (q (w 0xf2029c4c5006f 0x7bc266800f0422 0x24a01bc03700a6 0x14e007832505a6) (w 0x37040f9827d0595 0x280401b41ef801e 0x316401f8564806f 0xfe2e188810c66)) (q (w 0x632108c5910961 0x1a6401f418d8006 0xcb473b824c807f 0xc009810a842f) (w 0x42e1b081588027 0x20420acc2b70c95 0x93615f818d0fee 0x9b61878c470655))) (q (q (w 0x207c62a81590fa5 0x93440884a504da 0x18cc04a418d831a 0x1a6401f85cb0d02) (w 0x27a01fc30d02ca 0xadc4f387d70222 0xafc01f89e70fae 0x38c26684eb061a)) (q (w 0x12943fa82be807f 0x13340c684eb007e 0x195c3f0403f806e 0x5d454a8032812b) (w 0xbdc64181011c8a 0x206a019c19d0aba 0x20e42758c55012a 0x4204ac03f006e)))) (q (q (q (w 0x1a740c7843305d6 0x218404a8862813f 0xdc41c8523013e 0x99a04ac4cd007e) (w 0x206c27588610d3a 0x20e450080950942 0x256266803f006e 0x388c2a78dc91c0d)) (q (w 0x279c3f08111066a 0x20e429180db061a 0x25442d84cd006e 0x25343c44165807e) (w 0xcf40ba86390892 0x21c530829d0202 0xd0c19281470cb2 0x1f8408888390296))) (q (q (w 0x3824641410193ce 0x674019855d04fe 0x279c3f081110202 0x28ac4308765061a) (w 0x594250881b09d6 0x20e429180db061a 0xfc04a885b006e 0x65416740339402)) (q (w 0x95c6dd403783de 0x25652d881e807f 0x110c61b823b0205 0x147429084768203) (w 0x5d61b081c282cb 0x63618680c110c5 0x11e408280b10265 0x10c03688030066)))))))) (q (q (q (q (q (q (w 0x36c1868117023a 0x15416840b1831a 0x156530833d0c7a 0xdca099c00f03e5) (w 0x3c1dc418d801e 0x70e0078dc0831f 0xfc20f9c00f1c3d 0x3c53d424d801e)) (q (w 0x99e007898c84af 0x1102118c00f0461 0x3c15a426d801e 0x39600780e484ff) (w 0x6ba14cc00f0531 0x3c02841af801e 0x3e00782c880a3 0x128427c8165013d))) (q (q (w 0x196c006829e813f 0x51a14dc44305f6 0x47c005429d80aa 0x47c0788810823f) (w 0x23041d740f181b6 0x3c208fc32d0256 0x2c425284a30066 0xa7e019897e81e3)) (q (w 0x2a14ec1110539 0x271414d400b9cde 0xadc3ef42b581b6 0x104c206811f0c96) (w 0x212c15a88190a6a 0x3c414f885f0ffe 0x2c426180330162 0x95a08fc52b01e2)))) (q (q (q (w 0x95e62d80c50456 0x1af40628293031d 0x8ac2398b6d001a 0xa6c07a8119019a) (w 0x36005844300ea 0x3ba0c7c99517ad 0x8ac297850518b6 0x63c07a8119019a)) (q (w 0x2e005841b00ea 0x1ffc00180e91085 0x2c42e885f1096 0x2c4019811f001a) (w 0x163c10b400b81e2 0x1fd43eb8831107a 0x2c001864b056e 0x20da006c0b101e2))) (q (q (w 0x3c4058800d0fea 0x23dc3f2400d8016 0xafc32582b71332 0xcc078800b001a) (w 0x236c40f400b8162 0x59427b8010801b 0x280400540e98a42 0x3be47b82be8017)) (q (w 0x1642b688850ec1 0x78412f85c702de 0x7340d6805881e3 0x212447b8846823f) (w 0x30435a827482cb 0x45c08e80f700da 0x9ac339886510a6 0x95a07bc0db0582))))) (q (q (q (q (w 0x14c44588505019a 0x407b87e3061e 0x3de00184a302ca 0xadc07b80ef1079) (w 0x311c2518a4d19b2 0x304522884681df 0x3de001884911ee 0x2caa0a9c87702a5)) (q (w 0x14d4460834b0256 0x20744328853065a 0x327c18782af0002 0x3de07b815305fe) (w 0x2f7415b80010635 0x4ae23c80ef01ee 0x3c40e18111006d 0xde00187e3056e))) (q (q (w 0xdc18788e90019 0x3607780f70256 0xafa01bcc470411 0x1f5c15b8bdd11b6) (w 0x3440880e7006e 0x365008c4701de 0xde41886570fb1 0x2c05880330019)) (q (w 0xb0c00b81468017 0x144c38f84ee801b 0xddc5c5807f0966 0xe54427880315c2) (w 0xf7c422822d1056 0x218c005882b10c2 0xc3c0848930802f 0x213c40184ed09b2)))) (q (q (q (w 0x29e2019c85b002e 0x5c01985e10a26 0x2c415886310b6 0xce38681d6802f) (w 0x176c2ba862d111d 0xf7c422822d06ee 0x20ac42d886310c2 0x5c335407f8016)) (q (w 0x5e431807f0c9e 0x2c612181810afd 0x5e00b831900fd 0x104202bc05705f1) (w 0x474036858b14fa 0x36c60584e301f2 0x162c756811c80ff 0x2fac2858d07075e))) (q (q (w 0x4742c58b1e81cf 0x302c07c80db0a1a 0x213c401886301df 0x286a078c00b1056) (w 0xebc0618a7d00da 0x193c1058d6f09c2 0x3c6078883881ef 0x295c2fc81a70a3d)) (q (w 0x10bc0bc826315de 0x4743b280610296 0x1c6c27c80db08a6 0xf7c00b80f10d3a) (w 0x2804005882b10c2 0xa44100810a802f 0x3c618789e31196 0xd0c35a878f0125)))))) (q (q (q (q (q (w 0x213c40180db08fe 0x26a40368065061e 0x218c00b800b1056 0x4260ce81f2802f) (w 0x2192040c0810265 0x20b442e884715c2 0x2374417410b8006 0x51e2c78d668257)) (q (w 0x3ba0a9c8310fae 0x191a0b2c7ff1096 0x25dc048416f856e 0x4ac4164091861a) (w 0x2d94267885c8257 0x4ac00b80030a1a 0x233c432412b8016 0xc2095c12b10be))) (q (q (w 0x59400b800b121a 0x59600b800b0062 0x215c42f807f12fd 0x2c01881651016) (w 0x2443eb407f802e 0x2c01888370b5a 0x4ac03fc07f002e 0x18b42ee8c268123)) (q (w 0x3e407e8415187e 0x16b460580331262 0x163c2ed88330fde 0x2e2c289851106ee) (w 0x208415f80031062 0x1fc0488837107a 0x1d7a019c0170016 0x2c1bf407f856e)))) (q (q (q (w 0x27ea048c0db061a 0x3f407c830d0d5a 0x21f43ed87e51816 0x246048800101b6) (w 0x2c04888b51051 0xafc25381628123 0x5c295800b0062 0x25dc0ac80168257)) (q (w 0x5ba095c30d0256 0x14ac15f89770d36 0x204a0b1c017061a 0x207a0b2c00300fe) (w 0x5942c7817300fe 0xc344bb805d056e 0x4ae0b1812b002e 0x2ccc02e807f1031))) (q (q (w 0x36c048812b1052 0xce01980170016 0x562018c0311059 0xb436f407f8952) (w 0x37c06886af01ce 0x21f43398b9903b6 0x1f4a016c30f04d6 0x333c52c407f80fe)) (q (w 0xdf2048c64f09ce 0x5c018830f0fd6 0x4ae2d680d18016 0x20f41bb802d132d) (w 0xb6000884910ae 0x1f5c3ed800101dd 0x56609587e501a2 0x3de286824f01ed))))) (q (q (q (w 0x78a073c8af01cd 0x257400b41639d5a 0x5bc0ac812b0fa6 0x174068412b802e) (w 0x30f43ec405d8256 0x4ae00b80d10006 0xe43ed80f70fad 0x1a6434f8dfb0002)) (q (w 0x5c068803300ba 0xb43f240398256 0x17ec001803913ee 0xcc00b805d0d3e) (w 0x201c077402d81a2 0x17434c82bf10a6 0xe600b80d10066 0x1ad431b801f02b9))) (q (q (w 0x3d407c80530596 0x2e4427083250186 0x14341058983049e 0xc3f9883f1062) (w 0x4dc08b401f856e 0x3be28688788187 0x4cc0b6803500b1 0x6540ae8475035e)) (q (w 0xb3c31b863d04fa 0x33407780f50596 0x260c26683250186 0x7c18782b70416) (w 0xcc34f802d0072 0x7e068801700ba 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491011),(1,2040039),(3,16644776003),(4,6980034645),(5,14429388853),(6,4665503911648129457602633107906601),(7,57128534202866953104949288),(8,14631420108),(9,9187446923794593243177),(10,1040455773166034984),(11,16643981365),(12,222655534260230),(13,132506654711848),(14,1139543211977130070),(15,7858884998530152701992),(16,9150152582840517009493),(17,8744716073670656098356),(18,32038674289827343088582676),(19,477434892520013879),(20,38388006936217795735076881),(22,100063611625512),(23,62871669742819887916654734),(24,136903559970902),(25,16107110453),(27,8486470664931112648758),(28,572025330450473000),(29,9298118361792853803060),(30,1121517267924459716),(31,6457081081462711713832),(34,3911007015290383204374),(35,139102516093015),(36,572014334193311791),(38,262464748901864310168371920935),(39,855785096552194183),(40,56221839806623085169639464),(41,1000311169082473475808432742440),(42,569519521387219274612482367529),(43,1013427027905249400),(46,140745541853224),(47,3911124121526823665684),(49,5838807047),(51,544992182982221831),(52,69826102698039),(53,335877),(55,119860593467525),(57,32038969464755219717087250),(59,79723788034088),(60,1080944184649654312),(61,75325540171817),(62,8707709969686982205492),(63,75263897376242562132000808),(64,62871005592470442862485544),(65,7896161296495799885879),(68,117112150016204),(69,968374534258720808),(71,572025879736934462),(72,1416267480067650669642932407658787813928058924),(73,1819524075560099884),(74,1135023662786420829),(75,136904298946775),(76,2576168110887181696817338991837200),(77,8523726907),(78,136901613223976),(79,1139543211977138389),(80,5030433766649328198130347639971889),(81,7674566190327542120583),(83,103912372674645),(84,8302007728900404772999),(88,62126098341929),(89,1139477233024032821),(90,7181353014),(91,11073994836),(92,8855455086004157857844),(93,572025879736934455),(94,170161456459297296288763959029941179629612),(95,712789),(96,8523317303),(98,122060287959187),(99,69827377815599),(100,1139533865390080096),(101,1134976933408022583),(104,8053768245),(106,21104030014092484674631916113218715694),(107,8389402690),(114,9335173999871111905332),(115,2535563673064743702489902348386310),(116,1013432526336352469),(117,117107988783156),(118,117107988668468),(120,37783433372961037906935828),(121,1135039059707691062),(125,257511477476758796391613128725),(128,8523395679382884466728),(129,9798992004),(130,25994340335139282386731012),(132,8892371075658784358440),(133,9298280541412586913889),(135,62129655578641),(137,279806488733480985624857493553),(143,69520023849412203543560232),(145,12013690932),(146,38387859362265205253267497),(150,127002116546615),(151,4685950429613470965780),(152,1139534415615680718),(153,12483674284),(154,5839020054),(156,1751958533391704108),(157,4685981958661636489263),(158,8228184702363708260488),(159,828752501322260532),(160,68723436593172),(161,8191174111830220062767),(163,572019281995948087),(167,9482747966750479745108),(168,1819524075560075308),(169,69521499588911158178611287),(170,846777896961212453),(171,132506654711860),(173,391859352170438697),(174,619045283134129908060538306600),(175,88859811125191751070040070),(177,2150175605558739445819580080103430),(179,508965037713932343),(180,1315079681447600132),(181,544997683157966889),(184,76170259695040667379466280),(186,57180309553157),(187,11611185204),(189,11074052148),(190,129755525840936),(197,4685941425712012869679),(198,139100905914420),(200,3763527634444456624148),(201,10847144912193109417990),(202,100617059360808),(203,96218475716648),(204,1085494518957334568),(205,100616522227752),(207,57178161807401),(208,2150079035051746160541279254118404),(209,828762948696719420),(210,7114080309),(212,16912449589),(213,1035923583015108649),(216,1819516378978680887),(217,5838905364),(218,696328),(219,11953958580309222031364),(221,8006846298077017702452),(223,9335137995815453892814),(224,1013432525932642388),(225,12819292332),(226,828753601908244520),(227,7969961829217642086441),(228,1139528361589792823),(229,122609976574048),(230,828759099600830504),(231,136351858475049),(232,2576168110887034289502884068704300),(233,959370085729984564),(234,1139534415145074774),(236,314474553079791146386464628802),(238,131948576833633),(239,828760198978109492),(242,130857387352104),(243,4685941425713019543593),(244,103366374359080),(246,4612235519711716900941),(247,828762948428464278),(248,6510256205),(251,3691151367),(253,954863183070994486),(255,4575283467173465800748),(257,8892159396029125427240),(259,11073388584),(262,136903559790678),(263,90716621955113),(264,572019281996029993),(266,66525151658025),(268,1013430876867567812),(270,25994524856640257776566276),(272,309519165997400627436425879556),(273,299615645572473150691170467846),(274,968389382498730167),(276,30240126828564),(277,972895731307413637),(278,136354877808745),(280,12819341489),(281,9187559517083812266036),(283,1824004582020268036),(285,127007888285736),(286,5771903029),(291,14905446623357677412390),(292,1139528365683712054),(293,8388976657),(294,9445872508950931685428),(297,274854729018971232707811794950),(300,132503030849576),(302,6051022999119355945012),(305,132503030603816),(306,1116993323036344440),(307,968382234062151812),(308,15053011584692426702852),(310,132503634845841),(313,15503646772),(315,12282388532),(316,1017933926738911284),(317,68177841807427),(319,76473450416678704055296052),(320,68177841971287),(321,1787965339640979477),(322,72846562344937013403631668),(323,2576170584953502769928000296812610),(324,1080963974516449334),(325,37783433377478385121165357),(326,21104009731681974328596775695320186921),(327,828762946682650664),(329,118761685901447),(330,100615448461398),(331,76473450484245343655075892),(332,4381532852987742645645539711942776),(334,69521425950588290358050857),(336,4132561606655657492524),(337,9187446939737511731252),(338,6493974569610130808872),(339,1139508573870653492),(340,136901614297140),(341,846774597487591476),(342,846777896022474804),(344,9187451444438664134793),(347,136901614297128),(348,6510272591),(350,101717106917416),(351,138555176222816),(354,1121499673590276148),(355,1121500773102043188),(363,127006882062376),(364,4685981958661099618352),(365,124257967702056),(366,8892159396029125402664),(367,9445818463005751959728),(369,5192893616968319584908098972024982),(371,572023680042459191),(372,139100906020916),(374,139100905906228),(375,138552828133500),(376,1153060609002537124),(377,738659064540209212),(378,11006877781),(381,972895731106570390),(382,1139532216055480524),(386,127005874364456),(387,396184641297983610593089519720),(388,1135039063399112893),(389,1017903684128563285),(393,7822266265148872368180),(395,572025875709927444),(398,277318517883936931957121892361),(399,792724803009544232),(400,828762946817654836),(401,12214837345),(408,69826370822199),(409,116556286443604),(413,27179630647),(414,999917328870719671),(416,8523702358),(420,4686017986908496977961),(423,1139543212849496240),(433,1008906931979452512),(434,999917328870793351),(436,140754199961652),(439,116561924366468),(449,828762948495392820),(451,1022418281489924148),(452,77380587498732847335899188),(455,828762947891413044),(456,117661972283513),(458,8322211925),(465,1139537163924217958),(466,68727664525357),(467,8117540287063797047348),(470,4575283464424686731308),(471,15053020595190753755202),(475,7584096333),(478,68725584339012),(494,139103388934196),(500,633901773380059437864664465460),(502,572025879132758024),(505,69826572378191),(507,69827176570927),(511,101167351103496),(512,117110337478708),(516,990910679572701236),(530,959367887646138420),(538,116560446799913),(539,136903694671924),(546,896320791733747847),(551,802218696985807408369542168580),(557,1121518367436087446),(561,314474553079809162984198832194),(573,100615448461438),(574,882806693041438772),(579,722988418814235551456429137924),(580,124259109470341),(581,1788065399561707561),(582,69827377856589),(584,9297717512285738139702),(586,1139534415213011094),(602,68726724984883),(604,132504305901620),(611,13221855373),(613,130300651741281),(621,16979255381),(639,6510329935),(652,4649047937567345532983),(655,1117016417612955768),(662,14228693133),(669,1824004582758588422),(672,14831984737),(681,66527634972742),(682,163857),(687,76170591758970140204089492),(688,319495),(689,892973),(703,62125628530726),(709,218257487446025),(728,108308875436111),(750,162182394429446),(756,2150173131189781296628164591108116),(757,13503584177088541343790),(764,131407076245678),(768,9150598491986426708088),(804,69827377619015),(811,123709488275639),(812,1013423728363749521),(813,120411020517526),(825,450567),(852,1751936540138848260),(858,1823994134176776196),(859,1842008532686258180),(862,122609976647877),(863,1040401339421220919),(867,3350811),(869,3252517),(871,3350821),(874,1139535514053419196),(876,3350823),(879,1783483730447679532),(881,1819512527466643500),(885,126452293902441),(897,3318085),(899,56630687858729),(902,14942340130748496445506),(904,14610298737421724516418),(907,33854018585804027250196524),(908,1040443),(909,1139547059529613432),(934,12684615735),(947,1134986279256858705),(957,2150098844208105591415719610859524),(964,1117012568181407864),(965,2535563672762512274618840083185730),(967,3557138452),(970,572010484829167671),(994,508963938873499696),(1024,508967238012370989),(1026,1116972980930379896),(1035,2150170654704944627616123445100548),(1050,8191322758102626467848),(1066,69827176546359),(1068,88255421988844984502124548),(1079,55617339782618253926080599),(1080,5838921769),(1086,5838921748),(1092,3911007014740023222278),(1093,1040401338749927479),(1094,8389492795),(1099,1067469668241768532),(1101,4464621033075656753200),(1107,94569006997636),(1109,262470492037476332793191841836),(1110,8389533737),(1111,8389402701),(1115,1080933736537448515),(1127,8389533793),(1128,222108462850094),(1129,8388943889),(1131,696361),(1132,47833453879334),(1136,69826572116009),(1140,69827377725500),(1143,8523276336),(1146,69822679760934),(1155,4685968447862754230310),(1157,7584096350),(1159,4026867729),(1161,56628540153892),(1178,8523210793),(1183,8389402704),(1196,132506655056079),(1201,69827377856604),(1203,3691372566),(1208,69822679752751),(1210,1548350),(1211,7583793193),(1212,1450044),(1215,7584096348),(1217,8389115957),(1220,117661570228358),(1221,477432143741042764),(1225,62128917102633),(1232,72542264363739312596639814),(1234,1135033558257049705),(1235,68727664943149),(1243,1035927977974374454),(1244,47834460635191),(1245,139104932864213),(1246,8388976681),(1250,1237012),(1258,67707520536675951590867080),(1261,1080990361252012126),(1267,32989040254996),(1269,68725986992181),(1272,79173293711441),(1273,819724408326905897),(1275,1157562001888608368),(1277,1819524076030214204),(1279,1548336),(1280,434217),(1283,990909030103941253),(1284,1220630),(1299,1126024165952250003),(1300,69827377766487),(1304,16912982191),(1310,1024048),(1315,1135007167494660150),(1327,15503769766),(1328,15436669071),(1331,9150553435095270719608),(1337,100061397295158),(1340,69827377872990),(1342,1842020080779714564),(1345,68726725238869),(1352,572025879736934494),(1365,8191183131675536392342),(1367,14228299911),(1369,9335065929974743187604),(1371,69827377872958),(1372,138550679412790),(1373,138553900974141),(1376,1139528367697477686),(1380,1139540462862303411),(1385,572024230469156911),(1386,4161200147),(1387,8523620443),(1388,69825498669141),(1389,391851654649405462),(1391,1139534415213011077),(1392,572019281996030039),(1394,1139543211977179324),(1396,1117015317564457080),(1397,222655533981702),(1400,62128917225549),(1402,335894),(1403,16912310332),(1405,69827176046639),(1408,1220616),(1417,8389361709),(1420,5704589317),(1423,14610393321811267534914),(1427,8523595835),(1428,990910129817288852),(1430,69827176439887),(1431,8523849787),(1433,335892),(1435,3691323399),(1440,968378385771675814),(1446,1819512527466668073),(1447,8523218991),(1454,119861063303365),(1455,1153060609002537147),(1460,122408425186410819356295234),(1462,1121517267924459668),(1477,572019281996005463),(1481,436899747228983351),(1483,468430992672677956),(1492,6510329873),(1493,828762947890700311),(1495,1139548160853287132),(1503,572019281996005438),(1508,4026744837),(1511,15839584420),(1512,15839584452),(1513,50583239294995),(1515,972895731307823254),(1518,139104932995256),(1521,3837206520499544596488),(1525,68725987041367),(1526,5839020087),(1528,5704802357),(1531,137454457340082),(1532,6979870728),(1536,8523849813),(1540,126457864577158),(1541,434198),(1549,4169459613796068098093),(1552,69822679760918),(1557,1139548160517439581),(1559,8120721449),(1564,131956831363177),(1573,69827377741879),(1574,1135039063399170237),(1578,8523849783),(1580,139104396001444),(1581,1121518367436087431),(1587,118207634505854),(1589,180241),(1590,47833252274185),(1591,8389484597),(1593,572025878663061559),(1610,1139534415213011092),(1614,468430988847120391),(1622,495453140528414807),(1631,1139534415213011140),(1636,1040455223477985427),(1639,2576128491667288936085707345477676),(1643,6510329933),(1652,262460819745340580137078677510),(1668,13503521126143398363185),(1680,4685981958661636628528),(1686,309519165997544756919495245870),(1688,122105344938054601393897476),(1692,116561924366485),(1697,69825498636343),(1700,572008833883758630),(1712,69827377856572),(1715,4685981958661636546615),(1719,572024229798355023),(1744,727940178971584252433408524311),(1755,8389115963),(1762,418881500093194260),(1765,572010484829167636),(1778,139104396042404),(1793,2535563671855448907461402672087084),(1794,9445818464105330507949),(1806,1139543211977179300),(1811,69826572509201),(1812,8892267504412428337297),(1820,1022421581367271574),(1833,368681),(1837,4685981960860659482665),(1838,1080963974248079414),(1844,4685950429614880497685),(1861,56630687752233),(1870,794701),(1871,32039855025576994484535337),(1874,34156065519223753128034359),(1875,1819516378978639918),(1876,11953958580309893677126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2610896 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x14e35a80530685 0x166187811d00da 0x3f402c80df00a5 0x20cc60580f501f2) (w 0x17434f801f0fde 0xb415b80d10066 0x7e01c830f002e 0x7c03f80e301e1)) (q (w 0x17434f85fb0016 0x5c01682af0066 0x572005c0390c9e 0xb2c71c86370912) (w 0x260c19280b7056e 0x27dc01689eb103e 0x2c34f883d0bf6 0x7e00b803300ba))) (q (q (w 0x2dc16e8c6b0ed1 0x11ec00f403993d6 0x17ec4fb883d0072 0x1a7c01682b70016) (w 0x7e019801700ba 0x155403082030ed1 0x58c4f580b7023a 0x3f4073853109c2)) (q (w 0x215c5f5801f01f2 0x2c4fb880b107a 0x17434f802d056e 0x34401985fb002e) (w 0x29f4134400b9402 0x7e0fc8c1a802f 0xb65d485051069 0xce3ff884b0349)))) (q (q (q (w 0x69201cc8b70349 0x2f8c56940539016 0xe8c42340598486 0x3324291810080bb) (w 0x418287f280ff 0x215442b40c3834a 0x3462d485a5016a 0x85407a837117ad)) (q (w 0x32fc066835b0232 0x37e03a84a1192a 0x30c2cc8251033d 0x2efa071c00b01a2) (w 0xfdc2078415050e 0x39e2cc813b065e 0x474032806d0ef5 0x2c2cc803881df))) (q (q (w 0x1342bb403981c6 0xdec0db404d8aea 0x34401c805281c7 0x14e05981a88073) (w 0xe2078cc6d17f1 0x5a01cc0db0366 0xe40194017822a 0x181420781128067)) (q (w 0x99c24a40398c06 0xb207bccbf15be 0x8741cf402d883a 0x1fcc11e40fd8236) (w 0x45606880c28227 0x64203fc4a100fd 0x16c084411981b6 0x79416b85ef1312))))) (q (q (q (q (w 0x17400d81190fc6 0xcc059800b08f2 0x297a00dc00b022a 0x6e410a817f06e2) (w 0x37945e8816106b6 0x16e03a859f0b86 0x44c005801b0066 0x6e00580530352)) (q (w 0x14e6178c6f0349 0x30a016c0710059 0x6c029801b18de 0x17641a7401b8016) (w 0x7f4180802480a7 0x9ac0c5822913ce 0x9600583410b26 0x682024c049169d))) (q (q (w 0x3bc082830104de 0x1e3c08b80250682 0x12408e806d00ca 0x2c9a038c00b0b26) (w 0x110c24c8ce90a0a 0x2fc43f587e70af2 0x1c41a68351000e 0x1e3c07a80650092)) (q (w 0x164c3208117023a 0x6c012800b0682 0x1ad42c580e2800f 0x164c37186df0e06) (w 0x1e06d8006804b 0x202c00388570349 0x9243f14007800e 0xddc2a981a48093)))) (q (q (q (w 0x1940db40718016 0x1b2436686a90e06 0x1d0c18b85ea80cb 0x50411386d919d2) (w 0x3c465685791b42 0xd445f6827b026a 0x154c03883ab000a 0xcc2fd800706ee)) (q (w 0x2ccc005801b0b26 0x13fc386400581b6 0x1e74e8ad716d2 0x892005c959037d) (w 0x13f417e401b85be 0x45c021811c8067 0x1c60e18b408087 0x2d2059c2fb0065))) (q (q (w 0xa0441240c38502 0x60c197890681b7 0x204a071c5950bce 0x212201bc823006e) (w 0x1413c40ef979e 0xb6c5ae813301e3 0x15740ab89590332 0x32c4324109800a)) (q (w 0x41436684868197 0x2bc0358e53000e 0x5c403a8b330236 0x1f8c13989a5108e) (w 0x219442988070196 0x56a065c005105a 0x21bc15e870719ae 0x350c024850d134a)))))) (q (q (q (q (q (w 0x9cc002847900ba 0x11e42288d430092 0x32e43280050196 0x25c40228ad500e5) (w 0xcb41a1831111de 0x11444328491008b 0x1ce0658853100e 0x11e4173888b00b9)) (q (w 0x32e4328073065a 0xd0c08b819b1755 0xa3c17f80cd0076 0x12415e803b83d2) (w 0x1403984790196 0x46c01580168227 0x1d43838b3306ee 0x1744d28113002f))) (q (q (w 0x11e4065804904e6 0x14403845100e6 0x1ce23682aa8057 0x48c0e9867717ed) (w 0x1403986868197 0x18cc31d874d00e7 0x44e2e1817d18b2 0x14a08ac005040e)) (q (w 0xdc41cd85750816 0x1bac35e8c67093e 0x63412c811501de 0x15641ad836d00e6) (w 0x31640be86330c76 0x110c10385c30212 0xd040224053800a 0xabc000804701df)))) (q (q (q (w 0x32e00280ca822b 0x2f3c06580150171 0x110c1038c390aba 0x1c0c7534015800a) (w 0x1f141f782451d52 0x242c25983b71d4a 0x4228897f0836 0x2e642f8857055e)) (q (w 0x2984753814b0285 0x155424e80190ed2 0x148c0668c6703ee 0x325456f84a100fe) (w 0x215c42f80b9107a 0x541578001022a 0xe0a00ac02b00a6 0x6600282bd04ce))) (q (q (w 0x9640cb8077063d 0x2f2407e4053800a 0x1c44363858b0242 0xca474e8ad7075e) (w 0x14c08180ad0686 0x26dc0168753172e 0x43ec87e50fae 0x1cc17f818d0032)) (q (w 0x18ec2ac835b06da 0x42462c817d0c66 0x81c023809f0b86 0x40a00cc0050886) (w 0x22c147842501d6 0xb60028277057a 0x91400388d113f5 0x420d853305b2))))) (q (q (q (q (w 0x2a408140538fbe 0x128465f80eb06ce 0x14c3eb8c9515be 0x14e00287e50886) (w 0x30c00c802d1cba 0x11200ac02b002a 0x11c41780470fd6 0x5400cc0db0056)) (q (w 0xd0c5d5811680e7 0xbfc0c680cd032a 0x12415e81e9051e 0x14015801500e6) (w 0x170c14b800a802b 0x131c4ea400b800a 0x302403d81ab045e 0xcf414e8055088a))) (q (q (w 0x444221836d0d7a 0x1413b80710386 0xb8c3388a2680e7 0x7ac11785590252) (w 0x29840d585790292 0x14a41b2840b06e2 0x13d40198535044a 0x5fc0398b29099a)) (q (w 0x110c15381c300e2 0x4442e1859f04ee 0x11a41494077800a 0x3ac07681030066) (w 0xd04092407f800a 0x2bd2045cc2f008e 0x167c6178b3301f6 0x22c4248187000a)))) (q (q (q (w 0x16c29580768117 0x5459980cd0056 0x394c468815080ef 0x1e49a8c2f000e) (w 0x5402d808b0186 0x1dc42440ad8056 0x16c04580ad0fca 0x1a03bc0150056)) (q (w 0x205a045c59f03ba 0x242c4bf804b07de 0x1ac74e8b3315ea 0x774045885f1326) (w 0x542cf8c2f00ee 0x1de61780448097 0x1ac72987190049 0x1144599811b015e))) (q (q (w 0x20c441e8c2f00ea 0x20c4071809f00b6 0x34404f805b107a 0xac02380150096) (w 0x11c068807680b7 0x25da03bc0150056 0x20dc05780250606 0x46c49a806b1062)) (q (w 0x394c13980f71666 0x30bc03a845100a6 0x34403b80050b3e 0xac02380150096) (w 0x37c41e405380b6 0x54015804b00a6 0x36c00380148097 0x11c025882f0096))))))) (q (q (q (q (q (q (w 0x12c00c40538056 0x33c03382228033 0x17412887eb1666 0x75400c804904e6) (w 0x12c06d80531042 0x140158047002a 0x1404e864a802b 0x441f0803c8033)) (q (w 0xac417d86bd027a 0x8fc07a865b08b6 0xd1415d840b0ece 0x640c38443038e) (w 0xafc00188470946 0x2194196801510c2 0xa8c00982988057 0xac3f182770552))) (q (q (w 0x5443084a30032 0x44c42d4013800a 0x62015c005040e 0xac431403d8946) (w 0xae016803d0fc2 0xe22023c0ed0455 0x4ba024c0050a82 0x213c3a68049019a)) (q (w 0xac2fd852b0d4e 0xb4000803d0fc2 0x1400a8013040e 0xae01e801510c6) (w 0x3ac40283670151 0x325456f84a1197e 0x5401e802b1072 0xae00280130886)))) (q (q (q (w 0xb6002820f0559 0x1fc4898ac902a9 0x73c3a68005005a 0x211443185c3055e) (w 0xac00a80130016 0x53412d80a4805b 0x154604807b0356 0x2141128365053a)) (q (w 0x11d427e803315d2 0x299c03980710386 0x110c15582a702f6 0x4c005852b0056) (w 0x5401687e104ee 0x19f400d4049800a 0x1c423a822f0066 0xa9c024818d00e6))) (q (q (w 0x1f8413b811d019a 0x110c2e1800b005a 0x14ac01580750026 0x1f82005c005002a) (w 0x844422827311de 0x218c002885b04a2 0x2e01580150016 0x1f8442d88e110c5)) (q (w 0x2c41c80f7013e 0x2e0158013002a 0x33407a80b316d9 0x110c03a811d15ea) (w 0xac009800b0946 0x96402888048017 0x10940c682e901d6 0x9dc15e81e9051e))))) (q (q (q (q (w 0x350c57087e110b6 0x1f82009c005040e 0x4c42282730d7e 0x81c70e4013800a) (w 0x994555401b800a 0x7a40a58425031a 0x14143f08277057a 0x389c5c58d670eca)) (q (w 0x6c42d8845045a 0x28a015c00509f2 0x1e44028ab30a8a 0x81c0e983890046) (w 0x140a584f90036 0x81c5e788a70e9a 0xb6c13987e10476 0x8e002855d07ba))) (q (q (w 0x229c40280870141 0x81c01180eb068a 0x52c2ae83dd0476 0x1f841968c6b0eca) (w 0x13e400d885b04e6 0x9cc3f080ff000a 0x20ac00988390056 0x1400a88610016)) (q (w 0x2c7a009c01510c6 0x200c427850d0916 0x54005882b10c6 0x25e430f40238026) (w 0xfa45ae84230be6 0x93417f86350cba 0x170c34e8ae5175e 0x2184011883909f2)))) (q (q (q (w 0x25da011c005002a 0x1444302828d040a 0x9cc4228b8b0bb6 0x16741f982511006) (w 0x22241a3402b800a 0x2c42bf8185022e 0x213c01587e101fe 0x944005882b1006)) (q (w 0x54009802310b6 0xea009c01510c6 0x71200ac005013a 0x23641d0817f00c2) (w 0xafc6a188648047 0x2c01880150fc6 0x11ac25c40158026 0x3d41c1832103de))) (q (q (w 0x5421b80750236 0xc46a187e30552 0x1400982bf0016 0x4c15f800b0216) (w 0x2745ee401590ca 0x8d4007402b800a 0x9dc0f48233031a 0x3e002809d040e)) (q (w 0x14345c583771341 0x20da016c50d13b6 0x1004007802d02a6 0xc4001809d0056) (w 0x5400989bb0016 0xba45af402d800a 0x9b43114033800a 0x2ea429987530816)))))) (q (q (q (q (q (w 0x21c43ec403b9d16 0x1f5a01dc50d0076 0xcc01d88311d16 0xc2e1869906d2) (w 0xffa019c0051376 0x2e2c74587df0552 0x276c002850d00ea 0x39201dc0030a1a)) (q (w 0x10941b182c7066e 0x3a2c3eb82770552 0xb4019803b1062 0x26ec00580310006) (w 0xb600280150026 0xac1b489f31091 0xae00280030d32 0x217c2c7841b0045))) (q (q (w 0xac7458207013a 0x1f92011c00506ee 0x1404e8401001e 0x3c4c9885e801f) (w 0xb41bb802b0046 0x4c0058031002a 0x3e04e86468017 0xb44dd800b1079)) (q (w 0x3a005c013002a 0x2c424400f800a 0x2e0098003005a 0x19945e783090ad1) (w 0x4e00282070016 0x26200ac2af0645 0xd141d280291b6e 0x193c1578001065a)))) (q (q (q (w 0x77a011c3410016 0x8a014c12301d6 0xae005864f1ade 0xabc016c0010089) (w 0x8a015c02b1066 0x8e005864f165a 0x8c4188109106d 0x132c5e740238056)) (q (w 0xac01188211046 0x8e002800b040e 0x5641e80150015 0x233c00540238046) (w 0x74c0e581008057 0x2f3c00982db07b6 0xac05d88310aba 0x142fd800b040e))) (q (q (w 0x4c46788208027 0x20f2009c0230016 0x2c0118013119e 0xb9c09688308027) (w 0x4c00a800b18e6 0x52c15281028027 0x1da420483a7098e 0x1422184a10432)) (q (w 0x92c58984cd105e 0xa0c2aa401583ea 0x1b7c373825518d6 0xcb419380150272) (w 0x2bdc1a1823f043e 0x43328315147a 0x56009800b055e 0x94a011c005008d))))) (q (q (q (q (w 0xaec2d2827106f2 0x21546108adb074a 0x3fc32782e7065a 0xce2c985188057) (w 0x17742b184b502bd 0x46c4b38673063a 0x21f418a8a3d019e 0xcc07f82af0002)) (q (w 0x54005802b0a56 0xcec0d840138026 0x4332831515ee 0x4e009800b055e) (w 0x564318c550015 0x1401440138026 0x36dc1f687168053 0x6041598849156e))) (q (q (w 0x2ccc08d80fb030e 0x42cf89bd00ea 0x312a015c005055e 0x193c49a8b2f03a2) (w 0xd0c05b813e8067 0x46c06680fb0566 0xcc2cf80751666 0x1144015856f137a)) (q (w 0x1400582af0002 0xabc0e7800b115a 0x16d424640138026 0x4e00980148057) (w 0x1f5c00080d70015 0x158c15040158026 0x2cbc4748d6109da 0x1f640638ab90067)))) (q (q (q (w 0x1f5433287df0212 0x154201dc7e50016 0x23a426685230296 0x199407986a11572) (w 0x1f54250803b0bf6 0x4c3f2800b002a 0x2ae457d8032802b 0x17ec3278665147a)) (q (w 0x136406a40338016 0x2ae41228b2f11d2 0x1f6c0008665147a 0xcc3ef83f30056) (w 0x4c00a87e50016 0x358427682a0802b 0xcc3f2402b91d2 0xcc45687de8067))) (q (q (w 0x2c00a80130067 0x714118804e802b 0x140cd82bd039a 0x66c4e282cc8077) (w 0x109410380290206 0xaf414780cd04ee 0x19442c4045800a 0xdc082856106f6)) (q (w 0x46c05780d700d6 0x1461780751666 0x114139800b08a2 0xde0028013002a) (w 0x2bac12081931a61 0x2aec1a385dd00d6 0x18c08d801701f2 0x30bc03a86651666)))))))) (q (q (q (q (q (q (q (w 0x2c2288037000a 0x4c00a804504e6 0x54022859f000a 0x109401d8804802b) (w 0x81c15e81e90052 0x5400987e104ee 0xb8c2fc4029800a 0x1c42e382611c0a)) (q (w 0x1413b82730356 0x1c411c8620806f 0x102c01b81e104b6 0x41407a80410a6a) (w 0x1ac57a8765019e 0xc54272890f023a 0x9dc40186650d46 0x20e4221802900ea))) (q (q (w 0x4c3f0882b0cae 0x216c002800b002a 0x34844314037802a 0xa42cb803704a2) (w 0x195c41c8273108a 0x5400987e11056 0x2fac74f4037800a 0xae44278803115e)) (q (w 0x5401b80290016 0x19640938788806f 0x4cc28f814b028a 0x281c03d403b8386) (w 0x23405586010112 0xaac0178213010e 0x38a401d817704c2 0x543f0827700ae)))) (q (q (q (w 0x140a5842f0026 0x1d9408d80f51602 0xa403a800b11a6 0x4e00a80371072) (w 0x2c00988ad10b5 0x40a009c0150052 0x25c0748c5b018a 0x33432d855e802b)) (q (w 0x1d457a811d01ea 0x128c01e84430cca 0x8c00a800b0026 0x4a00ac0130946) (w 0x315441740238032 0x5600a87d50016 0xe1c1b38c4d0acd 0x14005866508fa))) (q (q (w 0x98c4f8893e8053 0x199441e8a31023e 0x129c0dd80030016 0x4c04e82070046) (w 0x2824014402f800a 0x5407f80c1005e 0x8c10381bb05fe 0xa60028013013a)) (q (w 0x1f5c514802f0511 0x2c01184a70052 0x2bd4011c013002a 0x8c019801501fe) (w 0x1d41ff400b8016 0x11400980050552 0x30ac03e400b8016 0x31643198975000a))))) (q (q (q (q (w 0xbcc12e89628027 0x1d3440f4015800a 0xaac36a8d388047 0x31640be863b0046) (w 0x207c62a881d112e 0x1410385fb0016 0xa61a080268047 0x215c013402f8046)) (q (w 0x8e011802f004f 0x17a017c00b03f5 0x14c429a850f01ba 0x1f4c3ed87e5005e) (w 0x2c00080230067 0xde6a1881e8047 0x136c5c987950129 0x39a46e54037806e))) (q (q (w 0xdc3e987db0fca 0x207c40a8068806f 0x2cb4684403b8016 0x91c1728331030e) (w 0xd044778343169a 0x8dc0138741065a 0x401d8b371632 0x2c01b80230bf6)) (q (w 0x9a011c00b0066 0x262a013c03b0052 0x1f6c01785310a1e 0x1f4c3ef87e515e2) (w 0x401b8023004e 0xc4c15640238016 0xa60058434804f 0x274002800b004d)))) (q (q (q (w 0xaaa013c005040e 0x1413b402f800a 0xde00282e88067 0x5ea01dc00502d1) (w 0x14176403d800a 0x11600283208083 0x632023c0050589 0x141c14049800a)) (q (w 0x13e00288588097 0xa12028c00504e5 0x141c74053800a 0x15e002815680ab) (w 0x88202dc0050551 0x1413f405d800a 0x18600282da80bf 0xaf2031c005040d))) (q (q (w 0x140f44065800a 0x1a6002828e80cf 0x2f2002c00501f5 0x19241d2862f04e2) (w 0x79c19688f5018e 0x1ae2ca864f030e 0x1ce078821b0265 0x15c02985f10265)) (q (w 0x1cc45540778016 0x2a0c446801109ce 0x16cc2e283f512c6 0x176402983a51896) (w 0x4005832d156e 0x256432780570aba 0x2044031801280a7 0x2c41e832d0b86)))))) (q (q (q (q (q (w 0x17a46e284568027 0xaec1f7862f000a 0x16540f388f51a92 0x41968013030e) (w 0x8c408883d1066 0x1e2c00a40058016 0x312c42a806307ea 0x2044419800100d6)) (q (w 0x11e4002883b0c9e 0x8c005883d106e 0x193c2b88854800b 0x208417780091372) (w 0x204441e80050192 0x42002c00b0046 0x197c078868707b2 0x25645e88077006e))) (q (q (w 0xe5441d88210b86 0x157400580231022 0x204441980528013 0x20dc00288310012) (w 0x16011800b107a 0x204400280bf1041 0x3a002c0230016 0x2c408869911ae)) (q (w 0x20f405380268013 0x8c40880091076 0x2c40888d70016 0x8c0028839106e) (w 0x4c4211805e800b 0x18c34e801b05e2 0x2194429802c8013 0x3154008c0050012)))) (q (q (q (w 0x2c17a881e8027 0x46008801300c6 0x11e4009c00101dd 0x2c46b881e8037) (w 0x72008c0110036 0x3154177401d8392 0x140058391003a 0x1a7c007401d8022)) (q (w 0xde05f8332804f 0x9c40d80bf1055 0x6d440740278016 0xda029c0750016) (w 0x7401380531d16 0x16002800b0022 0x46002884b0059 0x217a00cc4a50031))) (q (q (w 0x52002c0050022 0x18c00487e309d6 0x1f5c3ef800b0fa6 0xa2004c0050046) (w 0x13a004c009000a 0x4636786b70312 0x1f5200ec0e101a6 0x1f4c0048ac1148e)) (q (w 0x143f280050016 0x8c419802c800b 0x380c696828a8013 0x5d422e83bd081e) (w 0x20aa013c36101c2 0x20c0094029841a 0xbba009c01b0016 0x4c40d871b1802))))) (q (q (q (q (w 0xa2009c01b0016 0xcca016c6410176 0xbbc01680bf028e 0x4c320800f0d36) (w 0x6c00480050016 0xa405d80308013 0x2fc409400f8c82 0x4c001800f1d16)) (q (w 0x6c002800b0012 0x442b81668007 0x2c001881f000a 0x15ac2d8870c8007) (w 0x24c02685590616 0x7b423189a70b66 0x193c04780c71522 0x26c03187db0002))) (q (q (w 0xc3e980050bb6 0x20041d640098016 0x13a426b83970072 0x41421e8bd308b2) (w 0x45c021811d00da 0x26c00480e701ba 0x39743ed80010bb6 0x2c3e980050bf6)) (q (w 0x643f084790fca 0x600180230fae 0x1bc20580f10101 0x160c1b883810736) (w 0x52c01f83070bb2 0x43c1b78753006a 0x16cc1ed835b0a5a 0x1f642ae856700c2)))) (q (q (q (w 0x17ec72e80630002 0x643f0800b000a 0x600180230fae 0x26c72d802700b9) (w 0x1d42ce81bd00b2 0x1632782510bb6 0x2c3e988d70001 0x29cc3ea40018006)) (q (w 0xc00580010fa6 0x16d46678a788003 0x3d40d140038cce 0x19c17f8033022e) (w 0x40328069019a 0x2d400388108013 0x2440f82af08f2 0x26a003c0010016))) (q (q (w 0x9438281b9089e 0x24d4729801102c2 0x33406c80cf005e 0x2d401980751666) (w 0x207c3f382af08f2 0x14440980090b2a 0x32007c00b0002 0x1c43ac804b0296)) (q (w 0xc940e0890f0222 0xbfc02080490686 0x240198007001e 0x2074000805108f2) (w 0x16c5ee40078016 0x440c80071036 0x7fa003c00b103a 0x26c44d8e5b003e))))))) (q (q (q (q (w 0x16441288977126a 0x207c006c5db0012 0x2c40980071036 0x112003c00100a2) (w 0x16c59980cd0222 0x1e0008009000e 0x24d44de83150055 0x24003881f165e)) (q (w 0x1c00488ad0016 0x7c400e83ae800f 0x165403a8b330692 0x235c003400f8012) (w 0x14ec59940078012 0x2c5574011993a 0x11402a804b0356 0x66005881e8027))) (q (q (w 0x1fac05a8ad9001d 0x20ac15780511046 0x4005880f105e 0xbbc0ea80c9000e) (w 0x42007c0070016 0x1b7c37186cb0076 0x2c6400789bd165e 0x20ac4178595126a)) (q (w 0x1fac05a800b101e 0xabc00380511046 0x4a007c0090002 0x402d800900a2) (w 0xa5401e80148023 0x1a7c41084dd0022 0x16c018882f0c8e 0x2c4078829001e)))) (q (q (q (w 0x5a007c0070002 0x14440985950fce 0x4007800b1036 0x4e00780bf0012) (w 0x53c34f8a291021 0x2c40c80190c8e 0x4009805b001e 0x32007c00f017e)) (q (w 0x208c415882f000a 0x2c40780b50fd6 0x1c0008051055e 0x32002c009001e) (w 0x24007859103b2 0x1f9c409881b103e 0x4028800b102a 0x2440014007800a))) (q (q (w 0xd141978329134e 0xe5412885db0c9e 0x5ac422884f1006 0x40288005000e) (w 0x5ac0108009001e 0x240028007072a 0x27fc0234003801e 0x4408681070206)) (w 0x4001800904a2 0x1e 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h32 h36 h44 h58 h59 h64 h76 h78 h79 h96 h100 h114 h116 h122 h123 h127 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u32 (R u14 (R u12 Z789 12) 14) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2610896 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4096,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1083 21),(R u101 Z1995 101),Z2869⟩,⟨Z285,(R u121 Z1280 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3205 u122 122)⟩,⟨Z528,(R u32 Z1501 32),(R Z2379 u78 78),Z3635⟩,⟨Z941,Z1808,Z2639,Z4000⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4124,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1133 21),Z2035,(R Z2910 u116 116)⟩,⟨Z400,Z1328,Z2250,(R (R Z3312 u96 96) u127 127)⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z1547 u78 78) u96 96),Z2413,Z3752⟩,⟨Z979,(R (R (R u36 Z1843 36) u44 44) u164 164),Z2700,Z4023⟩⟩,⟨⟨⟨Z88,Z4149,Z88,Z88⟩,(R u32 Z1187 32),(R u57 Z2080 57),Z3052⟩,⟨(R u65 Z443 65),Z1372,(R u101 Z2313 101),Z3445⟩,⟨(R u79 Z771 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2475,Z3824⟩,⟨Z1017,(R u101 Z1901 101),(R Z2778 u50 50),Z4043⟩⟩,⟨⟨⟨Z141,Z4165,Z141,Z141⟩,Z1224,Z2145,(R u121 Z3150 121)⟩,⟨(R u12 Z474 12),(R u21 Z1449 21),Z2343,Z3522⟩,⟨Z883,(R u36 Z1727 36),(R u114 Z2577 114),Z3913⟩,⟨(R u85 Z1060 85),(R u101 Z1940 101),Z2814,Z4062⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4100,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1104 85),(R u101 Z2000 101),(R (R Z2884 u64 64) u184 184)⟩,⟨Z333,Z1305,Z2198,(R Z3210 u122 122)⟩,⟨(R u79 Z551 79),(R u14 Z1510 14),Z2385,Z3645⟩,⟨Z946,(R Z1813 u100 100),(R (R Z2645 u116 116) u123 123),Z4008⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4129,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1143 21),Z2051,(R u57 Z2925 57)⟩,⟨Z404,(R Z1338 u122 122),(R (R Z2271 u76 76) u100 100),Z3317⟩,⟨(R (R Z669 u69 69) u78 78),(R u32 Z1557 32),(R u79 Z2426 79),Z3765⟩,⟨Z983,(R u37 Z1875 37),(R u37 (R u21 Z2720 21) 37),Z4028⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4153 u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1194,(R u121 Z2102 121),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u65 Z450 65),(R Z1389 u123 123),(R u101 Z2322 101),Z3488⟩,⟨(R u79 Z776 79),Z1659,Z2480,Z3868⟩,⟨Z1029,(R u37 Z1907 37),Z2793,Z4047⟩⟩,⟨⟨(R u12 Z152 12),Z1235,Z2156,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z479,(R u21 Z1461 21),(R u14 Z2347 14),Z3546⟩,⟨(R Z908 u50 50),Z1756,(R (R (R u114 Z2591 114) u116 116) u122 122),(R Z3917 u127 127)⟩,⟨(R u85 Z1065 85),(R u37 Z1959 37),Z2829,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4115,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1109 85),Z2019,Z2889⟩,⟨(R Z349 u69 69),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2205,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z557 79),(R u32 (R u14 Z1514 14) 32),Z2394,Z3665⟩,⟨Z959,(R u36 Z1822 36),Z2654,Z4012⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4134,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1157 85),(R Z2058 u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u1 Z417 1),Z1353,Z2276,Z3322⟩,⟨(R (R (R u14 Z693 14) u16 16) u142 142),Z1566,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3810⟩,⟨Z990,(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101),Z4032⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4157,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1200 32),Z2117,(R u57 Z3111 57)⟩,⟨(R u12 Z462 12),(R Z1393 u123 123),Z2332,Z3500⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1678 1) 37),Z2484,Z3901⟩,⟨(R Z1039 u116 116),(R u37 Z1913 37),(R u114 Z2797 114),Z4052⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u57 Z1248 57),(R Z2166 u122 122),Z3187⟩,⟨(R (R Z507 u76 76) u78 78),(R u85 Z1482 85),Z2356,Z3557⟩,⟨Z923,Z1765,Z2600,Z3984⟩,⟨(R u85 Z1073 85),(R u37 Z1970 37),Z2839,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4120,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1128,Z2026,(R Z2906 u116 116)⟩,⟨Z372,Z1320,(R Z2219 u123 123),Z3301⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u14 Z1519 14),(R Z2406 u15 15),Z3689⟩,⟨Z969,(R u36 Z1834 36),(R u36 Z2664 36),Z4017⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4138,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1168 85),(R u57 Z2067 57),(R u121 Z2942 121)⟩,⟨(R u65 Z434 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2304 101),Z3328⟩,⟨(R u79 Z753 79),(R u79 Z1596 79),Z2469,Z3818⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1894 101),Z2769,Z4037⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4161 u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1215,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3124 57)⟩,⟨(R u14 (R u12 Z470 12) 14),Z1435,(R u14 Z2339 14),Z3506⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1704 65) 101),Z2488,Z3907⟩,⟨(R u21 Z1046 21),(R u101 Z1936 101),Z2806,Z4058⟩⟩,⟨⟨Z179,(R u121 Z1268 121),Z2170,Z3198⟩,⟨(R u12 Z516 12),(R u85 Z1490 85),Z2367,Z3610⟩,⟨(R u114 Z928 114),(R u36 Z1774 36),(R (R Z2618 u59 59) u179 179),Z3991⟩,⟨(R u21 Z1078 21),(R Z1983 u167 167),(R Z2858 u127 127),Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4097,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1084 21),(R u101 Z1996 101),(R (R Z2880 u64 64) u184 184)⟩,⟨Z286,Z1282,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3206 u122 122)⟩,⟨Z532,(R u32 (R u14 Z1503 14) 32),(R Z2380 u78 78),Z3639⟩,⟨Z943,Z1809,(R (R Z2641 u116 116) u123 123),Z4004⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4126,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1140 21),Z2045,(R Z2911 u116 116)⟩,⟨Z401,Z1331,Z2252,(R (R Z3313 u96 96) u127 127)⟩,⟨(R u79 Z656 79),(R (R Z1550 u78 78) u96 96),(R u79 Z2415 79),Z3754⟩,⟨Z980,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u37 (R u21 Z2710 21) 37),Z4024⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4150,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1189,(R u121 Z2093 121),Z3097⟩,⟨(R u65 Z446 65),Z1375,(R u101 Z2316 101),Z3446⟩,⟨(R u79 Z772 79),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2477,Z3825⟩,⟨Z1020,(R u101 (R Z1904 u69 69) 101),(R u114 Z2790 114),Z4044⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z4166 u127 127),(R u12 Z149 12),(R u12 Z149 12)⟩,Z1227,Z2148,(R Z3155 u127 127)⟩,⟨(R u12 Z475 12),(R u21 Z1452 21),(R u14 Z2344 14),Z3524⟩,⟨Z894,Z1730,(R u114 Z2586 114),Z3914⟩,⟨(R u85 Z1061 85),(R u101 Z1941 101),Z2815,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4101 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1106 85),Z2011,(R (R Z2885 u64 64) u184 184)⟩,⟨(R u79 Z334 79),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2200,Z3225⟩,⟨Z554,(R u32 Z1511 32),Z2387,Z3651⟩,⟨Z954,(R Z1814 u100 100),(R Z2646 u123 123),Z4009⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4130,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1144 21),Z2052,(R u57 Z2926 57)⟩,⟨Z405,(R Z1339 u122 122),(R (R Z2273 u76 76) u100 100),Z3318⟩,⟨(R u14 Z688 14),(R u32 Z1558 32),Z2435,Z3769⟩,⟨Z985,(R u37 Z1878 37),(R u101 (R u85 Z2736 85) 101),Z4029⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4154,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1196 32),(R u121 Z2106 121),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨Z455,(R Z1390 u123 123),Z2325,Z3491⟩,⟨(R u79 Z812 79),(R u37 (R u1 Z1666 1) 37),Z2481,Z3870⟩,⟨Z1036,(R u37 Z1908 37),Z2794,Z4048⟩⟩,⟨⟨(R u12 Z155 12),(R u57 Z1239 57),Z2158,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z495,(R u85 Z1475 85),(R u14 Z2348 14),Z3547⟩,⟨Z920,(R u114 Z1757 114),(R (R u114 Z2592 114) u122 122),Z3981⟩,⟨(R u85 Z1066 85),(R u37 Z1960 37),Z2830,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4117,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1110 85),(R u36 Z2022 36),Z2894⟩,⟨Z353,Z1316,Z2207,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z558,(R u32 Z1515 32),Z2399,Z3666⟩,⟨Z962,(R u36 Z1825 36),(R u36 Z2655 36),Z4014⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4135,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1159 85),(R Z2060 u100 100),(R u121 Z2939 121)⟩,⟨(R u1 Z420 1),Z1358,(R u37 Z2278 37),Z3323⟩,⟨(R (R (R u14 Z694 14) u16 16) u142 142),Z1571,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3813⟩,⟨Z1001,(R u101 Z1890 101),Z2753,(R Z4033 u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4158,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1202 32),Z2135,(R u57 Z3112 57)⟩,⟨(R u12 Z463 12),Z1422,(R u14 Z2333 14),Z3501⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1692 65) 101),Z2485,Z3902⟩,⟨(R Z1040 u116 116),(R u101 Z1932 101),(R u114 Z2798 114),Z4054⟩⟩,⟨⟨(R u36 Z160 36),(R u57 Z1251 57),(R Z2167 u122 122),Z3188⟩,⟨(R (R Z511 u76 76) u78 78),(R u85 Z1484 85),Z2358,Z3559⟩,⟨(R u114 Z924 114),(R u36 Z1770 36),Z2613,Z3985⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1971 37),Z2842,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4121,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,(R u36 Z2028 36),(R Z2907 u116 116)⟩,⟨(R (R Z379 u16 16) u136 136),Z1322,(R Z2220 u123 123),Z3302⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u14 Z1520 14),(R Z2408 u15 15),Z3690⟩,⟨Z970,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2665,Z4018⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4139,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1170 85),(R u57 Z2070 57),(R u121 Z2943 121)⟩,⟨(R u65 Z437 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2307 101),Z3372⟩,⟨(R u79 Z755 79),(R (R Z1601 u96 96) u127 127),Z2471,Z3820⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1895 101),Z2773,Z4039⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4162,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1218,(R (R Z2142 u58 58) u170 170),Z3129⟩,⟨(R u14 (R u12 Z471 12) 14),(R (R Z1441 u76 76) u96 96),Z2340,Z3517⟩,⟨(R u85 (R u65 Z868 65) 85),Z1712,(R Z2511 u50 50),Z3908⟩,⟨(R u21 Z1050 21),(R u101 Z1937 101),Z2811,Z4059⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u121 Z1271 121),Z2181,Z3199⟩,⟨(R u12 Z520 12),(R u85 Z1493 85),Z2369,Z3612⟩,⟨(R u114 Z929 114),(R u36 Z1775 36),(R (R Z2619 u59 59) u179 179),Z3992⟩,⟨(R u21 Z1080 21),(R u101 Z1985 101),Z2859,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4098,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1085 21),(R u101 Z1997 101),(R (R Z2881 u64 64) u184 184)⟩,⟨(R (R Z298 u69 69) u78 78),Z1288,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3207 u122 122)⟩,⟨(R Z538 u15 15),(R u32 Z1504 32),Z2382,Z3641⟩,⟨Z944,Z1810,(R (R Z2642 u116 116) u123 123),Z4006⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4127,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1141 21),Z2046,(R u57 Z2923 57)⟩,⟨Z402,(R Z1336 u122 122),Z2255,(R (R Z3314 u96 96) u127 127)⟩,⟨(R u79 Z657 79),Z1553,(R u79 Z2417 79),Z3756⟩,⟨Z981,(R u37 Z1873 37),(R u37 (R u21 Z2716 21) 37),Z4025⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4151,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1191 32),(R u121 Z2096 121),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨(R u65 Z447 65),Z1378,(R u101 Z2317 101),Z3447⟩,⟨(R u79 Z773 79),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2478,Z3854⟩,⟨Z1023,Z1905,(R u114 Z2791 114),Z4045⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),(R Z4167 u127 127),(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R Z1229 u96 96),Z2152,Z3158⟩,⟨(R u14 Z477 14),(R u21 Z1456 21),(R u14 Z2345 14),Z3525⟩,⟨Z897,(R Z1737 u50 50),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3915⟩,⟨(R u85 Z1062 85),Z1957,Z2823,(R Z4064 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4102 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1107 85),(R u36 Z2016 36),Z2887⟩,⟨(R u79 Z335 79),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2201,Z3226⟩,⟨(R u79 Z555 79),(R u32 (R u14 Z1512 14) 32),Z2388,Z3661⟩,⟨Z956,(R u36 Z1819 36),Z2652,Z4010⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4131,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1154 u151 151),Z2053,(R u57 Z2927 57)⟩,⟨Z406,(R Z1340 u122 122),(R (R Z2274 u76 76) u100 100),Z3319⟩,⟨(R u14 Z690 14),(R u32 Z1560 32),Z2437,Z3773⟩,⟨Z988,(R u37 Z1882 37),(R u101 (R u85 Z2742 85) 101),Z4030⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4155,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1197 32),(R u121 Z2109 121),Z3105⟩,⟨Z459,(R Z1391 u123 123),Z2329,Z3495⟩,⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R u37 (R u1 Z1672 1) 37),Z2482,Z3899⟩,⟨(R Z1037 u116 116),(R u37 Z1910 37),Z2795,(R Z4049 u127 127)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u57 Z1242 57),Z2161,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z505,(R u85 Z1478 85),(R u14 Z2349 14),Z3551⟩,⟨Z921,(R u114 Z1758 114),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3982⟩,⟨(R u85 Z1068 85),(R u37 Z1961 37),Z2832,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4118,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1111 85),(R u36 Z2023 36),Z2899⟩,⟨Z365,Z1317,Z2211,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z567 12),(R u32 (R u14 Z1516 14) 32),Z2403,Z3668⟩,⟨Z967,(R u36 Z1828 36),Z2656,(R Z4015 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4136,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1166 85),(R Z2062 u100 100),(R u121 Z2940 121)⟩,⟨(R u1 Z421 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2284 37),Z3325⟩,⟨(R (R (R u14 Z695 14) u16 16) u142 142),(R Z1579 u15 15),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3816⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1891 101),Z2767,Z4034⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4159,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1205,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨(R u14 Z466 14),Z1424,Z2335,Z3503⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1698 65) 101),Z2486,Z3904⟩,⟨(R Z1041 u116 116),(R u101 Z1933 101),Z2799,Z4055⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1256,(R Z2168 u122 122),Z3192⟩,⟨Z512,(R u85 Z1487 85),Z2361,Z3560⟩,⟨(R u114 Z925 114),(R u36 Z1771 36),(R (R Z2615 u59 59) u179 179),Z3986⟩,⟨Z1076,(R u37 Z1972 37),Z2851,Z4090⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4122,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1130 21),(R u36 Z2029 36),(R Z2908 u116 116)⟩,⟨Z381,Z1325,(R Z2221 u123 123),Z3304⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z1533,Z2409,Z3694⟩,⟨Z971,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u36 Z2666 36),Z4020⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4140 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1171 85),(R u57 Z2074 57),(R u121 Z2944 121)⟩,⟨(R u65 Z440 65),Z1369,(R u101 Z2310 101),Z3375⟩,⟨(R u79 Z759 79),(R u32 Z1608 32),Z2472,Z3821⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1896 101),(R Z2774 u50 50),Z4040⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4163,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1220,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨(R u14 (R u12 Z472 12) 14),(R (R Z1445 u76 76) u96 96),Z2341,Z3519⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1723 36),(R u121 (R u114 Z2516 114) 121),Z3909⟩,⟨(R u21 Z1057 21),(R u101 Z1938 101),Z2812,Z4060⟩⟩,⟨⟨Z247,(R u121 Z1274 121),Z2183,Z3200⟩,⟨(R u12 Z521 12),Z1496,Z2372,Z3613⟩,⟨Z930,Z1785,(R (R Z2620 u59 59) u179 179),Z3996⟩,⟨(R u21 Z1081 21),(R u101 Z1986 101),Z2862,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4099,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1103 85),(R u101 Z1998 101),(R (R Z2883 u64 64) u184 184)⟩,⟨(R u79 Z331 79),Z1294,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3209 u122 122)⟩,⟨(R u79 Z550 79),Z1507,Z2383,Z3644⟩,⟨Z945,Z1811,(R (R Z2644 u116 116) u123 123),Z4007⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4128,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1142 21),Z2047,(R u57 Z2924 57)⟩,⟨Z403,(R Z1337 u122 122),Z2261,(R (R Z3315 u96 96) u127 127)⟩,⟨(R u79 Z660 79),(R u32 Z1554 32),(R u79 Z2421 79),Z3757⟩,⟨Z982,(R u37 Z1874 37),(R u37 (R u21 Z2719 21) 37),Z4027⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4152,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1193 32),(R u121 Z2100 121),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨(R u65 Z449 65),Z1381,(R u101 Z2320 101),Z3449⟩,⟨(R u79 Z775 79),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2479,Z3866⟩,⟨Z1026,(R u37 Z1906 37),(R u114 Z2792 114),Z4046⟩⟩,⟨⟨(R u36 Z151 36),(R Z1230 u96 96),Z2154,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z478 14),(R u21 Z1458 21),Z2346,Z3545⟩,⟨(R Z906 u50 50),(R u114 Z1755 114),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3916⟩,⟨(R u85 Z1064 85),Z1958,Z2824,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4114,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1108 85),(R u36 Z2017 36),Z2888⟩,⟨(R u79 Z344 79),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2203,Z3231⟩,⟨(R u79 Z556 79),(R u32 Z1513 32),Z2390,Z3663⟩,⟨Z957,(R u36 Z1821 36),(R u36 Z2653 36),Z4011⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4132 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1156 85),Z2057,(R u57 Z2928 57)⟩,⟨(R u1 Z408 1),Z1341,(R (R Z2275 u76 76) u100 100),Z3321⟩,⟨(R (R (R u14 Z692 14) u16 16) u142 142),(R u32 Z1562 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3774⟩,⟨Z989,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101),Z4031⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4156,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1199 32),Z2112,(R u57 Z3106 57)⟩,⟨(R u14 (R u12 Z460 12) 14),(R Z1392 u123 123),Z2330,Z3496⟩,⟨Z830,(R u37 (R u1 Z1677 1) 37),Z2483,Z3900⟩,⟨(R Z1038 u116 116),(R u37 Z1911 37),(R u114 Z2796 114),Z4051⟩⟩,⟨⟨(R u12 Z158 12),(R u57 Z1245 57),(R Z2164 u122 122),Z3186⟩,⟨(R (R Z506 u76 76) u78 78),(R u85 Z1481 85),Z2350,Z3555⟩,⟨(R u114 Z922 114),(R Z1760 u100 100),Z2594,Z3983⟩,⟨(R u85 Z1069 85),(R u37 Z1969 37),Z2838,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4119,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1112 85),Z2025,Z2900⟩,⟨Z369,Z1319,(R Z2217 u123 123),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z1518,(R Z2404 u15 15),Z3670⟩,⟨Z968,(R u36 Z1831 36),(R u36 Z2657 36),(R Z4016 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4137,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1167 85),Z2064,(R u121 Z2941 121)⟩,⟨(R Z429 u137 137),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2287 37),Z3327⟩,⟨(R (R (R u14 Z697 14) u16 16) u142 142),(R u79 Z1591 79),Z2467,Z3817⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1892 101),Z2768,Z4036⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4160 u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1214,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨Z469,Z1429,(R u14 Z2336 14),Z3505⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1703 65) 101),Z2487,Z3905⟩,⟨(R u21 Z1044 21),(R u101 Z1934 101),Z2803,Z4056⟩⟩,⟨⟨Z173,(R u121 Z1265 121),(R Z2169 u122 122),Z3193⟩,⟨(R u12 Z515 12),(R u85 Z1488 85),Z2366,Z3608⟩,⟨(R u114 Z927 114),(R u36 Z1773 36),(R (R Z2616 u59 59) u179 179),Z3989⟩,⟨(R u21 Z1077 21),(R u37 Z1974 37),(R Z2856 u127 127),Z4091⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4123 u127 127),Z35,Z35⟩,(R u21 Z1131 21),(R u36 Z2030 36),Z2909⟩,⟨Z387,Z1326,(R Z2222 u123 123),Z3307⟩,⟨Z618,Z1544,(R u79 Z2412 79),Z3746⟩,⟨Z972,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u36 Z2667 36),Z4021⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4148,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,(R u57 Z2076 57),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u65 Z441 65),Z1370,(R u101 Z2311 101),Z3427⟩,⟨(R u79 Z764 79),(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z2474,Z3823⟩,⟨Z1016,(R u101 Z1898 101),(R Z2776 u50 50),Z4041⟩⟩,⟨⟨⟨Z139,(R Z4164 u127 127),Z139,Z139⟩,Z1221,Z2144,(R u121 Z3138 121)⟩,⟨(R u12 Z473 12),(R (R Z1446 u76 76) u96 96),(R u14 Z2342 14),Z3521⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1725 36),(R u114 Z2574 114),Z3912⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1939 101),Z2813,Z4061⟩⟩,⟨⟨(R Z270 u5 5),(R u121 Z1277 121),Z2188,Z3204⟩,⟨(R u12 Z522 12),Z1500,(R Z2377 u78 78),Z3632⟩,⟨Z936,Z1791,Z2636,Z3998⟩,⟨(R u21 Z1082 21),(R u101 Z1987 101),Z2863,Z4095⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
