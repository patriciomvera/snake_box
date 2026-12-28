import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2078210 : Store4 := (node (node (node (node (node (lf 57349) (lf 8560118005452542083208) (lf 1695823) (lf 2105569)) (node (lf 756683911430455428) (lf 91880723694654925561987088) (lf 1108004270019068054) (lf 3326269)) (node (lf 10268893319) (lf 4228341811) (lf 9003074085041038983332) (lf 98966247473176)) (node (lf 55528357437477) (lf 6778626117) (lf 16040714415) (lf 15772155968))) (node (node (lf 4630683653) (lf 3288703013) (lf 7583965263) (lf 3318163)) (node (lf 114910844559501) (lf 132504104607913) (lf 1810525) (lf 3244381)) (node (lf 119309428007061) (lf 12953559227) (lf 131407143297191) (lf 1278036)) (node (lf 125906229502117) (lf 56630687948871) (lf 132507057660081) (lf 123159664394326))) (node (node (lf 4764917767) (lf 8707709976289488437388) (lf 132506252353681) (lf 3162395)) (node (lf 7748434236364146507923) (lf 33538661720085) (lf 1576312102422495310) (lf 3342701)) (node (lf 981886983818403986) (lf 4362592303) (lf 876643) (lf 15435874339)) (node (lf 127005338427527) (lf 5369266184) (lf 2023635) (lf 15772467302))) (node (node (lf 2751537159) (lf 12819226767) (lf 51132995510293) (lf 3309863)) (node (lf 99516339658901) (lf 4228177943) (lf 13060772241828668530722) (lf 9663963152)) (node (lf 12751945878) (lf 35738154827808) (lf 130307497500845) (lf 13087703092)) (node (lf 101716705222823) (lf 5436448837) (lf 17248919773) (lf 101716705222823)))) (node (node (node (lf 1106053) (lf 385059) (lf 6375989319) (lf 17248821441)) (node (lf 112710479126669) (lf 97318524493969) (lf 15034163414) (lf 3162439)) (node (lf 14429642887) (lf 12819341499) (lf 56631493189671) (lf 117657945423896)) (node (lf 55528894341157) (lf 55531042086981) (lf 62129856716849) (lf 15033983072))) (node (node (lf 11074084997) (lf 3020201997) (lf 62128917192781) (lf 3211529)) (node (lf 936845489248256136) (lf 8855234388183685070992) (lf 1567303803656110156) (lf 3211615)) (node (lf 972878684850667656) (lf 106115557138605) (lf 9076870068535266164902) (lf 15436316774)) (node (lf 1368103) (lf 118211393151111) (lf 9445818463007429755056) (lf 15772336214))) (node (node (lf 11208302727) (lf 7449485359) (lf 1080987069898670224) (lf 3178785)) (node (lf 46732801122323) (lf 32988905898004) (lf 53332689952801) (lf 3285391)) (node (lf 121506572230797) (lf 1581247) (lf 1925347) (lf 98967321215016)) (node (lf 1384489) (lf 876635) (lf 1728691) (lf 1384489))) (node (node (lf 22541666230281) (lf 1450033) (lf 50583239688212) (lf 3244331)) (node (lf 810733704834072708) (lf 4161060886) (lf 59930162520101) (lf 13087408144)) (node (lf 53328528744465) (lf 869299194305118384) (lf 62129856897103) (lf 125356405981236)) (node (lf 128104447402121) (lf 7315497029) (lf 140753864851676) (lf 128104447402121)))) (node (node (node (lf 1597575) (lf 10994736881380318609442) (lf 16040730831) (lf 141303419248833)) (node (lf 1216014783430647814) (lf 132503030849681) (lf 6376104027) (lf 3162443)) (node (lf 18143619768329) (lf 1548349) (lf 56631426072614) (lf 10201423896)) (node (lf 88255274414894044026257412) (lf 125357547602052) (lf 508967238280806448) (lf 16107724912))) (node (node (lf 13221666949) (lf 12685025453) (lf 62128917192721) (lf 3178773)) (node (lf 3422724115) (lf 3959857203) (lf 15101305037) (lf 3318163)) (node (lf 10537361555) (lf 12953559213) (lf 132506789404841) (lf 11274616867)) (node (lf 6912548903) (lf 1035941177349128326) (lf 811059) (lf 15033262176))) (node (node (lf 11208417415) (lf 4228243471) (lf 6107603027) (lf 3195173)) (node (lf 46732801122309) (lf 6936804533563976614036) (lf 53332622835744) (lf 3162491)) (node (lf 990895282651873428) (lf 35738356260913) (lf 13429734148749316948012) (lf 117659019165736)) (node (lf 26940786647049) (lf 1925325) (lf 16443547829) (lf 26940786647049))) (node (node (lf 79790579942186610048679940) (lf 35737416605737) (lf 51682885648406) (lf 3211569)) (node (lf 1677910023) (lf 106115288604825) (lf 59380406698020) (lf 125353990062096)) (node (lf 1297089471455625232) (lf 1153027620231119024) (lf 13503516619794991923246) (lf 131953475846196)) (node (lf 128105521160357) (lf 14832771277) (lf 134156258083004) (lf 128105521160357)))) (node (node (node (lf 1409359877) (lf 1925295) (lf 16040714383) (lf 3227907)) (node (lf 11745222791) (lf 106114751766673) (lf 6376087635) (lf 3293515)) (node (lf 17593863946248) (lf 1423171021246464044) (lf 131407277777063) (lf 11275567144)) (node (lf 99517145063557) (lf 5302181895) (lf 132507192107185) (lf 15435874388))) (node (node (lf 1543577607) (lf 15906218149) (lf 132505178595473) (lf 3326229)) (node (lf 10134659219) (lf 12550840499) (lf 1008927827197264028) (lf 3178861)) (node (lf 120407060603027) (lf 12685058205) (lf 131957033566376) (lf 688163)) (node (lf 88859811084653856798556166) (lf 5436383241) (lf 2007267) (lf 15301697636))) (node (node (lf 1122313) (lf 12819243183) (lf 14698602707) (lf 3162407)) (node (lf 86321931657363) (lf 9002857884217955877012) (lf 140752589652176) (lf 3309947)) (node (lf 12819062935) (lf 35738289143856) (lf 16175177933) (lf 11275165736)) (node (lf 26391030824968) (lf 1794243) (lf 8255135803) (lf 26391030824968))) (node (node (lf 84122371432581) (lf 35737416572945) (lf 119311441748119) (lf 3195197)) (node (lf 5838659591) (lf 1531963) (lf 9003074085041039229092) (lf 131951059927056)) (node (lf 417827) (lf 1728707) (lf 16175194287) (lf 123158187999296)) (node (lf 128104984289417) (lf 13758931085) (lf 17181884606) (lf 128104984289417))))) (node (node (node (node (lf 155653) (lf 8560118009301034107016) (lf 5436465223) (lf 2105537)) (node (lf 1206988890464952324) (lf 91882494582086001678942224) (lf 1108004270018969750) (lf 3162431)) (node (lf 14429659287) (lf 4228341787) (lf 1892455) (lf 105563317338136)) (node (lf 29139809902597) (lf 6778691653) (lf 8855513644349823500462) (lf 131954281152576))) (node (node (lf 4630814725) (lf 4094042157) (lf 62128917192783) (lf 3326211)) (node (lf 792713258540826760) (lf 132503030800529) (lf 53332555817045) (lf 3277149)) (node (lf 828746454143238280) (lf 103916399665309) (lf 9076870068535266394310) (lf 14362574934)) (node (lf 125906229436549) (lf 56630687883271) (lf 141303419314353) (lf 125358687682646))) (node (node (lf 4765048839) (lf 1433647) (lf 1080987069898670284) (lf 3195163)) (node (lf 1220629) (lf 32988906012708) (lf 1843297) (lf 3162479)) (node (lf 86322065875085) (lf 1432179870104240174) (lf 1007723) (lf 876579)) (node (lf 95668787273862) (lf 647245) (lf 2023603) (lf 131956831289446))) (node (node (lf 22541666164741) (lf 16040583343) (lf 50583239802948) (lf 3326247)) (node (lf 99516071190661) (lf 4161159206) (lf 15504023779) (lf 92368640737296)) (node (lf 12751945870) (lf 106115691421881) (lf 15906480301) (lf 12080283700)) (node (lf 128104984289447) (lf 6241787981) (lf 17248919741) (lf 128104984289447)))) (node (node (node (lf 1204357) (lf 483375) (lf 7449731143) (lf 17248952545)) (node (lf 95118293049477) (lf 132503030849705) (lf 14564376728) (lf 3211591)) (node (lf 1253401) (lf 12819325083) (lf 61029808136231) (lf 123155503644696)) (node (lf 55528894275589) (lf 55531042021381) (lf 62129722499121) (lf 15302418532))) (node (node (lf 13221568645) (lf 7315234853) (lf 7584096337) (lf 3326217)) (node (lf 936845489248239752) (lf 8855301943827497320592) (lf 15101305051) (lf 3244383)) (node (lf 972878684850651272) (lf 106115557138589) (lf 9076870067985174806694) (lf 1278059)) (node (lf 3154452519) (lf 127007486173319) (lf 1007715) (lf 131955757547606))) (node (node (lf 13355786375) (lf 4228243495) (lf 1080987069898653840) (lf 3211553)) (node (lf 29138736029701) (lf 101716973740197) (lf 53332555735073) (lf 3309935)) (node (lf 121508719730829) (lf 1564859) (lf 1941613) (lf 105564391079976)) (node (lf 26940786663461) (lf 1486246157188972620) (lf 1108019663920054450) (lf 26940786663461))) (node (node (lf 1677860873) (lf 35737416622121) (lf 1761367) (lf 3260715)) (node (lf 1237015) (lf 106115288703145) (lf 55531981545509) (lf 9664364560)) (node (lf 53330676293657) (lf 9445602264933595545776) (lf 62129856897071) (lf 126455917625396)) (node (lf 101716705222821) (lf 7315628109) (lf 140753864851644) (lf 101716705222821)))) (node (node (node (lf 1597587) (lf 1433773) (lf 14027448463) (lf 3162371)) (node (lf 9731956871) (lf 106114751766697) (lf 6241869907) (lf 3195211)) (node (lf 18143619751945) (lf 35738222026805) (lf 60480052314150) (lf 15771828248)) (node (lf 99517413531813) (lf 1630279) (lf 62129789599792) (lf 14362001492))) (node (node (lf 13221798021) (lf 11879686285) (lf 101553901350691461298487312) (lf 3195157)) (node (lf 1812127763) (lf 3557187603) (lf 123709890863261) (lf 3342687)) (node (lf 12550643867) (lf 12953559197) (lf 132506789388457) (lf 12080021539)) (node (lf 56627600613383) (lf 5436399685) (lf 679987) (lf 15772418144))) (node (node (lf 13355901063) (lf 7449600047) (lf 5704933395) (lf 3227941)) (node (lf 10182836929063844724740) (lf 9002857885867424759972) (lf 53332488618016) (lf 3187075)) (node (lf 990895282651873420) (lf 35738356260897) (lf 13429720636300764741676) (lf 123156577386536)) (node (lf 26391030841380) (lf 1695939) (lf 2023655) (lf 26391030841380))) (node (node (lf 84122371432583) (lf 26941055115281) (lf 47834259308566) (lf 3244337)) (node (lf 47830433718279) (lf 105565532881064) (lf 55531914428452) (lf 126453501706256)) (node (lf 1297089473536073744) (lf 1153027620096901296) (lf 16175194343) (lf 13087801408)) (node (lf 128104447385737) (lf 15906513101) (lf 17248936127) (lf 128104447385737)))) (node (node (node (lf 2483101701) (lf 1925307) (lf 1071971074416623758) (lf 3252619)) (node (lf 13892706439) (lf 132504104607917) (lf 8255168603) (lf 3342667)) (node (lf 17593863929864) (lf 1423172670715232300) (lf 135805324288199) (lf 12080873524)) (node (lf 125906229469349) (lf 6912925767) (lf 132507192074417) (lf 876628))) (node (node (lf 2617319431) (lf 12684992653) (lf 132506252353741) (lf 3211543)) (node (lf 10403094675) (lf 12148170899) (lf 53332690034775) (lf 3195245)) (node (lf 120409073885339) (lf 12684992669) (lf 1925227) (lf 14362001443)) (node (lf 96218610196615) (lf 5369282628) (lf 2007251) (lf 15772450916))) (node (node (lf 1140924423) (lf 16040468655) (lf 14430134419) (lf 3211559)) (node (lf 99516071190675) (lf 9002857885867424645268) (lf 140752589619408) (lf 3342715)) (node (lf 12819062927) (lf 35738289143840) (lf 16175177901) (lf 15771959336)) (node (lf 97318121824421) (lf 1925339) (lf 1702428286225432634) (lf 97318121824421))) (node (node (lf 92918464454789) (lf 62126769446953) (lf 135804250415303) (lf 3244349)) (node (lf 10256777027746147745798) (lf 4228358203) (lf 8707908163813707907236) (lf 10470227992)) (node (lf 811043) (lf 1859779) (lf 16040911055) (lf 125357211287616)) (node (lf 128105521160329) (lf 15906611405) (lf 17181819070) (lf 128105521160329))))) (node (node (node (node (lf 155655) (lf 368675) (lf 6376005711) (lf 17248952545)) (node (lf 86321394720901) (lf 91882494649641645491191824) (lf 1108003719927611542) (lf 3326271)) (node (lf 118207768879239) (lf 8254906427) (lf 61029808365639) (lf 13087473688)) (node (lf 55528894308389) (lf 5704818693) (lf 1974385) (lf 1597524))) (node (node (lf 9463472261) (lf 7315267629) (lf 6510223437) (lf 3350935)) (node (lf 936828446616682632) (lf 132504104607889) (lf 53332555767885) (lf 3293533)) (node (lf 972861642219094152) (lf 12685107381) (lf 9076870068535266394278) (lf 15033663584)) (node (lf 810742502202318980) (lf 12027736550504854511622) (lf 9445818464107210014896) (lf 126458199326806))) (node (node (lf 9597689991) (lf 3288719399) (lf 1008921229322190992) (lf 3277083)) (node (lf 29138736029715) (lf 32988906012692) (lf 53332690051153) (lf 3211631)) (node (lf 103914386186389) (lf 12953575611) (lf 1941739) (lf 1925155)) (node (lf 126455515512999) (lf 745549) (lf 1859795) (lf 16107044971))) (node (node (lf 1677795333) (lf 16040452239) (lf 50583239802900) (lf 3162411)) (node (lf 99516339626117) (lf 4161159190) (lf 1876069) (lf 98965710602256)) (node (lf 12751913102) (lf 141300197744825) (lf 8855504637150434525356) (lf 117659824472116)) (node (lf 101716168335497) (lf 7315529805) (lf 17248788669) (lf 101716168335497)))) (node (node (node (lf 1597573) (lf 876591) (lf 7449862223) (lf 17248952513)) (node (lf 112711552966797) (lf 106114751783057) (lf 15034163352) (lf 3227975)) (node (lf 18143619768341) (lf 12550824091) (lf 60480052543558) (lf 125354526933016)) (node (lf 88253503491431971867082756) (lf 125907840311429) (lf 62129789829200) (lf 15436636262))) (node (node (lf 13221601413) (lf 7315365933) (lf 6510223377) (lf 3178765)) (node (lf 1204243) (lf 1466419) (lf 123709890977949) (lf 3277151)) (node (lf 155037179535378) (lf 12953559221) (lf 132506789404901) (lf 1925276)) (node (lf 56628003282983) (lf 127008023044231) (lf 1007699) (lf 125359358771296))) (node (node (lf 11208351879) (lf 3154436111) (lf 1728595) (lf 3244321)) (node (lf 46730922074117) (lf 101716973740181) (lf 53332622934096) (lf 3342703)) (node (lf 846763051944411276) (lf 1564847) (lf 62129722662989) (lf 13087604776)) (node (lf 22542605918217) (lf 1695949) (lf 2007269) (lf 22542605918217))) (node (node (lf 2751602697) (lf 62125695688745) (lf 52232641372183) (lf 3309867)) (node (lf 1677910035) (lf 106115288703129) (lf 59930162274341) (lf 117657408552976)) (node (lf 53330676293649) (lf 1153027620231151800) (lf 13503521126143666995278) (lf 12080472116)) (node (lf 97318121808009) (lf 3984911095072614285324) (lf 140753864720572) (lf 97318121808009)))) (node (node (node (lf 106662426886276) (lf 1532077) (lf 16040714439) (lf 3187075)) (node (lf 11745239183) (lf 97318390276241) (lf 8255152219) (lf 3244363)) (node (lf 17593863946260) (lf 35738221977645) (lf 128108608643271) (lf 131951596797976)) (node (lf 95119098552453) (lf 5839118407) (lf 62129655382064) (lf 15033172052))) (node (node (lf 7231862348606289805445) (lf 15906250925) (lf 132506252353743) (lf 3227925)) (node (lf 5570224147) (lf 483379) (lf 15101304989) (lf 3309923)) (node (lf 14698127515) (lf 103915996946589) (lf 131957033582820) (lf 12885426211)) (node (lf 6912598055) (lf 4765294601) (lf 67076786634802) (lf 131956428636256))) (node (node (lf 13356032135) (lf 4058562945784431820814) (lf 6107619411) (lf 3309861)) (node (lf 10182981044251920580612) (lf 9002857885867424759956) (lf 123709823844560) (lf 3219847)) (node (lf 990895282651824268) (lf 35738356162593) (lf 16175177957) (lf 125355600674856)) (node (lf 22542538801160) (lf 1794255) (lf 2023639) (lf 22542538801160))) (node (node (lf 92918464454791) (lf 62125695672361) (lf 51682885550102) (lf 3260721)) (node (lf 5838675991) (lf 101716906541208) (lf 59380406452260) (lf 9664552976)) (node (lf 303139) (lf 1614019) (lf 132507192058031) (lf 12885590080)) (node (lf 101716705222793) (lf 14027432077) (lf 17181884654) (lf 101716705222793)))) (node (node (node (lf 4630585349) (lf 128655344124076) (lf 1712209) (lf 3260675)) (node (lf 927837190414786694) (lf 132503030833297) (lf 4501428942933745877018) (lf 3293521)) (node (lf 119307280507029) (lf 106115557187765) (lf 128108608413863) (lf 12886179904)) (node (lf 125905424130181) (lf 5839052807) (lf 132507057856721) (lf 1925204))) (node (node (lf 4764803079) (lf 15906349229) (lf 123709085556881) (lf 3277079)) (node (lf 14161191059) (lf 12550824083) (lf 53332690001999) (lf 3244397)) (node (lf 14698111123) (lf 1564735) (lf 893035) (lf 15033172003)) (node (lf 127005338443943) (lf 4698177544) (lf 2007219) (lf 131956697071716))) (node (node (lf 22541666164743) (lf 12819226791) (lf 14698569875) (lf 3227943)) (node (lf 99516339626131) (lf 4228276263) (lf 1859683) (lf 83572547584016)) (node (lf 12819030159) (lf 292768064666468384) (lf 15906676941) (lf 131952670539816)) (node (lf 101716168335525) (lf 1053962173398220994) (lf 17248985309) (lf 101716168335525))) (node (node (lf 92919001325701) (lf 62125695639569) (lf 1108004270019068102) (lf 3277117)) (node (lf 10268893331) (lf 4094124083) (lf 9003056068993060733092) (lf 10200834072)) (node (lf 1351717) (lf 1613893) (lf 16040911023) (lf 126456722931776)) (node (lf 6789194545579406164104) (lf 15906480269) (lf 16510730430) (lf 6789194545579406164104))))) (node (node (node (node (lf 1161947396767268868) (lf 876589) (lf 7449747535) (lf 17248952513)) (node (lf 95118293082253) (lf 106114751783081) (lf 123709622509721) (lf 3350935)) (node (lf 14429642899) (lf 4501284810151336230938) (lf 61029808365607) (lf 10201235480)) (node (lf 55528088969221) (lf 6778560517) (lf 62129856946257) (lf 14362894422))) (node (node (lf 10000343173) (lf 4094009381) (lf 7583965261) (lf 3178761)) (node (lf 936845489248256140) (lf 8855301943827497320616) (lf 1567305453124927564) (lf 3342685)) (node (lf 972878684850667668) (lf 12685107357) (lf 9076843046387410583718) (lf 15302099044)) (node (lf 1026915284316102788) (lf 127008023109831) (lf 9445818464107209818288) (lf 14362173526))) (node (node (lf 10134560903) (lf 4228259887) (lf 1080978823360118928) (lf 3326235)) (node (lf 46730922074131) (lf 29140413874196) (lf 53332690051105) (lf 3260783)) (node (lf 121506572230805) (lf 12953575599) (lf 1958123) (lf 16107044899)) (node (lf 126455515504774) (lf 745551) (lf 1859763) (lf 16108052592))) (node (node (lf 2751537157) (lf 8781505959783715618958) (lf 46734747664404) (lf 3195179)) (node (lf 810731505810817156) (lf 3355754518) (lf 59930162520133) (lf 105562780467216)) (node (lf 35736342700049) (lf 141300197728433) (lf 1957999) (lf 123157382692916)) (node (lf 128105521160359) (lf 6241755205) (lf 15906611389) (lf 128105521160359)))) (node (node (node (lf 1204359) (lf 483363) (lf 14027448519) (lf 17248821441)) (node (lf 918828892453707908) (lf 132504104607919) (lf 1794139) (lf 3342663)) (node (lf 13745439023113) (lf 855787295844221082) (lf 60480052543526) (lf 126454038577176)) (node (lf 88255274378863047984037892) (lf 112163408068740) (lf 62129789829168) (lf 1925315))) (node (node (lf 11074183301) (lf 11879686309) (lf 7583965201) (lf 3211535)) (node (lf 1543675923) (lf 434227) (lf 14832853149) (lf 3293535)) (node (lf 155037179789339) (lf 106115557073053) (lf 128108608659625) (lf 16107405424)) (node (lf 2751782919) (lf 963883583311200390) (lf 811091) (lf 126458870415456))) (node (node (lf 13355835527) (lf 7449468967) (lf 5839167571) (lf 3178789)) (node (lf 46732801155093) (lf 99517816152213) (lf 53332622934048) (lf 3252619)) (node (lf 990878240020267148) (lf 1581121) (lf 62129722662957) (lf 11274977320)) (node (lf 26940786663433) (lf 1679555) (lf 2007221) (lf 26940786663433))) (node (node (lf 2751668233) (lf 62126769446959) (lf 51682885648454) (lf 3326251)) (node (lf 47830433718291) (lf 101716973658265) (lf 59380406698052) (lf 123154966773776)) (node (lf 1297071879269580816) (lf 1153027620231151792) (lf 13503521126143666798638) (lf 15772057652)) (node (lf 128104984289445) (lf 14027432133) (lf 140753327849660) (lf 128104984289445)))) (node (node (node (lf 1089541) (lf 1925293) (lf 13893165199) (lf 3195139)) (node (lf 13892722831) (lf 132503030833321) (lf 6241869851) (lf 3260747)) (node (lf 13745371906056) (lf 1423172670715281452) (lf 131407277777095) (lf 1277987)) (node (lf 125905692598437) (lf 6912860231) (lf 132507192107217) (lf 15301640276))) (node (node (lf 1105927) (lf 12684992677) (lf 123709085573265) (lf 3277077)) (node (lf 3025491222364862709779) (lf 417811) (lf 14832738461) (lf 3342691)) (node (lf 102814874558611) (lf 12685058221) (lf 131957033582760) (lf 1597475)) (node (lf 6912532487) (lf 5436399625) (lf 2023669) (lf 126459138850916))) (node (node (lf 7305658333200028598407) (lf 11879702695) (lf 5839151123) (lf 3326245)) (node (lf 10182981059645083369476) (lf 9002839869819446395028) (lf 140752589652184) (lf 3277179)) (node (lf 10403111055) (lf 35738221944865) (lf 132507057823917) (lf 126455112319016)) (node (lf 26391030841352) (lf 1925327) (lf 16577781975) (lf 26391030841352))) (node (node (lf 92919001325703) (lf 62126769446957) (lf 119311441748167) (lf 3178813)) (node (lf 5838659603) (lf 105565532782744) (lf 9003074085041039229124) (lf 15771762704)) (node (lf 319523) (lf 1630403) (lf 16175194319) (lf 117660629778496)) (node (lf 128105521225897) (lf 15906480325) (lf 140753999085758) (lf 128105521225897)))) (node (node (node (lf 2483200005) (lf 1417261) (lf 6510223439) (lf 3293443)) (node (lf 2951695233922430500872) (lf 106114751733905) (lf 120960977617050) (lf 3178845)) (node (lf 101715094462601) (lf 106115557187741) (lf 131407143526599) (lf 1597596)) (node (lf 99517413499013) (lf 6912794631) (lf 141303419347153) (lf 16107044948))) (node (node (lf 2617434119) (lf 15906218125) (lf 132505178579089) (lf 3293463)) (node (lf 10403111059) (lf 1482805) (lf 1576312652513886286) (lf 3309933)) (node (lf 14698373275) (lf 4362592315) (lf 909419) (lf 15301640227)) (node (lf 127004935774343) (lf 5369282568) (lf 2023651) (lf 15435915366))) (node (node (lf 1677795335) (lf 16040452263) (lf 51132995624981) (lf 3260711)) (node (lf 86321931657349) (lf 3422871575) (lf 6913040483) (lf 10470162448)) (node (lf 10335993998) (lf 35738289045536) (lf 15906676909) (lf 105565196386356)) (node (lf 128104447402149) (lf 1679437) (lf 17248985277) (lf 128104447402149))) (node (node (lf 92919001391241) (lf 62126769446929) (lf 972895731106496662) (lf 3309885)) (node (lf 118207768879251) (lf 8254890043) (lf 9003074083391570215076) (lf 92369177608216)) (node (lf 29140078370853) (lf 5704884293) (lf 131407143362735) (lf 12885778496)) (node (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 2105585) (lf 8560081976655523119240))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ba2edc5430bb5 0x12f423747c98736 0x16f416d47cb8742 0x67c19a82d185a2) (w 0x664168419f81ca 0x113c23845bd81ca 0x37c07081a48f9b 0xd141a3821c8f9f)) (q (w 0x1f4606782c4868b 0x175423e47d3855e 0x1f5e1cd84748fab 0x14023ecc0cf0229) (w 0x27227dc4fb0b72 0x3d408a450184ca 0x1f762e085f48fb7 0xb923efc5b308e1))) (q (q (w 0x113c23247e1855e 0x1f962ea84808fc7 0x40400a47e78206 0x170424147e981fa) (w 0x1b2432f447f88fe 0x1e7c2aa87968907 0xbbc176874a8cbf 0x1fb626f850c8fd7)) (q (w 0x1a4a3f7c6030bd9 0x173c3f747f18daa 0x182426b47f3865a 0x180419b85ec8feb) (w 0x1fe61a6821c8fef 0x13ca3fdc3490bf1 0xbac38147fd8b5e 0x8723ffc7eb0dfe)))) (q (q (q (w 0x20060c9819b0f76 0x17b2401c1bf00ad 0x1b5432148058c02 0x201e2e182d48c87) (w 0x872404c63b01f5 0x1e741a2480b8526 0x94412682e2901b 0x94615782c6849b)) (q (w 0x203e250854b0be1 0xb8a310c6210c7d 0xbc43a4463f8352 0x1d8a408c7eb0ebe) (w 0x1ac434c48138b9e 0x205610883cb0cda 0xdaa40bc2bb05a9 0xcb42f648198542))) (q (q (w 0xd241b8481b8b9e 0x844312866e903b 0x207e1a481648cdf 0x17b2410c5b109e5) (w 0xd7a411c3390b9e 0x3843b14825867a 0x8bc10e48278e42 0x20ae2ac85ee9053)) (q (w 0x113c233482d896e 0x20c62a585ee905f 0x842419c5b308cd 0x12d4411466d8cda) (w 0x117409c849e906b 0x40c3c387e88273 0x1fa63c287e888bb 0x4aa41bc27f06c1))))) (q (q (q (q (w 0x1fc4362483981be 0x1b3c30c483b8796 0x20fe0038669107b 0x210619283370439) (w 0xf2c003883d0d29 0x210e15782c2907b 0x211609a84af093d 0xd72423c2b90439)) (q (w 0x157427c435d8622 0x212e15782e29093 0x2136193833b0439 0x13ba311c6250c45) (w 0x213e23186258b5e 0x205a428c37d09ed 0x6140e9481781ba 0x21560c284f290a7))) (q (q (w 0x11ba42bc3830ef5 0x10ac2694859889e 0xdc4197834490b7 0xe0c231485d86e6) (w 0x218620e84d290bf 0x186630d8619000d 0x186e16385b308c9 0x218e12e825706dd)) (q (w 0x462432c13302c1 0x1bc1de486780d2 0x21ae1c1876890d3 0x11a2436c0eb0229) (w 0x6f410e486f8186 0x21ce21583be90e3 0x33c128487580de 0x20fe41f821090ef)))) (q (q (q (w 0xb8a334c6690421 0x1a541e548798b62 0x21ee18e821c8d2b 0xc8e19a83230439) (w 0xeea43ec7810e3a 0x4d424f487f8706 0x220e215887e9103 0xb1a442c27b10a5)) (q (w 0x33c38d4887819e 0x222e04281549113 0x1b8a446c2ad05b1 0x13e2447c06f00d6) (w 0x5ac38e48918abe 0x225625284629127 0x184e30a8613000d 0x11ca30ac13102c1))) (q (q (w 0x5e4443489781ea 0x1a4376489982ea 0x226e078811880d3 0x46244ec2af05cd) (w 0x16cc173489f80b2 0x32c08d48a188e6 0x229604380a69147 0x452320c6d30c81)) (q (w 0xd2c2fe48a7818a 0x2a404484429153 0x1e405248ab8146 0x22be05d815e915b) (w 0x172a458c059077d 0x164091430d861a 0xf2c3f886a89167 0x21445647f18982)))))) (q (q (q (q (q (w 0x22d613c8360915b 0x75a43dc32910f5 0x16bc28648b780de 0xd1245dc4731173) (w 0xcb42f5836d0abe 0xdcc14c8344917b 0x8d42f548bf86da 0x230e21783be9183)) (q (w 0x552462c0950151 0x15f410e48c7810e 0x232e22c847c9193 0x23361b9822f05a1) (w 0x233e18f832f0439 0xb4a468c85708cd 0x85610a82b9034e 0xdc2469c5af0a21))) (q (q (w 0xedc2c9428f851e 0x235e435846691ab 0xe4c29548d9889e 0x49a46ec56711b7) (w 0xb4246fc129004e 0x10bc1e048e181c2 0x2396469847291c7 0xb42473c133061d)) (q (w 0x70a474c0270052 0x17aa475c25d00a2 0xe6c23948ed8aaa 0xae412c882891df) (w 0xb6e1b982d505b6 0x20a62dc85c705a5 0x23c62dc85c705ad 0x1a047c3fd011d)))) (q (q (q (w 0x174c29246238c46 0x23d611a84fe91e7 0x165247bc06d0781 0x2540b248f9885e) (w 0x23f626f850e91f7 0xcf447fc5670bf9 0x240e26f85109203 0x13405149058736)) (q (w 0xc8410e40498092 0x9f43c1404d8662 0x242619e85f8920f 0x15cc45487f90bf1) (w 0xa6c1b947f98ba6 0xd2c2fc490b8652 0x15142f5490d843a 0xb6e196836d05b6))) (q (q (w 0x160a280c4190a01 0xddc1d845838a8e 0xebe1bb83ae8763 0xe421c7c375071d) (w 0x15142b2437586ea 0x154e29e85528723 0x6e22a8c53d0aa1 0x5d40c641b982ee)) (q (w 0x159629f856e831b 0x15b22b7c53f0ae1 0x1504270456d8a7e 0x63e0ba818e89c3) (w 0x1fda0c8c1750321 0x173442445718b9e 0x21262e688908fef 0x22f2448c3371181))))) (q (q (q (q (w 0x187c00348bd8b9a 0x185e30b80068c3f 0x842003c61d000d 0x199c108461d8cca) (w 0x84633582108ccb 0xf2a333c6910795 0x1a5c1e5466b8d26 0x1a4e34c83ca8d23)) (q (w 0x13821e5c69b0795 0x1ad427046978d6e 0x1a6636b85da89c3 0x176a34dc6db0bb5) (w 0x1b442ed46b58db2 0x1a0e36986828bb7 0x1a2232cc6d30cb1 0x1b4c36146898da6))) (q (q (w 0x1876369861c8d6f 0x176a333c6d30ccd 0x1b5431945db8da6 0x194636a86508c67) (w 0x1aea33cc6d50cf1 0x1b5430b46bb8daa 0x199636a86648c2f 0x18d2335c6d50cd5)) (q (w 0x1b3c32946358d9e 0x1976367865c8ca7 0x1b1a346c6cf0d19 0x1b2433a46c38d92) (w 0x1e36480068ceb 0x1a42108c6c90421 0x1ac434e46918d92 0x1a9635886a48d3b)))) (q (q (q (w 0x187a357c6b10d5d 0x1ac4349461f8d62 0x1a1634386848d27 0x191a32bc6870cad) (w 0x1a1c33146478d0e 0x18ae343862a8cc7 0x1a0231cc6870c71 0x1e3c00a46818d0e)) (q (w 0xf4e1e980148d0f 0x521bcc3790029 0xddc00a46b18e6e 0xdee1bd801486ef) (w 0x521e7c3cf0029 0x1d3400a43d987b2 0x1b263c580148d8f 0x52367c7850029))) (q (q (w 0x1e4400a46d18ee6 0x1b563c380148da7 0x5236bc78d0029 0x1e2400a46d98e0a) (w 0x1c163b080148db7 0x52374c6e90029 0x4c1ee40158e3e 0x3600683dc8027)) (q (w 0x1a5a008c01107b9 0x5ec27043dd82f6 0x1a5e2e7889089c3 0x13d238fc6031179) (w 0x20841614737830a 0xac441f474d830a 0x8f42f647618566 0xabc16247738722))))))) (q (q (q (q (q (q (w 0x1e1e1cd876a8f0b 0x17a23c4c27f06bd 0x17543fd47738ee6 0x1e360c282c28f17) (w 0x216a3c7c2ad05c9 0x984051479182d6 0xbc169482184b2 0x96410e82150572)) (q (w 0xb6c1b9836d0d2e 0x114c228883c842b 0x20f621583c08d2f 0x13ca448c42909a5) (w 0x30c2d782d102fa 0xe4245ec46908c6 0x17b416983fb0472 0xb1211cc5c30bd6))) (q (q (w 0x159c2c748c19066 0x8e42f585f70a96 0xd7c1b0833d0622 0x16142e7816b04f6) (w 0xcb42e782148473 0x72411c8775042b 0x19dc18c42398f3a 0x163c2a7890f8c3a)) (q (w 0x17541a085fd0ace 0xd7c1b0833d05f6 0x1ce415f816b04f6 0xa3410e49118f36) (w 0x3b430c42998532 0x245625b81529227 0x244448bc6030ee9 0xf2a11cc7970472)))) (q (q (q (w 0x45a488c4230852 0x4b248cc1d705c2 0x6c447e40b38166 0x134c40785949237) (w 0x245c1a782f6923b 0x1e4c11c81c90216 0x247e15c88e6922f 0x75a490c36f0532)) (q (w 0x249608c892385c2 0x152c2c785670be9 0x249e2e785d50bd6 0xb8c0c382b5107d) (w 0xd241b7492983aa 0xbdc49382691257 0x8e40e4810b122e 0x9ec1b042398f26))) (q (q (w 0xce43ba8893122f 0x8e611c8311065a 0x108c214869708c9 0x17408989278996) (w 0x14fc2c7492d80c6 0x5d40e9492f8a7a 0x31c41f493182ee 0x24640c08187035e)) (q (w 0x2112499c1d903ae 0x41c060493588b2 0x37409882bb08b6 0xc0c182849c926f) (w 0x1a5c31189331222 0x33406381af0356 0x10a4496891903ae 0x127626584c90846))))) (q (q (q (q (w 0x30c086878f05b1 0x1a4c35f8552821b 0x31c07886228f1f 0x246608d8119019a) (w 0x24ce07680c70229 0x24e6031805d0c45 0xb9248cc9331232 0x19bc31182b501da)) (q (w 0x61c0c081af0356 0xb9249dc1d903ae 0x24fe076893d856e 0x24e649f89391275) (w 0x16b418d812d060d 0x19b432283c70b66 0x1c2b784670cfe 0x6bc0d5810d0c3e))) (q (q (w 0x5f40c384ed0362 0x173c15f81d903ae 0x4b649c86cd127e 0x17e22d6c4a308c5) (w 0x152c2f546458baa 0xcf4322467f8b2a 0x24ee25088309273 0x11a24a0c4d30b2a)) (q (w 0x6bc08689270046 0x24b40ec81d702fa 0x173c33f810d8996 0x19fc21589408cff) (w 0x249e19e85fa8cff 0x152c2c785670cfe 0x24c449785cf0bd6 0x164a33fc6030472)))) (q (q (q (w 0x1274496c5fd0ace 0x16cc172449d867a 0x44425084651283 0x153c09685f10226) (w 0x4342ca85930a96 0x17540b585cf093a 0x4360b587770ef6 0x173c096c42b1239)) (q (w 0x5f416c410d821a 0x19fc086449d8186 0x43611c892f1262 0x1e2a33fc4a51121) (w 0x6c428848918c06 0x25161fd85ec9287 0x3400880130da1 0xc441b0871c928f))) (q (q (w 0x43419683391126 0x25260758480821b 0x252e03783830781 0x17e24a6c1af05cd) (w 0x1284232494f8c06 0x152c2c649518be2 0x2556215894a92a7 0x1dea4abc6031255)) (q (w 0x255613d89551122 0x256604980870145 0x9a44aa89570eed 0x8e611c810d04f6) (w 0x5d40bd84f10e7d 0xcb419c871c92ab 0x43413d823912af 0x8e60788912821b)))))) (q (q (q (q (q (w 0x164a489c06f0231 0xad42da495b8856 0x64430f865492bb 0x25862ea85fc92bf) (w 0x152c4b1c6030bd5 0x81c106828492cb 0x83617b82d0840f 0x17408c803f03a9)) (q (w 0x24ae303892a92cf 0xa142a886bb0ce1 0x22f2142c22507ca 0x224c42b833905ee) (w 0x5ac08581c91122 0x199c35c85508d77 0x14f411283e51127 0x25a4228885e92d3))) (q (q (w 0x25ae26984cf080a 0x25ac4b6c383109d 0x224a35dc10d0d76 0x24ac3cf48938a7a) (w 0x5ac3ba8269065a 0x25be112889292d7 0x24aa4b8c02109e9 0x4344b549738656)) (q (w 0x8942a8496b8d76 0x184c31880d692eb 0x25e62ff85f492ef 0x25f62eb897b8ae6) (w 0x81a4bfc0210235 0x13043f886ad0cea 0x16d40be888c840f 0xe1c4bb467589e2)))) (q (q (q (w 0xe94311868e911b 0x223427a8869030e 0x126424d867509be 0x3c44b28955040e) (w 0x46c08c80c3015e 0x173c20282bf00de 0x10b4212832d069e 0x13c2103c4cf09a6)) (q (w 0x17fc32246758a82 0x151c12f884092cb 0x90c43e85ea84bf 0x173c3c182850bfe) (w 0x5e42da42438a96 0x21a41c384e70c26 0x9ac2b2891b074a 0x126c34486b70486))) (q (q (w 0x154444986b90932 0x46c0578405044a 0x90e037811901e2 0x159c2b9891b0ef9) (w 0x1e0c2ff85d50bea 0x13bc1c38616850b 0x1fc426085410d52 0x2bc44684f489cf)) (q (w 0x187c19f866c90fb 0x21f40e581871252 0x9ac13884e70792 0x3c41218955050a) (w 0x109408d8119015e 0xafc103842d00de 0x133c20286bb021a 0x1442103c96b09a6))))) (q (q (q (q (w 0x91417442438b62 0x175424244e7848e 0x21f612382e28d77 0x752446c4df0b69) (w 0x213a494c17702ea 0xe94434496b8712 0x26060be820c90d3 0x46a4c1c0410a21)) (q (w 0x13c24c2c063019a 0xe2434b498789be 0x14324c4c46508d2 0x46a4c5c409081a) (w 0x263e4bb898d80de 0x260a4bfc06312fd 0xf944ba4983807e 0x264e19e82e29323))) (q (q (w 0x25c24cac4df09dd 0xfac27a4971830e 0x31c254499787ce 0x1a5434886190d46) (w 0x266e2ad83449333 0x14f44ba866f0d81 0x35e25180d6933b 0x1e0a4cfc7f30efd)) (q (w 0x13ba4d0c5ff0c06 0xc6c18349a38b62 0x269e1f584ee934b 0x35c1e584a512ed) (w 0x3c431180070c6e 0x35e08c811b01da 0xa1231bc5730bf5 0x26a64d084a11036)))) (q (q (q (w 0x81a4d5c4a10fe5 0x260a4d4c10d1352 0xc441ad49ad89be 0x1f124d8c33d135f) (w 0xcf419f866912ca 0x1864168831106b6 0x46c07680f10186 0x5f40e881870232)) (q (w 0x46a4d9c27104d6 0xb8c0e7898f08c2 0x16c42a0866d067e 0x1b044ba84f509e2) (w 0x9c413586230c3e 0xf1c434498f932e 0x1afc34486a50952 0x13d40d889750d72))) (q (q (w 0x18c4c2897f03aa 0x265c48980ed131e 0x42c17b89b312ce 0x81c08681c9057e) (w 0x1a264d4816b069e 0x173c2ff854b0bd1 0x434344874712aa 0xefa103c2070942)) (q (w 0x14f433a468980de 0x1a9605789768ceb 0x16d2434c42d0781 0x6c408d84e108be) (w 0xd6c17182ff039e 0x9ac336833f056a 0x17444d495584e2 0x25fc30f895492ff)))))))) (q (q (q (q (q (q (q (w 0x1dea4aac9851266 0x1c9c19c89550fde 0x128439f87b90f2e 0x266c49049558b9e) (w 0x1bc419c860d0bde 0x5ac0b487270ef6 0x1ef43dd84a112aa 0x7524aac10d040e)) (q (w 0x6444b3498f803e 0x19b4334861f0ca6 0x16d422884c092cf 0xb8c17f81b107ba) (w 0x1acc19f82b506b6 0x2614499891912ce 0x133c26984050f2e 0xafc0b5826b04e2))) (q (q (w 0x1b2248cc73f0f72 0x24ce00680130022 0x24643bd89730e4d 0x9a410387bd12aa) (w 0x18c0ec4207821a 0x7341734919830e 0x259e037892492ab 0x46408d803f0d49)) (q (w 0x2464037893103ae 0x2602352c207057e 0x25ce08d81d90186 0x25ca4c0c0eb08fd) (w 0x251a4b9c1c90216 0xf9442749478f02 0xe4c23f43e587c2 0xef44d4c0eb1337)))) (q (q (q (w 0x1bc1c1848d0232 0xb924d9c4c30216 0x150427749b585f6 0x15dc2fa49b78a7a) (w 0x26ee2ad85ea9373 0x1a924dec5cf066e 0x5ac14246a59366 0x1e2a142c6a5021a)) (q (w 0x1a940b5810d1342 0x17fc2f64285850a 0x25ca4d9c5cf0d4b 0x5ac1b0831100de) (w 0x81e142877b040e 0x17544b9c6070ff5 0x1a524e0c7bd137f 0x81a4e1c3a50d1a))) (q (q (w 0x81e08682851382 0x10434b80d708c5 0xe0c20f8425077a 0x1bc08c89851296) (w 0x1e9c39d82bf0f26 0x19b206bc2070f46 0x26f2142c26b04e2 0x4436a49c18bfe)) (q (w 0x27163d48013001a 0xcac4e3c2a51255 0x5a439187770dda 0x81c3d580d702d6) (w 0xd142fb40d7821a 0x17ea086c6070536 0xe1c1de42078692 0x246c20585108537))))) (q (q (q (q (w 0x133a4e4c1b109be 0x98c48649cb880a 0x27364de86450bea 0x273e10e88411375) (w 0x17e24e8c3390e59 0x11442d649d3869a 0x17f24eac6930b5b 0x103c22149d7882a)) (q (w 0x276e2a385f493b3 0x12124dec9bd0689 0x1b4a4eec0eb0726 0x277e3e380130022) (w 0x74a483c279120d 0x278e0be89e18362 0x19142fa82630b05 0x279e22d837893cb))) (q (q (w 0x27a61488095014d 0x15e44f5c34d0bed 0x27be04980a293db 0x1342434c06b10d1) (w 0x27c620f83bb0812 0xb9a273c4e706bd 0x13424f9c17702f2 0x272c26949f59316)) (q (w 0xd040da82e29397 0x27e60db82e693ef 0x19b4334861f0472 0x101c201850c93f7) (w 0xeea4fac9f5080f 0xab42da49fd8726 0x2806362856493ff 0x960548025014d)))) (q (q (q (w 0x11a2501c22b0319 0x1342502c38b019a 0x38416a4a07885a 0x57c130809c9413) (w 0xca44664a0b82c2 0xb6a194c609068a 0x40436342db8b9e 0x15542f448cd81fa)) (q (w 0x3a40078080941b 0x283e46f81270252 0x4362e985730219 0x1202508c3830779) (w 0x258a509c4870206 0x15e4026836b0b32 0x180c2fb4a158bee 0x286621584d0942f))) (q (q (w 0x1b1a50dc0790255 0x4040944a1d80f2 0xe5c2864a1f80e6 0x96c1544a218ad2) (w 0x242c1a2836c8553 0x49c023812a9447 0x289e04380aa944b 0x592514c55f0be1)) (q (w 0x234c3e44a2b813a 0x234e06188b28f93 0x28b606c80df0d8d 0x28be06f80790245) (w 0x16524dec9bd1429 0xa6442e4a158856 0x9a42c74a31863e 0x33c2324a338ace)))))) (q (q (q (q (q (w 0x28de1158892946b 0x233a45fca31117d 0xd241b685fb04b6 0xa641b44a3190ba) (w 0x28ee03588e29473 0x119a51ec27f0b25 0xe0c23446258c4a 0x290625d84ce947f)) (q (w 0x1266248849908c9 0x290e0bb817905c5 0x45241cc07d1071 0x15e42fd4a4582d6) (w 0x17ec1328164948f 0x292e2ff85e89493 0xb42526c44109b1 0x17d2527c2ef0336))) (q (q (w 0x2572528c5d30ae6 0x76c292495d85fe 0x29562bb85fa94a7 0x17ba52bc60909b1) (w 0xbac1684a598666 0xcc42f54a5b8336 0x201252ec55f0b9a 0x298619c8a5f896a)) (q (w 0x592531c3391009 0x1fc0914a65869a 0x11f4029848094cf 0x29ae035811894d3) (w 0x16d2536c0c30589 0x17345064a6f855e 0x29960808a64941b 0x169a538c0c3105d)))) (q (q (q (w 0x138c27e4a7384b2 0x23b62e688ec94eb 0x29a253bc4110bf5 0x9ec2c94a7988b2) (w 0x29f607582e494f7 0x29fe21f80890155 0x27b2540c33911d9 0x2a162ea8a838bfe)) (q (w 0xb9a4e6c5ff1399 0x5b43c44a8781d6 0x17c42a585949513 0x2a3619e83589517) (w 0x292a547c41d09b1 0x1f92525c5cd0aaa 0x12842f84a9188b6 0x66c06d82d69527))) (q (q (w 0xc141ac4a958ba2 0x2a6606787da952f 0x1b3a54dc7df05cd 0x1e74008800d0026) (w 0x247e1a5891e953b 0xa74148821d0646 0x36c07186ce953f 0x12041d689e69543)) (q (w 0x200a4f3c5d708fe 0x1b3a401c3ad0126 0x20fa551c0d901be 0x27dc173833f015e) (w 0xae41694aa585c6 0xa1c4054aa78336 0x15d414585a49017 0x11ca554c5ef109a))))) (q (q (q (q (w 0x174c2914aab889e 0xfac24883ca955b 0x14a62e98528955f 0xcc0d24ab18ae6) (w 0xefc08884d0834b 0x1e2e304878a9567 0x188a55ac84d0be1 0x1b6255bc0c901a2)) (q (w 0x1c4c00680110026 0x22be05c88ae9573 0x2aee2558459093d 0x17e20a0c30b0281) (w 0x17062e08abd8c02 0x1f7e07a87df05c9 0x8f455fc3090439 0x277a560c5ed0bd2))) (q (q (w 0xb124efc7c7001a 0x175446547618ec2 0x2b0e08081249197 0x49a562c14102bd) (w 0xecc2664ac78912 0x7fa565c46f1593 0x7fe03d8195052a 0x63a2b0c56109fd)) (q (w 0x187c32980f9129a 0x160a4a6c66d0cd2 0x11ca566c2650832 0x2b3e07c82e70086) (w 0x1442568c6930d69 0x2b4e0bd81770736 0x13ca56ac27b1261 0x5ec0ba8ad78706)))) (q (q (q (w 0x2b6e19c871695b3 0x2b7606d80e30d61 0x2b7e35880e50e2d 0x9e0cc80270401) (w 0x2a4e2278a9308c5 0x290a570c0e10e2d 0x3ac0944ae39272 0x2b9402c892895cb)) (q (w 0x49a494c73113e6 0x3ac572807715ba 0x136a494c92913e6 0x1d1c13c86e10882) (w 0x1cd43008ad51262 0x24a417782ed0e62 0x2b762e985f89253 0x290c569833d0e82))) (q (q (w 0x24a4243873b0c02 0xb9c07a873a9253 0x5e40bb8ae395c6 0x24a649486fd0c02) (w 0x1bf2572c1a11091 0x2b8e0bc817715c6 0x1d02573c5d30bed 0x1d1c574c63715a6)) (q (w 0xcf4322873b15aa 0xbb439887351486 0x1cea575cae305de 0x290c19e864515a6) (w 0x18dc19e8a4295a7 0xdaa569cad30e82 0x2b541348735065a 0x2b4c3a38aeb1262))))))) (q (q (q (q (q (q (w 0x17aa498ca43067a 0x5d4278854b15b6 0x1ce2278c5cf02f6 0x17b406184a10fc6) (w 0x191439d8adb149e 0x24c4398833d0b9e 0x2b8c278873f1486 0x152c18885f089e3)) (q (w 0x134c2ca83610942 0x24c613f843102da 0x27cc0758ae114cd 0x24c43708ad50e62) (w 0x180c39a85ff0e8e 0x173c494873d09e2 0xb540c9884695a7 0xc3a423c74505a2))) (q (q (w 0xb3c358821d0176 0x2ee3a281990326 0x1ac428b8521004d 0xb4c2e482bb090a) (w 0x200a013c8470176 0x210401340bb80ea 0x143c3a0857d0176 0x1cec2ea85fd0ace)) (q (w 0x5dc56986fd01ea 0x27cc075817b0e8a 0x290c56a8731067a 0x17fc3a389310dc2) (w 0x1cf427886030e6a 0x1212013c5cf1252 0x2b7a187c5cb0a3e 0x173c166830f08b6)))) (q (q (q (w 0x66422d86b0859b 0x7fa187c2d9061e 0x1ac410e85170a42 0x172415d82b9090a) (w 0x2ec42082cd061e 0x159c28787410afa 0x3d439d85d50bfa 0x1b8401382ef0dfa)) (q (w 0x2b5419e87311262 0x1d1c4f980eb1486 0x5dc30185ff0e6a 0x1cf42e7817b0e8a) (w 0xe3a013c4f11252 0xbbc53341ff87ee 0xc3e2b38960859b 0x10b426943f7867a))) (q (q (w 0x21ec1a2828e89e3 0x1cca147ca231216 0x1cfa28fc0271132 0x14863058a0d15b2) (w 0x20c2358c4b50e2d 0x176c34f46e18622 0x119c24a83e7094e 0x16d4261820f08ca)) (q (w 0x176e227817b02f2 0x1cc61fe823f0721 0x17b42f781550b9a 0x5d40bc82c30622) (w 0x30c30080270e66 0x1ac429087170bb6 0xb9c0758ac68a43 0x176e235817902ee))))) (q (q (q (q (w 0xc5c33b86830685 0x8141798a43069e 0x5d4161820f0412 0x148401387330bb6) (w 0x8160bc851f0dfa 0x1254252842315a1 0x1d0c10784cf09a2 0x1a6433f86908413)) (q (w 0x83c10484bd0976 0x17fc57442098e86 0xcf41a982090e8e 0x81417887351486) (w 0x16d40ba85db0586 0x147c37e817b02f2 0x9c39985210e7a 0x5e4163417b889e))) (q (q (w 0x30c013873302ea 0x15e4026417b82f6 0x5ee0bd8738840b 0xd82104c2350721) (w 0x1f4095420f82d6 0xc4449d451f85e2 0x176e1c988b08a43 0xe3a33bc0c304a1)) (q (w 0x24e442540338066 0x1ccc0bd873b02ee 0xccc476417b804e 0x1ac6199882c8d07) (w 0x5ea37ec0590781 0xd4c48e47178c06 0x1c5c39a884b06a2 0x2b64188873f0b9a)))) (q (q (q (w 0x5dc3a3842b0586 0x9c399817502f2 0x5ea013c5ff0e7a 0x1ce40bd80270c02) (w 0x5d62c58990804f 0x18da0bbc60314b9 0x183435841798bfe 0x18de2ff8a8082f7)) (q (w 0x2aba05dc1090175 0x174455346b18a7a 0x1cce1778a948e2f 0x1e3a39ac58b12d1) (w 0x17544f247398a7a 0xa3e303828e8e77 0x26f239ec5cf139d 0x14c4554473f8c0e))) (q (q (w 0x112c1e684488e83 0x112e15d87328893 0x27321f2c3e307c9 0x173c39f47338baa) (w 0x1d0e19989208e7f 0xf2a3a2c18504a1 0x1cda3a3c4a3094a 0x14863a6885f0a42)) (q (w 0x17bc3c7c73102a9 0x2bc4c1883e9007 0xb1c161824705f6 0xabc42582e703a6) (w 0xb0a41fc0270362 0xabc41f81d30446 0x64163483f8362 0x14fc41fc2af107e)))))) (q (q (q (q (q (w 0x137c0d881d51236 0x21ee1ee85b4908f 0x17d244cc18b058d 0x1814526490b8c02) (w 0x24a625a871c9243 0x1d1a49dc4af1045 0x9c42f8467156e 0x115c077847292d3)) (q (w 0x135a4dec39b1323 0xbf417149cd8916 0x21e428749cf85f6 0x27961cd850c90f3) (w 0x3d408b49f389be 0x290e3018adc9447 0x2962499c7bb1265 0x16bc2324a4d8c06))) (q (q (w 0x2a062d882c694bb 0x12fa504c2ef1411 0x13ba54ac66b0d52 0x2a9e2d783810a9a) (w 0x2aa62ea84590909 0x2abe07b82b705cd 0x34a569c24f0add 0x2b5601386130c62)) (q (w 0xefa56cc2ef158d 0x2b6e1ca8859080a 0x64256fc2210321 0x31c4af4ae18c9e) (w 0x45c11080cd019e 0x9c03781d703aa 0x286e0718a1a92bf 0x2322571c57d0bf9)))) (q (q (q (w 0x23262e9852b0a8e 0x13cc277822b0aa1 0x3e456a4ae98b5e 0x17c2575c0f501ee) (w 0x12cc26c4aed896a 0x93c2c94aef8876 0x89439c4af1848a 0x2afa579c58d0b26)) (q (w 0x53c0a882610476 0x3ea11dc16102be 0x98617282e3007e 0x2afe028805508fd) (w 0x11e023804b08fd 0x323e8c2b10fa1 0x133a57ac43d086e 0x184a57bc4d107c6))) (q (q (w 0x9c0034613804e 0x185e0138616800f 0x188a34bc0270d2d 0x9c30c4623804e) (w 0x187e013861e8c33 0x19ba336c0270cd9 0x9c334466f804e 0x1876013861c8cd3)) (q (w 0x842332c0270cc9 0x9c4c44211804e 0x205601388149313 0x243a142c0270509) (w 0x9c4cc490f804e 0x25de01389769333 0x8e24cec0271339 0x9c4fd4239804e))))) (q (q (q (q (w 0x2a960138aa493f7 0x2ada3b0c0270ec1 0x9c4a64ab7804e 0x187c33081b8804f) (w 0x2be634886a2929b 0x1d4257dc61f0cd9 0x195257ec7a3030a 0x2b4257fc18f0c3e)) (q (w 0x2b462da8989092a 0x4c00680110db5 0x188c1e54b018f66 0x12dc2578ab89607) (w 0xd8419f8284960b 0x16c42874b0786b6 0x12742324b0985ce 0x1ffc13481b103a6))) (q (q (w 0xd3c227836d06de 0x170c250832d0b9e 0x175438486030e0e 0x290c387894f0fe6) (w 0x614163449d8692 0x8161028a168fff 0x1c82585c5b70bd1 0x8f40aa4b0d819e)) (q (w 0x11c0924b0f847e 0x7c57f4047820a 0xdba588c2c3058a 0xf72589c23d046a) (w 0x2c561cd839d156e 0x1a5258bc0af15a9 0x2c0a58cc4bd0976 0x6a446d4b1b86fe)))) (q (q (q (w 0xabc07a82e491b7 0x186e0c2861a963b 0x2c7e2a285cd0bd5 0xf4427b803309f1) (w 0x14aa019c5490a8a 0x19dc0914b218352 0xb9442580eb039a 0x149233bc059055e)) (q (w 0x7bc5294b238a5a 0x148a529c5490a8e 0x151c592c52500aa 0x3843894b278a92) (w 0x2cae070872c9653 0x2cb62a285cf0bd5 0xb8a597c1b103ad 0x17d2598c2af0362))) (q (q (w 0x2cd62a38b338baa 0x2c7c250861b1265 0xf6c1eb83d10bde 0x1b459743db8a8a) (w 0x33c08b461b84d2 0x2ce61be8468966f 0x17ea59dc5470bf9 0x2cfe1a48b3d8a8e)) (q (w 0x1e743b780cf07b5 0x40434343db965a 0x2d0e199872c9683 0x180c50b85b70bd6) (w 0x2d162a383490a8a 0x2cb25a3c7cd0f39 0x25825a4c32d0c06 0xe6c1dd4b4b8a8e))))))))) (q (q (q (q (q (q (q (q (w 0x2d3e59381c2969b 0x2d4617385b3112d 0x69627c81a509ed 0x1e725a7cb4f0a49) (w 0x174c50b4b53889e 0x2d5e064879c96ab 0x48a5acc5d30bf9 0x38c3434b5b81be)) (q (w 0xe0c3dd4b5d81b6 0x15242a38b4e96bf 0x1e725a7c5d30432 0x6a44644b618706) (w 0x86c10b8aaf16c7 0x148456a4b658a92 0xe0c227846716ca 0x2d96037806700c2))) (q (q (w 0x168c25088230e59 0x2d1410b82a7169e 0xcf45734b678432 0x2d9c42f85b305c6) (w 0x6a40e981850ede 0x2d943d485d70a56 0x168c13485490a8e 0xa9c5a7852d0f76)) (q (w 0x1d6c10c8b45042e 0x2d945b181d696cb 0x1d6c13485490436 0x168c4ed4b63842e) (w 0x85c1538b630a36 0x1e745a78219168a 0x174c41285fc8a37 0x2d143c0854704d2)))) (q (q (q (w 0x3ac07082cc904b 0x6a442582e90ede 0x174c2fe8525067a 0x1cb438985490a8e) (w 0x20940b6816b0dee 0x209628d8b450f02 0x23225a7c39310fd 0x1f1c1c1842b13fa)) (q (w 0x14bc29881e30f76 0x86c10b879d104a 0x20963d9851b0a92 0x8643dd880109f1) (w 0x20062a485450436 0x1a1a4fecb290e59 0xb4439680e501ba 0x17f419e83590622))) (q (q (w 0x1e0413485470ba6 0x76c0f081bf168a 0x250444b4b298a36 0x2ca44794b6381ea) (w 0x2bb2479c5490a8e 0x6a439685250b6e 0x151c1ac884b0622 0x1e0413485490a8a)) (q (w 0xcf45ac4b29968a 0x1dba5b3c54716cb 0x2d9c41288f31652 0x48c53887a891e7) (w 0x44426a8713090e 0xe0c43f83bd083a 0x1cb407584b50f3a 0x1ea2088c2af05ca))))) (q (q (q (q (w 0xddc38983ad16c6 0xe4c2de80dd01c2 0x4443b782d10e5a 0x151c529852b0726) (w 0x78c0fc88250a92 0x14bc3dd835f03ee 0x146c47983590622 0x2d143c08b6704d2)) (q (w 0x146e576872c8223 0xd6418881110b6e 0x2d9c41282690a8a 0x1cb2088cb450f02) (w 0xb62412c3111412 0x45406182d503d6 0xd4c412871301ea 0x7ae5a287810622))) (q (q (w 0x2d4c08888ef0f81 0x23ba479c5d50f52 0x2412504c79d089e 0x17543d488f305c2) (w 0x4443e085b71002 0x5ac28d87b29003 0xd6418888250e26 0x9a42a2880106be)) (q (w 0x2d143c085b70b86 0x16d424d86988a37 0x6dc30c845708e2 0x84433484df05ce) (w 0xb8455244718a76 0x6240c5847101f2 0xd6416182c5067e 0xabc4fb82690a76)))) (q (q (q (w 0x2d143c081110f82 0x84064861888e3 0x128456787e308c6 0x19a43ce85f1089e) (w 0x11c418883150626 0xabc4fb85450a76 0x2d143c081110f82 0xc44549879c88e3)) (q (w 0x13dc0be837d0586 0xabc23887bb09f2 0x17543d4851b0ede 0x11c62a485450b6e) (w 0xca28dc5cd09f1 0x288433348018b9a 0x182c25387c70d3e 0x256a479c53b0986))) (q (q (w 0x14ec40a88930ad6 0x294e08887c104d2 0x101e1cb84070775 0x137c47987b314a6) (w 0x17bc1f581110f82 0x119c23484510942 0x151427984ef0582 0xc4408887c109be)) (q (w 0x1e043ce8313062a 0x1e741c188f3968a 0x2cea529c8010f76 0x294c1ac8a71867a) (w 0x2d143c0847104d2 0x12d430085ee94a7 0x29c41ac83110e5a 0x2d143c082690a8a)))))) (q (q (q (q (q (w 0x3f40cc86869527 0x2a342388b3a9653 0x2a365a2878104d2 0x2cee481846d05d1) (w 0x2d8a5a9c5cf0edd 0x20940f587130736 0x8020f5c1110f82 0x1c4c1778123059e)) (q (w 0xab417280eb01ea 0x1ea45468b5303d6 0x1c4a167ca530ede 0x1a1c06180771446) (w 0x7d40f688e905a2 0x29c4167482580b2 0x2d4c0f582bb104a 0x11c43d48a8d0622))) (q (q (w 0x48a0f5ca530ede 0xb3e17780e10206 0x1c4c0b5890b0f65 0x1e042a3872d059e) (w 0x29c41af876f168a 0x11c45a2878104d2 0x1bda0f5c1eb14a6 0x1a1c389807502ce)) (q (w 0xb4439680dd01c2 0xd641af831111d2 0x7ac0fa81ed14e2 0x9a42388a530ede) (w 0x29c20f5cb450f02 0xc5433741ed8baa 0x188c34741f58626 0x209630b880888e3)))) (q (q (q (w 0x13e43d489050f75 0x15242a285b70baa 0x185c1cd880894a7 0xb8c2d882b70a22) (w 0x4443e0833d05d2 0x1f261cd87c89013 0x1bc52988090bf9 0x75c0be806100ce)) (q (w 0x9a42a381b103a6 0x7ac08887c10eb6 0xe8c07c88e483d7 0x184033880891cb) (w 0x1f0413481b1165e 0x6c43e448098222 0x29c60b5835e94a7 0x9a459e833d1012))) (q (q (w 0x14d2404cb450f02 0x5b437b82a3163e 0xcf41ac835f0622 0x2d143c08269167a) (w 0x7ac404875b0222 0x202606c86868a6b 0x1e04546c26906bd 0x3f45334b69968a)) (q (w 0x50c0af4b6b81b2 0x24c08080a50246 0x53c2f2814c96db 0x21406f8a6702ae) (w 0x2dac5b68687115a 0x5ac389872d0886 0x130c3c083d707a2 0x5340ab8a668bcb))))) (q (q (q (q (w 0xc44456808501be 0x110c5b683610d0e 0x9a41eb83d116d6 0x7dc2f284c30f02) (w 0x168c15582a703f2 0x8645a281eb0a6a 0x3d45044b6d842e 0x2db438981ed0f52)) (q (w 0x17945b481110f82 0xaac15381f903ee 0x14d42d182170432 0x7ae3968b4503d6) (w 0x1eca155c6530cd1 0x2cba29ac1eb0c02 0x1f0413485e580de 0xc4458f4a098222))) (q (q (w 0x2d143c0826906b2 0x2da62a38926963f 0x90e0d8824305c5 0xc442f585b71525) (w 0x2da4134854506b2 0x1ecc29a8b450f02 0x40c23f41eb83d6 0x2a4e03781d88a6b)) (q (w 0x13e20e3cabf038d 0x15242a281e303b6 0x19bc3664abf83d6 0x121c1cd87a896db) (w 0x2c7e5b48b1e96df 0x85c0e482a70c0a 0x2afa5b8cb450432 0x1eec5b8875b0b9a)))) (q (q (q (w 0xe6c0e387a8957f 0x2afc4818b6f038f 0x1f040f581a90432 0x180459a4abf8222) (w 0x1ecc55f848b166b 0x8640e3890296df 0x4443e081eb0352 0x20043dd41c796de)) (q (w 0x28243ad41c7838e 0x2afc38981c703c6 0x2c7a0e3c1eb0f66 0x85c0f182a70b46) (w 0x78e5a281eb0432 0x2002153c17d0585 0x23cc3dd41e383c6 0x15ac40a45a383c6))) (q (q (w 0x5b40b580709003 0x185c1b083c10c52 0x1a5c22985a3084a 0xe7c27989690316) (w 0x9a429d81c90706 0x23f420584df0f3a 0x2d143c081c71206 0x4443e081e30f76)) (q (w 0x214c3ad81eb0352 0x1eec0f581a904d2 0x173c2f841c783c6 0xb440618a3f0942) (w 0x78c3dd879d0a8a 0x76c0f081c70ede 0x71c3b789d103d6 0x7ac0888219038a))))))) (q (q (q (q (q (q (w 0x7160b589fc8223 0x11d20e3c24b1029 0x76e215839b1566 0x23020f0c17d0591) (w 0xab417141e3819e 0x151425a85e883d7 0x40c46f89e68433 0x11d602783b0873f)) (q (w 0x8e22d1c607167d 0x5f427f48df80ca 0xb14113866891e7 0x194087823904a2) (w 0x45247ec2af0a76 0x280c277496981da 0xad417149fd89e6 0x1f1c2d187809407))) (q (q (w 0x33c1c188c09413 0x2afe30f82849567 0x2c7e0c3838b09e5 0x6ce0d983a31205) (w 0x59c3d984410ded 0x17fc3e3490382d6 0x2da41ae83da967f 0x1d6c22086f704f2)) (q (w 0x2cfc2d38a091206 0x1f1c08885450a8e 0x16dc4ed435d8e26 0x1ecc26984a10bd2) (w 0x169c20e890306ba 0x4442a28547167e 0xd763898a090f8e 0x10941c089a709a5)))) (q (q (q (w 0x2da630b86708703 0x1bdc0358b610781 0x17d25b0c41d0882 0x1ecc26984a11616) (w 0x107448187bb16c2 0x2cfc2d285a70a66 0x151c3e38a0906ba 0xd7638981110a8a)) (q (w 0x15142e7833915d9 0x183c5a183da9207 0x2c2e03783c09413 0x240e39689030edd) (w 0x2cfe33481af0c31 0xcf45b0c27b06b1 0xc445048b3d0f02 0x1d6c1ae860107b6))) (q (q (w 0x3d43e643db8e26 0x2cf65a587a89413 0xcf40d88ae70f81 0x3d42a387df1536) (w 0x2b9e0d887c08fbf 0x1f7c3d44b4b85d2 0xf6e1ed87b28fbf 0x2d2e2e980f51695)) (q (w 0xc5442984a3038d 0x173c3dd876f0f3a 0xc4417d85f10b9a 0xd8457b84a10846) (w 0x14ec0b584cf09a2 0xf6c3ad87130a8a 0x17543ef41c786ba 0x71c3c08603142e))))) (q (q (q (q (w 0xcf43ad87130a8e 0x2d0c1a4836a838f 0x4445a4860305ea 0x3bc079862286d7) (w 0xdae1b5878081df 0xf6c38981c714e2 0x94c115866c838f 0xad4488850f0b2a)) (q (w 0xb9c30f86230b62 0x18c02e81d3155e 0x12ec07a8b2f0362 0x17542e987a90f82) (w 0x14ec2a3833d0bfa 0xd741ed875b0e26 0x2d2c2fe41c7838e 0x17f23efc5470692))) (q (q (w 0x1ea42ea8b438692 0x71c53887810fbe 0xf6c3ad87130a8e 0x71c13d836a838f) (w 0x1e720e3c35d0eb6 0x1ea21b5c7131412 0x1ecc1b583db966a 0xdac0f687a88fbf)) (q (w 0x2d2e13b8358966b 0x164c5b7c2250b19 0x2dce1be882e96e3 0x2dd62a385d5142d) (w 0x1eea1b5c36b0f51 0xc4c5a948839106 0x108c18888150be2 0x9dc13784a10946)))) (q (q (q (w 0x133c2688af706b6 0x151429d816b14e2 0x2cd438987df06ba 0xd245ba47df8f3a) (w 0xdac3ef878115ef 0x1f7e067890286d7 0x1a4634886a3094d 0x20bc3f1840907ce)) (q (w 0x14ec3ef8aab0932 0x1c4c07a87b306d6 0xf6e3d983db0f3a 0x1862351c4a509a5) (w 0x46406380cd007a 0x2c6407a87db112e 0x1c4c1b5853b089e 0x17c425087908fbf))) (q (q (w 0xd6c18885450b9e 0x1c4c0b5835d03da 0xc4c47e811a9207 0x240c3b780cf0fb2) (w 0x7b41ad835f04de 0x5ac33f87df0f52 0x1dba47ec35d0e26 0x1c4c3f180cf1692)) (q (w 0x28c0a4815e9207 0x1a1c04980750212 0xbac49b85f10b7a 0x71c08885450b9e) (w 0x173427f41c78666 0x2d4e2a48545166b 0x13b42c6840d0fe1 0xdf45a987bb0712)))))) (q (q (q (q (q (w 0x94424c846902fa 0x1ea40e3876f019e 0x131c39686f71206 0xdac29d81690992) (w 0x23f43c0835d0e26 0x2bdc3d441c787b6 0x1e040e3867f0fbe 0x71e1ae83db11fa)) (q (w 0x3d401e803b16a1 0x12844e885f086bb 0x151421484d306d7 0x71e0e3879c87b7) (w 0x196a097c303025d 0xf8c2ca43038cca 0xc0e18181b88e27 0x71a3efc9ad1555))) (q (q (w 0x12d452c48fd9656 0x1cc56149038c1e 0x90e1cd8242935b 0x296617686091039) (w 0x242c39685b70431 0x8663d985470c02 0x2b623d9c4b509ad 0xe0c3a64af781c2)) (q (w 0x5fc5ab802696eb 0x1e14161801f030a 0x2aba5abc2af0a76 0x2dde3e080270362) (w 0x1f3c5a98b730f39 0x1f3e0e382170186 0x2c9e2918b27075d 0x174c16c89e30f81)))) (q (q (q (w 0x1cb419c85fd0b86 0x173c10c8547038a 0x89c4f049e38ede 0x12ec5b388150f82) (w 0x24742508423099e 0xd841ed83110be2 0xcf419f834113c6 0x173c10c85450a76)) (q (w 0x2b524f0c27b0ede 0xb9417482b7035e 0x1f8c231802115d6 0x17c4250879d089e) (w 0x9ec4f083590622 0x173c0e3810b0a8a 0x274459649e18ede 0x1dbc4f087c70bfe))) (q (q (w 0x2d024f1c75b13c3 0xb3419c8b6b0b7a 0xbbc10c81c50e5a 0xdac26741c5838e) (w 0xdae10c85cf0a8a 0xdac25e84bb1029 0xd6c1238277067e 0x173c1ed853b06c2)) (q (w 0x2ca4168436b8432 0x2a40498b5d059a 0x17c425084d3083a 0x1fc0e2836b0622) (w 0x24c43ad86f705de 0x4442a285cf13c2 0x1f1c10c876f038e 0x714269436b8f02))))) (q (q (q (q (w 0x17a420e84a1088a 0x151c2e785ff0b4e 0x4442a283d707a2 0xdac4f182190986) (w 0x1dbc5a4876f0f02 0x1f3c3a287ba838b 0x2d5a1b5c75b0186 0x7141ac833f0682)) (q (w 0xd4c53e8ac687b7 0x86415784c3038e 0xbcc235836b07b6 0x1d6c13d872d057e) (w 0xdae3e38781038a 0x133c26884230e8d 0xf2a1edc2190a76 0x19fc1ed84bd0976))) (q (q (w 0xc4c1a0879d0cde 0xdac1b0835f062a 0x71429d878104f6 0xdae10c87c70eb6) (w 0x2a6c1edc0f90c31 0x2d141b54423955e 0x111619f866886d7 0x2dda2d1c5a306d5)) (q (w 0x14ec19f834116ce 0xd640e5884a8b7b 0x60c0c2817f0b7a 0x17aa2dec2af0586) (w 0x1f3e2ff85f50b6e 0x168c3c085bd0622 0x15142a3875b06d6 0xb845a3436b838a)))) (q (q (q (w 0x9dc1158a148b47 0xd042d184230cd2 0xb0c00f853b067e 0x7141578219058a) (w 0x15341c483ec8847 0x176434a87471222 0x137c22785b50f96 0x19b40dc808301aa)) (q (w 0x186432d862d0c62 0x185c30986230c3e 0x9bc07c80f71622 0x212c172827704fe) (w 0x42c29d842306b2 0x7c1b581c9038e 0xabc10c82c50586 0x174c5934083838a))) (q (q (w 0x15241eb85470a62 0x8840b6828287db 0x185c1ac835b0ce2 0x6dc3eb80f705c2) (w 0xfb43e089f70f92 0xb0c00f80830f8e 0x714157846b058a 0x20e10c836b0392)) (q (w 0x1d1c30f80d108c9 0x27dc3e5866f0cda 0x113c15782190a76 0x108e244812887db) (w 0x232455681e703d2 0x3ac07b83ed0f82 0x21643e68acf0726 0xc54189879d089e)))))))) (q (q (q (q (q (q (q (w 0x86c2a382170106 0x11ac26181c70a92 0xdac10c81c5055e 0x444301881c8107) (w 0x71c041878105e2 0x22340c7408386d6 0x187c329869908ae 0x14ec33686690422)) (q (w 0xd84264859483d3 0x239210dc2770456 0x1f040f485a3836e 0x72419f834116ce) (w 0xb1400f84bb06d6 0xabc16187c70436 0x8640e280830f02 0x15344b580d483d3))) (q (q (w 0x184c5888b190c62 0x131c07c80f70c32 0x86c0f4835b05ca 0x71c085853b0f8e) (w 0x1e04041836b0392 0x86416282c3003e 0x17ea0f4c1c5055e 0x86e2a3833d0bfe)) (q (w 0x3e407b8b690505 0xb94122822102da 0x86c1ac835b1096 0xb0c00f81e90b0a) (w 0x7240e282af058a 0x7a610c878106d6 0xd041a9867f1029 0x220a10dc2190a76)))) (q (q (q (w 0x1f042e985250a5e 0x6a407b846d07da 0x151c10d884b05ca 0x12ec25e82af0a92) (w 0x1e7418983150432 0x86c3e787c68437 0xc443ce844f159e 0x15142a3878103d2)) (q (w 0x20c1b581c5055e 0xd2430185fa8107 0x20e2a38083038b 0xd6442581cb0585) (w 0x1c31e41cb855e 0x2bc00f800784c2 0x1f8442582c3007e 0xb3c3b782af0f0a))) (q (q (w 0x5b439686f700fe 0x8640e3810b06b6 0x7a604187a903da 0xf44091802b071d) (w 0x20c59e402b838e 0x1f1c29687ba8437 0xe4c1de88730706 0x1f042eb852b0a4a)) (q (w 0x15242a381a90362 0xa0e04187a90432 0x10b42258b5f0781 0x1fc03b86f70d0e) (w 0x8640e3805900fa 0x16ec2268950859f 0x2a0442a436b8a8a 0x15421f6c1850706))))) (q (q (q (q (w 0x107c35e866915e2 0x114c34b84ef0c32 0x226423384a50b5e 0x2d4c3dd8383147e) (w 0xabc425825102fa 0x1a1c01b838f03da 0xf4406180df01b2 0x20c3d481c70a76)) (q (w 0x1e743968313062a 0x11a22dec7810432 0x185c25080d1070a 0x3ec098863b02a2) (w 0x18b605681c70216 0x15c455847b12f1 0x151c0b686f70126 0x864261811107ae))) (q (q (w 0x20fc0ea447b8f02 0x22f231ec18509be 0x17542e546538706 0x1ea42a4845b0576) (w 0xdf45a946718106 0x2c5c51f84690f76 0xb2c17282e3007e 0x1dbc0e3810b055a)) (q (w 0x217c1c187fc8597 0x5f40d187bb0d33 0x128400b82cb05b2 0x15143b785cf0be2) (w 0xeb457382e28597 0x15242e58485055a 0x24f23e4c0830f52 0x118c1c28ad5162e)))) (q (q (q (w 0x71c085844d06d6 0x1dbc2e785f10942 0xed4231436b8a8a 0xdac2ea87c88f97) (w 0x19c41658687006e 0x1ea40f688fd0b9e 0x2b52165c76f0106 0x1d6a1b5c45300c2)) (q (w 0x27443b742cb8596 0x71c45982828f93 0x1840338abe8f9f 0x7540e982b5056e) (w 0xb440be87cf05c6 0x20c3d481ed0a76 0x1dbc3e482cb1656 0xb2e3c0875b038e))) (q (q (w 0x1f260e380df1011 0x1f242eb83ad0a55 0x2cc40d487cf0f82 0x1cb417981ed1096) (w 0x15242a382cb057e 0xb2e3ad80830f52 0x1724343804b0909 0x174416a86710b86)) (q (w 0x48c16888e9034e 0x1ea410b832b01c2 0x1cb40e382ed0106 0xd944ed41a78596) (w 0xa0c3e086770bae 0x71c19e884b1662 0x1d6c10d80830f52 0x1e7416581a70ede)))))) (q (q (q (q (q (w 0x3841678122834f 0x85e0d381c705de 0x1514299819d0a35 0xb04279421b8a92) (w 0xa0e42f8a3f0b5e 0x110c10d87bb0706 0x2140aa80ab0942 0x130c08883d707a2)) (q (w 0x71c03e83110432 0xb2e2ea89788437 0x1bdc0b687890f8e 0x18b42a386870436) (w 0x1f84425803f0622 0x7a42de87a903da 0x1dbc0d382190f02 0x63a10dc083042e))) (q (q (w 0x32423382510706 0x193c1308003016a 0x914332861d0c76 0x1dc561847b06be) (w 0x1f8442581a90436 0xabc18a83130b7a 0x85c3b781e903da 0x1ea40e3810b0a76)) (q (w 0x1e040d381c90106 0x6a442540b58e5a 0x5f41b481fd067a 0xabc16282510622) (w 0x44406187c900ee 0x13fa088c1c705e2 0x1eec2db803303e6 0xf041c98383090a)))) (q (q (q (w 0x1a1c216845b077e 0x1f403f80770dee 0x444015812300b2 0x15242a282170ede) (w 0xbc410c80830f52 0x1cb40d381c7016a 0x1ea40e381030f3a 0x34430c402b8106)) (q (w 0x20e02181d68067 0x2d620684050b25 0x2c5a088c1670f11 0x113c3e6846f0082) (w 0x640c381d8834f 0x188c1d18472830f 0x269c23141c781de 0x159428741e98712))) (q (q (w 0x85e24a85b483db 0x129a10cc3a30fbd 0xe0c233421b878e 0x20a167c44f04c3) (w 0x3bc311847300ba 0x26dc24889988107 0xe0c42f839d07ca 0x1024066844f1296)) (q (w 0xe8e2e78a6086cb 0xf2c1e3c38908c5 0x2abc29f8b0287a3 0xb3a1ebc1b11236) (w 0x1f34227889706ca 0xe8c3a9436581ea 0x1024311885f0e8e 0x3d43e6844f112e))))) (q (q (q (q (w 0xb3c38c80c7019a 0x225c1ce83650eb2 0x254c3c142cf889e 0xd962e789b30be2) (w 0xf964ab85cf0fde 0x12f408a80ef0e8d 0x11ee2278465098e 0x174239804303a9)) (q (w 0x12d44e640f381e6 0xd24521451b8c1e 0x15162c687c48a77 0x151e07a806f022d) (w 0xf161e283c3097d 0x1d1c23183e109a5 0x188c56f80f28a93 0x12fa041c6570106))) (q (q (w 0x33406380830d66 0x11cc20482bf059e 0x2824248844f01ea 0x131458540f38a8e) (w 0x28242a3846101e6 0x16f635a85b481e7 0x14ac16a857d0645 0x174c2da81a9055a)) (q (w 0x1df41ee895f09c6 0x12fc24d839b073a 0x1dec38e85d105ee 0x10241c980c30216) (w 0x20c3598a0908e6 0x151c06680c701ea 0xac22782bf059e 0x5f42e782d68c5b)))) (q (q (q (w 0xab415a828503b2 0xe741ee861f0b6a 0xf2424d806f0736 0x42c31682f7097e) (w 0x282423984090186 0x31c07a80830d66 0xafc1678547019a 0xdfc1e5462d889e)) (q (w 0x11cc204877f0c77 0x33406380f50106 0x118c15f82cf0a8e 0x282425d844f01e6) (w 0x5ac48940f38c5a 0x3d431680f30ce3 0x1c9c28d87ac81e7 0x102424884be8c5b))) (q (q (w 0x31c04186b308e6 0x19de22782bf019a 0x9cc0ec8229013d 0x126c2da82b50cda) (w 0x6ac04884bf0792 0x257c317864b02e6 0x4641ee86170c3e 0x1bc1cd83b3073a)) (q (w 0x11cc204867708c6 0x33406380830d66 0x2461a7844f057e 0x75a04fc4d50f61) (w 0x1d1a114c1d515be 0xd0a139c4a1133e 0x271c3e2462f84a6 0x1cac37a8af30656))))))) (q (q (q (q (q (q (w 0x4641e581690a7e 0x118c037837f0766 0xd3c04884bb04e6 0x11cc204808301e6) (w 0x151c06680c701ea 0xb3c15f844f1412 0x11cc1da81168123 0x131c00e811a81e7)) (q (w 0x113c233846508f6 0x119c07a80f284e7 0x3cc233447b889e 0xce416a40f3889e) (w 0xf2c24d85b5055a 0xe7430f862309c2 0x1d6422782f70736 0xdfc20487550ba2))) (q (q (w 0x113c23987cd0216 0x19de13f85948a8f 0x33406182cf0a8d 0x3d423d8719018e) (w 0x128453145478122 0x17443a9854708c6 0x113c38c82cf0eaa 0x15241e545478122)) (q (w 0x12ec08c803d0c46 0x1d643a5854702d6 0x102423d80c7019a 0x3d43e6844f08e6) (w 0xaa41b745478122 0x18dc0bb87430bf6 0xac1a4832b0c06 0x1d5438c85470a93)))) (q (q (q (w 0x19f2048c2cf0122 0xf2a108c3170422 0x122c20e8405013e 0x11ac23680ef0d12) (w 0x128424c80f30216 0x113c232846707ce 0x27343b3409f9412 0x42c23584b50c02)) (q (w 0x24406787671112 0x18c511409f813e 0x225204fc09f019a 0xd244a740f38712) (w 0x174c0b5875f059f 0x71c02e876b0232 0x2c641e5861901de 0x33425d84bd089e))) (q (q (w 0x28243b68273018e 0x134a079c44f01e6 0xbd41b641c782d6 0x1d7c1a483330c06) (w 0x1d1c23183e1038e 0x31c07980830796 0x1db41398889019a 0x282425d84bd089e)) (q (w 0x20e04f80910216 0x33c23284c71531 0x113c04f8a090106 0xc540c482c88107) (w 0x1d24067847a813f 0x1bea048c0910106 0x3ce380870b0746 0xe8e2e9857d13d5))))) (q (q (q (q (w 0x1c0223dca7b0ee1 0xb7c114449d893a 0xf7432a84950b6a 0x3dc311861f0796) (w 0x113c1ca83b50736 0x28322a3c04107ce 0x1da43b8867d8c02 0xe142a346878ece)) (q (w 0xe141ca8b028a8f 0x1bde2a9858c8deb 0x1f12396c27b125d 0xd923adc72d0cfa) (w 0xbfc2da436592ae 0x11bc1c185468edf 0x7522a3c7cd089e 0xb6416f817d076a))) (q (q (w 0x173c0708339055a 0x1c443b6872b0b6a 0x11bc2a385430a82 0x113c3e6846508ce) (w 0x644c745478122 0x6400f81d88f03 0x136420e83c08f3b 0x1cc02b47a98ef2)) (q (w 0x241c37387bb8126 0x6a436887a90c0a 0x1e7411d81d50262 0x1c7400b8019003e) (w 0x30c3bc8703034e 0xe4c07584610942 0xac3e6844f08de 0x1b7c490872e8f53)))) (q (q (q (w 0x26cc3da47c18e4a 0x173c3e08339100a 0x150c2a085b48f83 0x9e413d87c08f8f) (w 0x1ea425081a70f3a 0x23223e4c5470122 0x2c3c3bd813309c6 0x1df42a5897102a2)) (q (w 0x173c4ab81b10be2 0x11bc1c980c30e3a 0x208a3e7c1a9089e 0x1f5e37d87150bfe) (w 0x1f7e201840b0b19 0x1ff61768a59158d 0x20260bf83150591 0x13d43a6822d062d))) (q (q (w 0x13fc2718786907f 0x21662af84fe90ab 0x1642439c09300ad 0x220e13681d7049e) (w 0x14b42b984e31559 0x1a7c1ca8666911b 0x1382459c3e7094e 0x22f61ca839b0d26)) (q (w 0xe5445e86930b79 0x9d4136866891d3 0x1eb425a872691fb 0x24864948778920f) (w 0x1f2625087c90d0d 0x85a10dc3c30435 0x6141f386f509c2 0x1f1c128846508ce)))))) (q (q (q (q (w 0x24a61cd844f055e 0x254642581cd0781 0x1a6c253833f07c6 0x61458a85b5092a) (w 0x118435382af089e 0x74c0d5866892bf 0x6ac126825492d7 0x176401382850682)) (q (w 0x118c2da837f0dea 0x15b4494895f162a 0x113c3e383950736 0xabc31186cd0c3e) (w 0x2a92126c17f030a 0xbfc34d42558362 0xdba4c7c49512f3 0x179c27f49d18666))) (q (q (w 0x60c12845e78b9a 0x187c494418381a2 0xed449149298306 0x257c13d846306b2) (w 0x188c227824d0582 0x3dc07c89290306 0xc4c142896a849b 0x248e15782c3062a)) (q (w 0x113c15787c7049a 0x3e40c1861f0c32 0x734425424d81ee 0xf8c182895092bf) (w 0x118424a84a70d36 0x91c0eb49518d4e 0x176401381ab1096 0x118c1da837f0796)))) (q (w 0xabc227817f12a2 0xed40ec4027872a 0x263c18b84630446 0x113c01382c305fe) (w 0x27855e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,25994192743172843956649988),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,85771705958532),(18,936845489248256133),(19,2501269193202513570891501934707999126096224798805114109956),(21,235),(25,14647097629632178044934),(35,972895727280881799),(36,792725353370058887),(38,128655814009006),(52,7895855029175781105673),(65,756652571858640921),(71,1067447680156934276),(72,92364815900697),(79,454899300049461268),(89,155037179535383),(90,62128782958640),(93,1040449722765156487),(107,8412530502476195242009),(119,1842020078028251140),(121,83569326587928),(134,1085496168560468145),(136,508942496181723153),(150,9002857846829123764256),(151,155037179830299),(156,120960977182867),(160,981889732597473426),(186,200118431785009),(187,15369511085),(188,16175128766),(189,132504910045341),(193,46732801286149),(195,454889953395122181),(198,10773132750418941878276),(199,10773348923201055662084),(200,10773348927599370608644),(207,828761848849604741),(210,604186074354943536044875022504),(211,28412966877247168307175428),(217,463926292795170823),(220,10847144907794660253702),(226,1949889),(227,436899746759057433),(229,292768064666509353),(237,4169428084752600719385),(240,90713736257556),(241,382843355748802585),(244,454917444139106381),(245,12012994598),(246,110620845029335723348967462),(250,15089914069593136472110),(255,15906414724),(258,9076883580431109701821),(259,17181819073),(260,1080994217999302833),(262,58035376132517817715196052),(263,436884902009765913),(264,3910998007541573992492),(266,77379886558489593513418920),(267,441403896880578610),(268,463926292795531271),(269,191321466445903),(276,88255274414892394825711620),(284,218254736023556),(285,8634067104736090439828),(289,56630687809577),(294,237710784815635914807033798679),(296,3557064724),(298,2150190453282059294601057902051332),(303,131404324577447),(304,55531042127892),(313,32040113316027771843190804),(321,3726656680788855595061),(322,14905446628855839596585),(327,1085496166010257589),(332,1053948428160475281),(333,55530034888709),(339,90713736257586),(340,8855513613009849483408),(341,1319612968828518444),(357,16175186135),(358,6678482547142590365841),(359,2015425),(360,846777897163456660),(365,1153027619828441236),(385,262474118076930293647676858374),(390,9076897086833086128283),(391,14429962351),(401,1053946228801650845),(404,70730462351588719811010708),(418,128655814025388),(430,47830433603591),(434,8117432183073842790464),(437,210474893807917694734290722820),(442,15302434948),(443,109411205955716),(444,116008275722372),(445,124804368744580),(448,454917444944371744),(455,13691822212),(456,1080994217999302828),(463,1040450275608297625),(465,17181761711),(471,117661570228358),(472,126457663250566),(482,192420978090061),(483,454914145604223053),(485,1837526928123871308),(487,112709740839044),(488,1010191112317746775529590767694),(489,113809252466820),(491,2089338280268098726602633526689796),(492,120406322233476),(493,1787976882365546500),(494,224307217989731),(498,990891431206453312),(502,454910295165706260),(507,14429315135),(515,56631426146372),(529,8265105216507475050632),(546,14610298723676822290476),(548,131956429430928),(549,1031423831812808851),(558,84122774044758),(568,179771359150084),(570,126457663250575),(573,72542190500184229759320105),(575,118761685827734),(577,3285287),(588,52232909922324),(590,106113073053720),(624,222108194734179),(627,292768063793922070),(632,53332488224785),(637,1062977070777794724),(640,131401304367238),(653,1013427576855830680),(655,7969862727489610219653),(656,77374979080490209377689641),(660,1071984270166769830),(666,118761685827737),(669,1892545),(674,1080924390957080656),(675,50778352803560183048773652),(676,1031430429688004765),(680,1639371844329504812),(681,1639370194458083372),(688,73752924623204367514050724),(690,1648379043718479918),(694,1648379043718676558),(695,1648378493358686254),(696,123709823557805),(705,1080995317645164718),(721,6912925703),(726,53332421550148),(734,14905410613804326666290),(736,15101223102),(749,13355786320),(754,56628070391833),(755,8449626720783950127268),(777,213856219611140),(778,104464141959315),(779,216055242866692),(780,218254266122244),(781,97313691607057),(782,1751958533056086060),(783,222652312633348),(784,3318039),(785,224851335888900),(786,486444290798026772),(789,3350793),(790,8412679174044886270048),(791,1432205708694642746),(793,3219733),(794,3252501),(795,132506520559773),(796,3350805),(797,15053020595191223533637),(798,3911173669916938412070),(799,11207688242),(800,3186971),(801,3219739),(802,17181630654),(803,3350811),(808,3219749),(809,6936804533558808641621),(811,3350821),(812,3186983),(814,3252519),(815,130299644903508),(817,3350823),(818,1769972931565568044),(819,1751958535203831884),(820,1783483730447679532),(821,1769972933713313868),(822,1819512527466643500),(823,1842030525603495980),(824,436884900734509078),(826,7181475876),(827,508966136890007569),(828,3219773),(830,132506520920284),(831,508960089911697440),(832,3350845),(833,1153054011127505053),(834,3350847),(835,8117378101944492228660),(836,43985163067417),(838,3252551),(840,3911142140323983638604),(841,1824016129241759820),(842,1783483732595425356),(843,32039670540121858879045636),(844,55531511914532),(845,224308627193914),(846,3318097),(849,436895898468458528),(850,134156593627324),(855,3318111),(856,1837528577726980174),(858,222109603938362),(859,3187055),(861,118211594469526),(865,3285359),(867,756685010740740136),(868,1026900988382969956),(871,80273342496852),(872,864771401797632064),(873,1080944183911415920),(874,963850593599782998),(875,1035908187637710950),(876,684627416702812184),(877,1008886589873487968),(880,140752253198397),(884,657604719426961424),(890,2150158273491421298811214625914886),(891,110016419044542853218402348),(894,9194569796),(898,810728206269186100),(905,508966137762521136),(907,8449455565305607004329),(911,1053968219839594677),(918,62129588150313),(920,131957302001805),(921,132506856382645),(922,490941842843090993),(923,486444289657053225),(924,4021840617514677665836),(925,1153053461438980302),(926,9445818461904830898350),(927,9076883580431109652661),(928,633898146602663654268199051421),(929,77379886400861957086486673),(930,55528894308372),(931,15053020599040051159118),(934,454900949786730537),(941,8449622216628593238057),(944,262461424171356899302904479748),(951,441397847553171506),(953,9445831976005066784972),(960,22542538678277),(962,4026966036),(963,1035926876180766772),(964,508942496181780497),(965,15101255873),(966,454896551270432809),(967,72544293960510362747117716),(968,508960090381361177),(974,26391030702085),(980,261352810438006944818183456144175587852309),(985,140752589619357),(989,7305658334849832984711),(992,990891431340802064),(995,7181320242),(996,261364773855069715807734919512493237108777),(997,414377900465774601),(998,51682885672982),(999,299480388033673583114330155499170203607045),(1000,382838957635182617),(1001,46733271146521),(1002,118761685926086),(1003,990891434025287704),(1004,382835107532316694),(1005,47830903496724),(1006,17181819091),(1007,62129655373895),(1008,4161183766),(1009,50583374045204),(1010,118761685926038),(1011,118761685926041),(1012,84122774044756),(1013,833265447134036008),(1014,60480052568134),(1015,134155184119996),(1016,3911137635074820390988),(1017,14765531317),(1018,123709823844545),(1019,1044961022799618212),(1020,1153054011463360684),(1021,17181884609),(1022,64684652607843412579893396),(1023,454892702778335252),(1024,2292187139941694766760776815820844),(1025,77380107919433321703252116),(1026,134155519885500),(1027,9113790554088039424148),(1028,292763115857453076),(1029,1053948428160475305),(1030,106115691282516),(1031,134153035948125),(1032,833250047998459944),(1033,16442359860),(1034,32039854985043497118449708),(1035,9002857885867424587923),(1036,77380144655278989490192553),(1037,140752253886645),(1038,140750441873584),(1039,12953239694),(1040,860283745827127432),(1041,140752253788317),(1042,3172948079714691497988),(1043,84122639433780),(1044,1022420481855627428),(1045,1153054010523623612),(1046,1153054009516851357),(1047,47834460618772),(1048,140752253845613),(1049,46733808001044),(1050,140752589332637),(1051,508942496047562769),(1052,7969822195093232361605),(1053,1652879343401680972),(1054,62128917086216),(1055,782408632714351059412952883236),(1056,128655545508014),(1057,4026966052),(1058,14698561693),(1059,463926290513469476),(1060,1044961022799356068),(1061,4161183782),(1062,128655545450653),(1063,486444291267928132),(1064,9003074085041039228997),(1065,454892702644117542),(1066,4949492320207785390285394815803444),(1067,1026926273861558336),(1068,9003042556542897725604),(1069,62128917282848),(1070,9445786914167316676765),(1071,55531511914578),(1072,114905475416096),(1073,1153027620096827559),(1074,104466155282582),(1075,184665178586136593),(1076,53330877554705),(1077,1026919676791791668),(1078,83015275585556),(1079,81919790981188),(1080,8634116660276118233255),(1081,7305658333200229924999),(1082,508960088904769561),(1083,46732801245209),(1084,60480052248614),(1085,15053092659383337893938),(1086,27491079413798),(1087,55531042111558),(1088,120960977617053),(1089,4169450593401734242312),(1090,4169419059958408093734),(1091,382835108740366361),(1092,810733700538114069),(1093,8117414155483744444549),(1094,132506655170758),(1095,92368640614409),(1096,1761473),(1097,4132561614353581309996),(1098,436895898602676292),(1099,47834259308569),(1100,454892702778163205),(1101,17593863831559),(1102,3557081110),(1103,75318694191126),(1104,47833453740054),(1105,238708374114467845),(1106,7674638263315883761806),(1107,238708374114582547),(1108,16510730427),(1109,594278926303732229409510375560),(1110,7674552683927042113669),(1111,10000425102),(1112,9194569798),(1113,32040076413534074571382853),(1114,292766963879641105),(1115,26391030841369),(1116,60480052420678),(1117,495452589698629654),(1118,32040224014508262012059719),(1119,9445786914167316521105),(1120,382843355748802580),(1121,62127104729096),(1122,936845491261546632),(1123,8117414164280441471121),(1124,8523413684433733386406),(1125,120411020517574),(1126,756688860172288040),(1127,1053948428361777309),(1128,8412580035474758303764),(1129,828746454142197769),(1130,508967235797516297),(1131,8412525992279229759508),(1132,8412525993378942713876),(1133,9076870067985173766183),(1134,9076838540034976899143),(1135,218254736023561),(1136,6936804533563037032601),(1137,62126970511368),(1138,56630687612935),(1139,855787295844221085),(1140,2150183033198975185128326005473330),(1141,105014636109975),(1142,140753663467708),(1143,56630687973398),(1144,1022418282630906004),(1145,9003074083391570214949),(1146,73752924623199418436657316),(1147,43985028849681),(1148,62129655119889),(1149,104465349918865),(1150,14610330271413866733609),(1151,16510337135),(1152,16509689919),(1153,129757473153181),(1154,56631627538470),(1155,125359157444704),(1156,17181884479),(1157,16510730465),(1158,1153056760241963180),(1159,3910984495093021786156),(1160,15053052129185513554001),(1161,22542136057878),(1162,923341288241315980),(1163,508942496047636512),(1164,454889953395154949),(1165,60480052568105),(1166,73751411481224184024399904),(1167,103366643851421),(1168,121508920557632),(1169,122116118079801222796484644),(1170,2324505948611653345288),(1171,17181818943),(1172,215427259128999350490747781126),(1173,132504104698032),(1174,1107989969521737776),(1175,7584178224),(1176,1098940437995462673),(1177,1026940575633997924),(1178,14698602653),(1179,118209647976595),(1180,17181630527),(1181,140752186679453),(1182,4160929811),(1183,4160954387),(1184,5570543638),(1185,56631426072617),(1186,1153055660931915964),(1187,981897982156210240),(1188,1108004270019067927),(1189,454910296977645593),(1190,30829305680793252013326340),(1191,16510361790),(1193,130299712094288),(1194,225202523840102409),(1195,12685058112),(1196,6494033123002691944583),(1197,62129789739056),(1198,53881573187643),(1199,279252316706873353),(1200,15973671102),(1201,134156257861820),(1202,16174997694),(1203,283753167555133465),(1204,17593863929875),(1206,59380406648917),(1207,4132561614353581310001),(1208,486444287844851717),(1209,16510755009),(1210,1639371844329504817),(1211,3099287203109908037636),(1212,224308627193917),(1213,16510755047),(1214,16175128791),(1215,22542136057863),(1216,118761685827607),(1217,56631425687559),(1218,382828510462550021),(1219,59380540940324),(1220,262473817100029646078455365636),(1221,56631426277455),(1222,22542136057876),(1223,224308627218493),(1224,47833453633555),(1225,12818202662),(1226,59380540940356),(1227,55531578957860),(1228,2150165702038093121361511979204612),(1229,118761685434439),(1230,33853944681723146380099628),(1231,120958426636352),(1232,17247895616),(1233,59380406452275),(1234,6409543511468614262594582245376026),(1235,454917444675936324),(1236,118761684787223),(1237,12953493597),(1238,972861642084851847),(1239,103908211408928),(1240,105016044560416),(1241,132505916637365),(1242,33539064479766),(1243,7181475908),(1244,140753999110351),(1245,1153055661200212141),(1246,56630687506451),(1247,16174997697),(1248,16174719149),(1249,262474119257702077044296835078),(1250,981902380337037398),(1251,132504104698001),(1252,56631627472937),(1253,53332488609824),(1254,1153045214430675096),(1255,4094124070),(1256,1153027620231053469),(1257,17181884591),(1258,122407650382620728698175556),(1259,135253823381694),(1260,1080987069898653895),(1262,1108003719926571031),(1263,1080983771162443888),(1266,60480052543575),(1267,1040450275608019076),(1268,1085481871150817420),(1270,140753999110319),(1271,792713258406576263),(1272,53331616104480),(1273,60480052568151),(1274,463924644199129120),(1275,56629211316271),(1276,56628204453895),(1277,2150190451166439119284305637031940),(1278,88255311515560969450618884),(1279,98414478770258),(1280,1765472634030112814),(1281,4161232934),(1282,454914145603756037),(1283,53332622442513),(1284,51682885672985),(1285,927826195701170310),(1286,140753663467740),(1287,534845714200571108743470825616),(1288,55531042029576),(1289,1108009217821393049),(1290,62129655521328),(1291,135255903707326),(1292,62128917299232),(1293,7969822201690033627269),(1294,50780529785106249844572200),(1295,972878684850626695),(1296,62129319985231),(1297,47830433693704),(1298,972878684850651271),(1299,7674638263315883761800),(1300,1099004217925271725),(1301,7600914337965114785926),(1302,6198813158030546354216),(1303,6789108968389319204997),(1304,1153050160420815005),(1305,131403518713964),(1306,414377900465627161),(1307,4132561614353581309989),(1308,70729281746455554384396433),(1309,62126970576913),(1310,508967236401635345),(1311,55531511914516),(1312,436899747497435168),(1314,436884899660742676),(1315,140753663148207),(1316,140750240473238),(1317,16175112412),(1318,129757137608861),(1319,8449455562006065258644),(1320,17181843687),(1321,56631157776425),(1322,140753663287486),(1323,123709823779009),(1325,8449478083853298245780),(1326,54432000286740),(1327,134155519623325),(1328,134155519565981),(1330,96217536249991),(1331,6789163011584847675537),(1332,1108004270019068039),(1333,17593863946257),(1334,81917643235378),(1335,67076786634805),(1336,436884902143983641),(1337,77380144857966262831538351),(1338,9003056070092773687460),(1339,140751515803838),(1340,1108005919353659527),(1341,508967236401635369),(1343,8892253978219175354504),(1345,16510754991),(1346,16174997679),(1347,10133848102),(1348,508960088569397265),(1349,9003002003249959665712),(1350,97311141642272),(1351,140752589652049),(1352,118761685434515),(1353,26391030824985),(1354,3911142141423495266380),(1355,553978492321488944),(1358,119860593524820),(1359,8892384585358490443921),(1360,815235655193903188),(1361,707149264137011284),(1362,2150190453282059294599408634609668),(1363,62129185644621),(1364,120410953269398),(1365,47834460635158),(1366,1071984270166999238),(1367,5838782483),(1368,1085495069048881318),(1369,454910295635566617),(1370,9003074086139946451101),(1371,1842018980395655174),(1372,981897982155882520),(1373,123709756727450),(1374,16510623934),(1376,9445831972705994793134),(1378,8043640689438166761614),(1379,8265105216507475050644),(1380,436900847076040773),(1381,3579091739247999860805),(1382,131957436235919),(1383,47834259144711),(1384,1182076985883126241867905407300623422703321092),(1385,1648378493358686247),(1386,1918569481602930360324),(1387,55531914567716),(1388,67707741920127233027129492),(1389,47834460708872),(1390,17181761726),(1392,14315123789751604518916),(1393,135255433920687),(1394,1044961022799421613),(1396,13429734144349726933060),(1397,391841756427231236),(1398,1099008066551513245),(1399,1153054010859167901),(1400,62127776063527),(1402,8634089656273022886021),(1403,67707741920127233295589526),(1404,1571814550109012044),(1405,32038674249289996760563716),(1406,8412679160296561352741),(1407,30224768984008543076139012),(1408,1008926177124515936),(1410,995408777883877400),(1411,14905446628855973748768),(1412,60480052051990),(1413,43985028849689),(1414,85765463941141),(1415,1067474069576982676),(1416,247606143699950350403966746630),(1417,1153051809688305837),(1418,30226798337552225449451541),(1419,1918569482702643314692),(1420,14610298741271156154444),(1421,262470492295739758670963064836),(1422,47832916992025),(1423,454917444138770437),(1424,9076870067985174806567),(1425,74357830308926942525276326),(1426,9076870068535266394247),(1431,56628070391816),(1432,56629010014249),(1433,17181819095),(1434,1062975421309026468),(1435,382835107062530056),(1436,108308070047764),(1437,3800484194979173351462),(1439,262460819450183666109136388100),(1441,16510730433),(1445,508942496182009901),(1446,56630687957060),(1447,109408185655376),(1448,391851653038546966),(1450,130857387434174),(1452,15973802174),(1453,6789108968389319131269),(1456,508942496182009897),(1457,47833453936665),(1458,15973802047),(1462,1652879341253935148),(1463,508967236401504301),(1464,62129789599789),(1466,454910295635566633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2078210,get4 s2078210 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2078210 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16d218bc63b08c5 0xabc3e38b15004e 0x762013c67b089e 0x5d41e045d991aa) (w 0x273c2b785d9039e 0x8b441f85510416 0x217c5ba8737132e 0x93401381850706)) (q (w 0x1b0422783950736 0x186433d86230d9a 0x3dc07c89290306 0x1ef43fc87b6804f) (w 0x2a0c42041758056 0x155442a85e70b7e 0x73e01585cd11da 0x16d2105c4e30bcd))) (q (q (w 0x1766171824d860a 0x1c2c3bc87fd0ecd 0x19ee4cf876c8bcf 0x9c2a38091034d) (w 0x1ff63e6844f08de 0x1e741a7827b0f91 0x151c3fe802108c6 0x113c3e6846f004e)) (q (w 0x1ea452b85e68f93 0x3ac048846b0f92 0x12843ce82690186 0x151c3fe802108c6) (w 0x113c3e6846f004e 0x6401083c1083a 0x11bc01385470ffa 0xc6a2f3c44f0f9a)))) (q (q (q (w 0x1a74183843304f2 0x1b0435f84970d02 0x8942a8899d0e6a 0x118c1ca83c10b16) (w 0x25c44cb85ab089e 0xb8416f85e7163e 0x1e740ea84630356 0x1ff400c8021003e)) (q (w 0x1f3423780270a8e 0x28343c14027889e 0x2b2423144338ef6 0x23a43b782c4892f) (w 0x113c45e86f50566 0x179e15787c68567 0x1d1c55b82b308cd 0xe5422784a3094a))) (q (q (w 0x1042f384970d3b 0x9c22787cd08de 0x1da452587708bcf 0x16d417f8b068e6b) (w 0x23a445e86930996 0xb7c3e383950782 0x6400f81d508de 0x24422787cd034e)) (q (w 0x118401384a50946 0xdca16fc5e70a8e 0x1f3c196849d05da 0x9a40ea89a10e6a) (w 0x69c00c801f03b2 0x2440d38019107a 0xb7c2f3854708c2 0x69a16fc0270942))))) (q (q (q (q (w 0x1dbe22784630042 0x268439a881b0865 0x151c048876e8867 0x1dc216fc2df0bce) (w 0x248a2f3c71b0d06 0x11bc020861f0c32 0x5ba341c7cd089e 0x1544268859304fa)) (q (w 0x1d34201840b045a 0x129423087470e6e 0x18643268ab70d82 0x98406880c90d06) (w 0x113c23787cd0082 0xb7c42f81850cea 0x1a0e2278091004e 0xc1c18d835709a1))) (q (q (w 0x190434082e10166 0x267420186b90d82 0x894122896f12ea 0x199405989a4860f) (w 0x5bc32586430cf2 0x9f42c584d105c2 0x16c42d5830704f6 0x25c40ea8245044a)) (q (w 0x6400f8187163e 0x129423081a7136e 0xb7c01380910946 0x11bc3e686830a8e) (w 0xbb41684027889e 0x118c1c581a68167 0x151c16f8091004e 0x1ed2013c44f0d06)))) (q (q (q (w 0xaca0b7c6010bfe 0xc440f041a7873a 0xdfc1ce86f483c3 0xb7e28d86fa8567) (w 0x1c4a183c3e90b29 0x2d4248869107d6 0x244418383ca8637 0x180c3008778860f)) (q (w 0x16ae02c81d68a8f 0x184a16fc2df0e15 0x22cc34f847301ee 0x2da320c3e7094e) (w 0x3dc23940b781ee 0x2c6430c81a70c87 0x119c24c83e70c82 0x2b3c3e3818308ca))) (q (q (w 0xefa0d3c44f055e 0x1024202833f12be 0x126c35984bf0d36 0x5fc12a83dd0b6a) (w 0x187c55b87c71246 0x2b3c0d380c90c32 0x9560c1844f055e 0xf742da83050d35)) (q (w 0xc16157884b0a26 0xf7416189790b69 0xefc18281b1039a 0x12fc2048405081a) (w 0x17ea182c6b3055e 0x144c19e85670a8e 0x2c5427081b11662 0x2adc182849b0b6a)))))) (q (q (q (q (q (w 0x113c15780c90c3e 0x60c01381a704aa 0x95622782af159e 0x2c643a3837f08c5) (w 0x2adc30c8255097a 0x60c01381a70192 0x113c1578acf0f8e 0x1ca425a87ae834f)) (q (w 0x17e42db85d30bda 0x265c24884a684ab 0x1a9c0c2844f10be 0x1d1c1e34305956e) (w 0x186418284bd1632 0x61412880c9156e 0x60c3e38acf034e 0x69e013844f055e))) (q (q (w 0x10142398039077d 0x15cc59143058812 0x144a1e3c5d309c6 0x10141dd44a78362) (w 0x1fcc3b346418812 0x9ec18d46798ef2 0x1a0e11581d88637 0x184114803f08e5)) (q (w 0x1a4c32a869b873a 0x165234fc001060a 0x9ec2f4854b151e 0x17343b386870c02) (w 0x119425086878ed2 0x159c25346b9889e 0x174c2fd876b0f0e 0x1d7c30787fb0692)))) (q (q (q (w 0x1ae63b386b90deb 0x1c4e2e9857d1215 0x28343e187a99082 0x17b42f4823d02ea) (w 0x1ed211ec02b0b9e 0x5bc11e87ad141a 0x8f413d80b4847b 0x10243e4c40d094e)) (q (w 0x1ee43ad87b08f9f 0x24f23adc7cf152a 0x1ea43be47fd81ee 0xac2e787f3100a) (w 0x1ea43f987788f53 0x2a54204840d094e 0x740ea481b8cf6 0x20fe55786230046))) (q (q (w 0x126435c875b1035 0x119423383e70942 0x1e7456a46b9889e 0xf1c3b8475b84f6) (w 0xdb240dc7690ed6 0xca601582ed0652 0x170c4a74855865a 0xcb4176834505aa)) (q (w 0x1c2c3d6877902ee 0x185a459c02b0b9e 0x1c6a34dc6510d36 0x69c3b38687096a) (w 0x235613d85948d0f 0x152c1d988ef047a 0x1f0a491c5cf0bd2 0x5f40e782d90416))))) (q (q (q (q (w 0x1d6c0ec821f02ea 0xad40d582850cda 0x193c2da8229055a 0x188c309861f07ba) (w 0x841be85cf0186 0xcf456e41cf8c02 0x248c0e787fd0e52 0x23bc1ce8601106a)) (q (w 0x23ca0e7c3b5089e 0x9ec2ca81d90a96 0x1fe64e087f88417 0x138c105816f0f6a) (w 0xed40e787ad0f5e 0x113c23683b311de 0x126c1e4837d0b9e 0x264c2fd41cf8056))) (q (q (w 0x129c28885670b62 0x69c575420b8362 0x73c010844f08e6 0x73e0d380270122) (w 0x2c43e3837f1529 0x73c25f86a90d36 0x840d38027089e 0x1d6c3fc89de839f)) (q (w 0x4400680130dae 0x2bc30084b10956 0x1224092475b8056 0x1d6c479c70b0ff3) (w 0x129c0758adb00b2 0x103418287cf08e6 0x11ac0e784010812 0x69c35c80c3089e)))) (q (q (q (w 0x73e3438091004e 0x7b2182c72d0635 0xb9c17485b10682 0x1b0c182823d0362) (w 0x102423684bf0d5a 0x1f020f6c4910942 0x1aa434d879d04f2 0x124425084bf060a)) (q (w 0x118c0f68473015e 0x7b43e486b9089e 0x113c0e784630942 0x73e3438027034e) (w 0xf1c485857b13bd 0x21543be41ed8ba6 0x5d425881ed0e1e 0x151c40d823d1166))) (q (q (w 0x23f4341859082eb 0x2b4c334821f02ea 0x8a415a81a90356 0x184c1ee864f0b6a) (w 0xecc1da86230c32 0xf24247849b073a 0x1a6c35486c5097e 0x255c3b54175889e)) (q (w 0x7b62fc82550ba6 0x840ba87fd067a 0x11b447780c30a8e 0x2bac2394175889e) (w 0x5d6010844f02ea 0x12c44a388551571 0x23cc37a87a90956 0x82c0758adb00b2))))))) (q (q (q (q (q (q (w 0x5d4200840908e6 0x30c227846b0a8e 0x8f6015834482eb 0x217210ec02b0439) (w 0xac42642558056 0xc6e0158322860b 0x1c7a191c02b119d 0xac02643458056)) (q (w 0xf260158840809b 0x321eec02b1219 0xac10a400d8056 0x16460158742842b) (w 0x4214cc02b0531 0xac00940118056 0x1a0e01587328027 0x1cfa343c02b0e79))) (q (q (w 0xac14746c38056 0x436015810c851f 0x22fa38fc02b1471 0xac51847338056) (w 0x1cfe0158ac08e7b 0x1d023a1c02b1015 0xac54f47418056 0x1e760158ab48eb7)) (q (w 0x8ea3e0c02b15e9 0xac438423b8056 0xae01582048f93 0x1a6c102c0190781) (w 0x1aa40f6833d0ffa 0x151c54a84bf07c6 0x118c250867b0922 0x20c01386b902ea)))) (q (q (q (w 0x7240d381cf089e 0x1ae40e781750c82 0x7240418027034e 0x1a14441834283db) (w 0xf8c35982b50032 0xba41738ad507d6 0x10242368a95097e 0x6c41058aaf11ca)) (q (w 0x124433d843303da 0x151c0ba84630942 0x69c35c81cf089e 0x5d60e48083004e) (w 0x2b520e7c2b50bb1 0x72404181a70042 0xd0e159847283db 0x12ec22781ed01f2))) (q (q (w 0x7b60e4802702ea 0x1dfc1a2c2ed0689 0x20c0f687110f72 0x14ec3b544338392) (w 0x93447445d98ebe 0x11cc3e3837f117a 0x10cc07b80b10ffa 0x12ec0d3844f0bb2)) (q (w 0x9360e4802702ea 0x20c55788e515a9 0x72401081b1034e 0x1a6e1cd84a68867) (w 0x10cc12646b98a7e 0x2abc3c080d2849b 0x2b4c1f285d88867 0x18c421983e58362))))) (q (q (q (q (w 0x19ec34986670d96 0x118c25084c5094a 0x20c0d3844f049a 0x9c0ba84bb097a) (w 0xf9441f424d8392 0x1a4c34f87470d96 0x128426284a50cf6 0x113c126846508ce)) (q (w 0x5d425d84bd034e 0x23a2126c1c9004e 0x1ff4239833f06fe 0x7b407b83e58162) (w 0x9c0ba84bb089e 0x25ea0f6c24d0392 0x1efc3e286678ba6 0xb742da467b8e5a))) (q (q (w 0x257414286b506be 0x1384583843305bb 0x12943a386930c72 0x113c0f68463098e) (w 0x12ec25e8083034e 0x9c0ba824d0cf6 0xb7441f41ed8392 0x1a4c34f84e1160e)) (q (w 0x119c26384a50e8e 0x113c33d81ed08ca 0x9c25d84bd034e 0x7b60ba824d0392) (w 0xf2a126c78115a9 0x119c252883f0d72 0x2abc472824d08ca 0x12f425d81ed0362)))) (q (q (q (w 0x69c013844f02ea 0x11ca0bac1c90106 0x34a0f6c0f9073a 0xf2c31c88ef015e) (w 0x22c4091424d8042 0x1a7e006870485bb 0x217a35ac3410cd9 0x1f3e0ba86b9889e)) (q (w 0x26da405c38302e9 0x18bc59d481b8706 0x137c48d81b1039e 0x15b4136891c8c5f) (w 0xd942e789570ade 0x1b2c31785d90fe6 0x12943a386930d0a 0x113c25e84c5098e))) (q (q (w 0x1f3c24884a1034e 0xd960ba81c9004e 0x19e437a89ab0f9d 0x69c3e784a106ca) (w 0x2c7c1eb456d8392 0x137c4e481b303d2 0x1d7a0d9c175089e 0x69c33c856d0f52)) (q (w 0x12440d983650942 0x7a60e480270f9e 0x17c41fe8b0f0721 0x25c21b2c1551366) (w 0xc620c3c18712ea 0xcfc27a8319845a 0x34c1e087fd039a 0x10cc5698a7b030e)))))) (q (q (q (q (q (w 0x1b2c583880b08ce 0x1a4c31c86810d7e 0x131426384a50e8e 0x12f425d81b30f9e) (w 0x20c0d38027089e 0x61e0e481e902ea 0xd9619c85cf06c9 0x3400980110dad)) (q (w 0xff6070836487af 0x1c2c3b384a10e4a 0x17ec1a683c88867 0x13641f987730b2e) (w 0x173c30085e9100a 0x13940c384330adb 0x69c0ba87cf0942 0x11ea2ecc1c90106))) (q (q (w 0x242c20e85670ae6 0x1dac30085d309b2 0x12440d984330bb2 0x69c04187cf0942) (w 0x7a40ba84e5004e 0x852013c1870392 0x19ea0c3c2ed0c06 0x13940c3877f1236)) (q (w 0x20c388853f02ea 0x9c0e481a70eda 0x9c04886fe804f 0xdb418e87428107) (w 0x2461a4860906e2 0x5d63af8a350e05 0x2adc0c3c2af159d 0x6ce11e836c834f)))) (q (q (q (w 0xc8a0f4c32f0479 0xa842fd892b0af2 0x1a7a18ec3490c0e 0x8f2219c0130022) (w 0x11ee1b683730526 0x24ac2cc859b09ed 0x16dc2df85790646 0x181c1a489730bf6)) (q (w 0xb722cdc71906fa 0x13ea16ec47301d6 0x155e29981970aae 0x113c0c38ab70c75) (w 0x6d42b585128bb3 0x118a0dacb1509c2 0x113c1a1c0f50686 0xf42317c49d018e))) (q (q (w 0x113c3178187156e 0x113c25e84bb08ca 0xb6c39e888887a3 0x2222317c0c30c06) (w 0x18ba28dc7670a36 0x11ac24e851b05d6 0x33c16f462f8106 0xf44232846b0c5e)) (q (w 0x9a42c943d1889e 0x159c1b787150852 0x17ec199831d1632 0x61c1a486fb0c32) (w 0x113c24e80d10192 0x1c9a317c6030106 0xbac1968a5b0e7a 0x152c519463b8c06))))) (q (q (q (q (w 0xd242f585fb06de 0x22242e685e70666 0x18bc067863b0ed2 0x119430180830186) (w 0x146a2f3c3d1089e 0x296c316451b819e 0x30c16f851b065a 0x113c23585e708ca)) (q (w 0x1d0a16fc3d10106 0x180c40e847b0642 0x4c363432185e2 0x1d0c1b843d1801a) (w 0x1fac16d451b847a 0x24441f4858c85b7 0x1864311875d1632 0x1d2406481870b36))) (q (q (w 0x118c061802105b6 0xd242fd856708ca 0x180c013844f0eaa 0x1ae416f83210976) (w 0xccc25a87ee85b7 0x1d543a985cd0e32 0x1ae416d8321004e 0x31c1a142db85be)) (q (w 0x113c38184bb0fc6 0x1de441a871c85bf 0x113c0ba82df0a8e 0x27b41ee417585b6) (w 0xd0e1a68a4685bf 0x170c16a859b8792 0x179e2e789c105be 0x17f412d825f03f9)))) (q (q (q (w 0xb5c1e485c3069a 0x1b4403e819905a2 0x173c56c80fd0202 0xc5a316c4c308d6) (w 0x1d7c0c38317956e 0x1d2c22780c30c5a 0x18b62278465004e 0x1192283c50712b9)) (q (w 0x18b44088187062e 0x9c22784bd0976 0xe420bac17505b6 0x170c0c983fb05be) (w 0xb5416885eb0bda 0x200a18bc5cf149e 0x16dc2e6890b0b2e 0x165e26c85ed0bde))) (q (q (w 0x16dc4a383f30bd1 0x17042fc8a771102 0x13642cb8305069a 0x1de4061871d1242) (w 0x26c56281648c5b 0x18b4232409b8202 0xb6c0ba8547089e 0xb6e2db880682eb)) (q (w 0x6e20d3c44f034d 0x1ff45578341049a 0x18d432e80d3000a 0x8425d84bd1632) (w 0x188c01e8472849b 0x5ac06380ef0232 0xf841e540ef889e 0x118c01081c701de)))))))) (q (q (q (q (q (q (q (w 0x2b6a0e3c7e3089e 0x29d21f0c12300b2 0x8841ac462d8a5e 0x6e2317c2c31622) (w 0xb9417383410a12 0x23e42b2446d88da 0xb841b0851302e2 0x2c4431782210456)) (q (w 0x19b2284c2af0586 0x1d9a31dc313062a 0x71a33cc70b019e 0x1b7a0e3c4bd0976) (w 0xd542ca467b82ce 0x93415683e905ca 0x1bec575833905b2 0xafc013885b0992))) (q (q (w 0x1ae4386819b0b9e 0x119401080c30106 0x9360ba844f08c6 0x1326299855509f5) (w 0x132438a824d01e5 0x1c340cd846306fa 0x1ae404182bf089e 0x187c27089fe849b)) (q (w 0xce41ce839b05b2 0x173c3d687250336 0xe6c31687288d0b 0x180441a87270336) (w 0x225c2e7849b0d0a 0x71c44b82b3089e 0x119406380210186 0x113c0ba846306fa)))) (q (q (q (w 0x20e04186b9049a 0x11cc236833f0b79 0x2bac00280b10ffa 0xafc01380d381a6) (w 0x12f434987e30042 0x2c6432e86350976 0x113c0ba84630712 0xf92126c0830216)) (q (w 0x118c01082bf15d6 0x11cc159844f0fc6 0x118c01082bf15d6 0x12ec12687e3089e) (w 0x137c279424d82ea 0xf242e189d28713 0x173c52783e585ae 0x2b340b245bd8336))) (q (q (w 0x8742e9834b0bf6 0xd34524468587ba 0x1b5e2af85ea8d3f 0x173c34f83c90d0a) (w 0x20d438c46f58c02 0x1dce01387530c02 0x16f447885e309fd 0xbbc2e7819b149e)) (q (w 0x174c47787b68b7b 0xd3434f85f901d6 0x180418b83c90f53 0x1dcc17785bd0f5a) (w 0x118c1be80c3089e 0x113c12686b908ca 0x176438040838106 0x118c25e84bb038e))))) (q (q (q (q (w 0x1dc20e3c44f08ca 0x1bea126c715019e 0x11ac4e645d99112 0x19e42ec84b50c02) (w 0x1f3e067870c8ee7 0x20c23281c70ee5 0xe420e3c44f02ea 0x5542f880870112)) (q (w 0x174c1a68ae28ee7 0x1fae1a5821c8fc7 0x16fc16f4807869a 0x1554299855709ee) (w 0x19740d380d285bf 0x2c6434983cb0c6a 0x155e25d84bd089e 0x118c010802706fe))) (q (q (w 0x71c085844f08ca 0x1ea4182463582ea 0x1eb448386010b2e 0x113c23280c30d72) (w 0x217c393465d8c6a 0x232232ec44f0cba 0xe4c3c384e30f92 0x165c23983270676)) (q (w 0x180406184b515d6 0x2b6c13f80708d73 0x17ea3d4c027016a 0x9bc2b747c98ace) (w 0x23bc1d985950b1a 0x1a7c342480b88e6 0x1d9c35c871a8d0b 0x118c01080270e92)))) (q (q (q (w 0x18d4227808308ca 0x3ac40540838cba 0x1d742a5869f0f52 0x165c50685e9060a) (w 0x1d4c38c8601096a 0x1ae62e68027089e 0x17340b782df0f69 0xc4c18a866885bf)) (q (w 0x13840da84730a12 0x2a5424d85b508da 0x186436680270f52 0xabc0d386b3078a) (w 0x198430986490c4e 0x32422781870c3e 0x29dc44089de836b 0x157410e834d0b82))) (q (q (w 0x28342f483270676 0x173425a859709b2 0x132418882a6864f 0xb7c193872f11da) (w 0x189c35c81b502de 0xabc06486cd0c26 0x139404181a7030e 0xdf406186350cba)) (q (w 0x5d423284630042 0x20e0e3810b089e 0x26620b7c3050b2d 0x5d6066811906ba) (w 0x3ba0dac70301ea 0x6441e40ef819a 0x3bc3eb8557038f 0x128401387f3036a)))))) (q (q (q (q (q (w 0x1d1c25284c70922 0x3be0418461097a 0x1d2c38e8a4f07f9 0x1b1a0dac7f312ae) (w 0x5c10e809514ca 0x34c09981310dc6 0x293c2af875d1262 0xd944d985f102a2)) (q (w 0x6d42e7810b0672 0x5c00a42a78186 0x2b6406980fd0202 0x42c0da82a70e32) (w 0x113c23580c301de 0x1a4c26184a1004e 0x18e433184a50922 0x3be25e80830e8e))) (q (q (w 0xb8a153c2730e05 0xcfc2b7835b0a0e 0x152c337858d056a 0x24742f8826f04ee) (w 0x9cc37d87d70672 0x113c2e787f3054e 0x1d1c26384c50942 0x124425e86930d96)) (q (w 0x6d2153c083094a 0x6d63f9871d01c2 0xad419f863f04cd 0x19bc2b3834d012a) (w 0x874134826f0dc6 0x247449882770b1a 0x2c3c527875d0266 0x17c40a883650a96)))) (q (q (q (w 0x173c19c80e11366 0xc9e19f8ad085bf 0xab41ad8acf08da 0x66416882d70622) (w 0x4041c58473002a 0x2b6439380eb01fa 0x173c33184a50b7a 0x6d416f871905de)) (q (w 0x130c227846706fa 0x131c25e874708d6 0x9c04184a1098a 0x166c4d943c5854e) (w 0x1240fe43fd8bfe 0x9a42f88193047e 0xd2c1af83c9043a 0x24c0b2833d069a))) (q (q (w 0xff439789310dbe 0x38c00a810100ee 0x1c6417783c501b6 0xa9c2e781b505be) (w 0x1284013874701de 0x20c26384c5097a 0x3be22788968093 0x33406381ed0c31)) (q (w 0x12fc1f386ab08ce 0x3cc07784090d22 0x1240418491089e 0x119c10280d2854f) (w 0x1abc3198483036a 0xf8c1f386a90d5a 0x9c2278a95097e 0x42c04184910942))))) (q (q (q (q (w 0xb72069c2a70092 0x9c408844f01c2 0x1c94048871c840b 0x9c40882050e32) (w 0xb7656c8752840b 0x1b1a16fc4610775 0x18145778011001a 0x185c31487a90eba)) (q (w 0x4d416f882f070a 0x1284013823b0262 0x3ac20284010216 0x102455580f701f2) (w 0xb7c17783e085bf 0x9c23580e105ba 0x10141028aab01d6 0x168427d42dd8812))) (q (q (w 0x181429984d90406 0x18a40cd87a90e5e 0xe141c186170e4e 0x20bc00a837d00ee) (w 0xf8406180db01c6 0xb7438c872505de 0x2aac07580f901ee 0x42c2508027040a)) (q (w 0x20c06984050812 0x18b2024c2a70092 0x9ca069c5d10336 0x124426384a502ea) (w 0x3be077840901ea 0x3bc3b386011399 0x20c250846b0e02 0xcbc28d40ef8092)))) (q (q (q (w 0x5d6304847b063e 0xd842ca833f0631 0x28a102c27f0f12 0x5540ab83050512) (w 0x1ff20abc085029e 0x20e2139c2b7064e 0x3f408087050912 0x9c3a4871b08d6)) (q (w 0x11ac563804901de 0x137c13942a781de 0x29441c5876b0c32 0x119c3b887350bfe) (w 0x2a340514273889e 0x57c0b28143067a 0x9cc10286e50126 0x1c1401b80770202))) (q (q (w 0x128406180d901be 0x129434a84c7098a 0x12f43a386810922 0x1d24190875f0e36) (w 0x20c02480ef004e 0x294410c876a8287 0x1dc439a82730bfe 0x55c2ab86e5040a)) (q (w 0x3f40808705002e 0x131408584a1023e 0x12442528695098e 0x1c6c25e87470d02) (w 0x9c3a483210ebe 0x50c153808301de 0x1fe208fc0490ece 0x9c3a4846b00fa))))))) (q (q (q (q (q (q (w 0x1243b3814301de 0xe243b54157823e 0x29442308557003e 0x1dc439a82730bfe) (w 0x129425e86950216 0x1d24190875f0922 0x55c3828037004e 0x128408f823b0262)) (q (w 0x20c38d814301de 0x87210cc0490ece 0x5941a68305118e 0x86410286e50126) (w 0x4cc09881570e0a 0x1d7c0a1811f0476 0x1d1c190871b0d02 0x1d9c25e84c5098e))) (q (q (w 0x9c3a480830942 0x1a7a077c04901de 0x1dac477811f81d6 0x50e300844f0e26) (w 0x1c6a0abc60102dd 0x173446c416f8092 0x55c40282058186 0x3bc0a1816f060a)) (q (w 0x12602480830942 0x3be06c80df0db5 0x18643fe812f016d 0x69c16384670046) (w 0x191c2278187055e 0x129458c8747016f 0x1240418491097a 0x50e099821c825f)))) (q (q (q (w 0xc140aa8151010e 0x866190871c82df 0xf9c3598ab708cd 0x9ce2488a95097e) (w 0x86c35380b70d41 0x113c0c3849104e6 0x1260248083025e 0x5d2041c64f031d)) (q (w 0x127438140b785e2 0x5d61c1869c825f 0x119210dc44f092d 0x2c5a139c44f0ede) (w 0x20ba153c461038e 0x128c3eb82a70566 0x3dc38082730942 0x11bc50487cd01f2))) (q (q (w 0x1d1a139c049089e 0x20ba0d3c1a7072a 0x86c0bac1a702ea 0x1f3407c846f04e6) (w 0x17d20d3c049089e 0x12bc4a3421b882a 0x113c565846284e7 0x16642c7875c854f)) (q (w 0x9a42db8a170ace 0x29341b787ef0a96 0x128438c86030666 0x9c3a58349054e) (w 0x263c2da42dd8092 0xb7216fc62309d6 0xa9a16ec1a70642 0x9c0da43198092))))) (q (q (q (q (w 0x61c0ba846e836b 0x12840da875f089e 0xb740d383190092 0xb1444c82de836b) (w 0x1b8a16ec467058e 0x874498834d11f6 0x544587875d0266 0xce407085f10bfe)) (q (w 0x1c643a485cf1046 0xc662618af685bf 0x1daa18fc2b308cd 0x13d426f854b0e82) (w 0x118456a801f09e6 0x17fc50688d70942 0x11bc02087710e6a 0xb7c18c80f7089e))) (q (q (w 0x42c15384a1004e 0x6d402487cd01d6 0x15a18cc46b034e 0x2b5202bc1bb0132) (w 0x11bc0208461038e 0x42c15380f7089e 0x11bc18c831f0f9a 0xa9c07b84a3089e)) (q (w 0x71e0d380490f9a 0x3400980110029 0x1b7c03f84228633 0x173c1fe872f1262) (w 0xb7c0e3871b05de 0x3ac261802708d6 0x6d415384a10f9a 0xa9c0ba8049034e)))) (q (q (q (w 0x113c3e6846f0082 0x4c411d41758092 0x12450480f2834f 0x2bdc39241b582ea) (w 0x1ba20e3c46b0ea6 0x1fc03e86f10896 0x3ac0e3423b80ee 0x1bd20e3c0270f9a)) (q (w 0x17ac42f87550aaa 0x173c300869f0792 0xc5c19b8684854f 0x18042f382ef0c02) (w 0x119406182a705de 0x113c0e387cd01d6 0x1240ba81b5004e 0x138c3c3846e854f))) (q (q (w 0x65c2e6855f09fe 0x113c231837d10d6 0x174c1ee80270e92 0x3ac237869f0f0e) (w 0xa9c3b386010f9a 0xa9e0248175089e 0x12843008a0d0ad9 0x3ac30085710d0a)) (q (w 0x5d40da81c70f9a 0x6d615384a10092 0x17e40ab82050e7d 0x11bc3c385d30e36) (w 0x18043e680eb0d3e 0xa9c25081b50ece 0x6d60ba8049089e 0x5d40248a090e15)))))) (q (q (q (q (q (w 0x1d4c1908778838f 0x1dc2114205804e 0xa9e2358ac701de 0x62618a81890585) (w 0x159c16fc42f1479 0x1bbc55885290f6a 0x7ec03f81e50f5e 0x30c24481250736)) (q (w 0xe4c013875308d6 0x1254311887a83cb 0xb7415980230736 0x794232846704a2) (w 0xabc07b8725054e 0x1f34075846f0082 0x113c3a981c7040a 0x6d40ba8049004e))) (q (q (w 0x4cc3a1836e838f 0x173440241e58646 0xb74188870d040b 0xa9e23284a1058a) (w 0x180425a869f02ad 0xc5e07580c30567 0x28243e681c70df6 0xabc07b82a70092)) (q (w 0x1f3423780411412 0x71c0da8049089e 0x5542598010854f 0x87414c8233013a) (w 0xc8c099813506de 0x1a7c0b085fb0832 0x1c643048349103e 0x1c4c0ab409d8e96)))) (q (q (q (w 0x2dc3be8921063f 0x274237839b0432 0x113c06187cd01d6 0x71c0ba8049004e) (w 0xb7457f409d854e 0x11942338023044e 0x1f3407b8251058a 0x113c04e82af030e)) (q (w 0x2760da8049004e 0x15bc56983411095 0x61e25a831e816f 0x6e4336833f1095) (w 0xace07582b28433 0x1243e68317038d 0x5c4122835e863f 0x87c16f884b0432))) (q (q (w 0x17e41ee872f067a 0x1ca405b85d314a2 0x18041cd83950d3e 0x1b34325865b063e) (w 0x34455b86170c3e 0x3ac08580270192 0x1f34227846f0082 0x71c153809d0092)) (q (w 0xf4205bc175036a 0xc5457f41718022 0xb1416e81758046 0x119c15780f704a2) (w 0x11bc02080b708ca 0x113c0da809d0f9a 0x164a024c049004e 0x9bc1af409d8ad6))))) (q (q (q (q (w 0x92c0dc40b78682 0x1dc0808122836b 0x69e07e81a6838f 0x188a10cc3851635) (w 0x48a153c0c7019a 0x34457d42dd8186 0x8ac2ca431f8192 0xcbe113818e864f)) (q (w 0x1ee21cac3e30775 0x27943df838301a6 0x1243ac85410a7e 0x1ee21e2c37d004e) (w 0xf460be819b0cea 0x30c16c83390e55 0xf1423343e18b9e 0x150c2da82ad07c2))) (q (q (w 0x1db41e88541089e 0x9e02480270eb2 0x15042a1844f14dd 0x149a013c0270092) (w 0x15d4292404989ba 0xf4648f821c878b 0x13621f0c16d09e1 0x1d44ac43e387e6)) (q (w 0x155429984f887fb 0x113e19c88e0882b 0x1c5c41488490439 0x80410182570792) (w 0x95e1f282d08403 0xb421f2c0fd0d91 0x802236c0e10636 0x268c17242018336)))) (q (q (q (w 0x13e401881fe88e7 0x64c10e41ff89fa 0xc6c16a82d10572 0xff614a83fc88f7) (w 0x120e25684b30025 0x125638d83330ebd 0xc1224bc5810bf9 0x274c1ee449b84c6)) (q (w 0x1f403b837a8967 0x112c2998201082a 0x174c48542018336 0x17c08b44158af6) (w 0x59456685fc897f 0x131e2758466898b 0x20da264c34b10c9 0x7940b144e182ce))) (q (q (w 0x13ae191837283cb 0x164a278c1b715f5 0xc540c744fd8862 0x872283c2c5058e) (w 0x63a284c2950512 0x1944314451b8556 0xb140ba88868a87 0xd0457d4175819e)) (q (w 0xa844014557867e 0x15c619f86b48adb 0x15d625a83051009 0x8422ccc31102a9) (w 0xa1c0f2459b844e 0xccc18e836f159a 0xd244a785d30bf6 0xc7621683be83cb))))))))) (q (q (q (q (q (q (q (q (w 0x29122dec4270d21 0x9ca2f3c0f5019e 0x5dc11e4273896e 0x219a313c5f902ef) (w 0x89c28d462d82d2 0xf2436b83dc8a37 0x2142319c5f9069a 0x15f45aa46358a96)) (q (w 0x18e60268331047a 0xcbe43b832f0fa5 0x18fe25584b1128d 0x872323c4af0bd9) (w 0xa4446246498ab6 0x16ec09d849e8c97 0x69411b84f88ca3 0x8de30f863a834b))) (q (q (w 0x17a232ec1ab1109 0xc12330c55d096e 0x17b2331c8030746 0x158c2f74675860a) (w 0x18ea340c305043a 0x12d433a469184de 0x1a7e264821c8d3b 0x222a350c5691001)) (q (w 0x1840eb46a981be 0x1ab62e68a5e8d57 0x1fea357c6011371 0x173433046b58c12) (w 0x1ae6112899c8cc3 0x2421e8c31b07a1 0xbbc100409185d6 0x1b2e2e686748403)))) (q (q (q (w 0xca234ec5cd0d39 0x3c04d43298c12 0x26e30181e4801f 0x15220f2c53f0d41) (w 0x12d40ab409b8136 0x152625a859682af 0x205a2cbc185108d 0x802350c5cf0672)) (q (w 0x121c1cf42018b9a 0x3e1ea800e873f 0x15220d3c0d9034d 0x24bc18345498c02) (w 0x14861c18520860f 0x1b5e2fc87130e7d 0x46a343c34b0d0d 0xdca374c16700d6))) (q (q (w 0x58a104c5eb0412 0x1a1c0bc46f5812a 0x17aa343c5ff0746 0x89c4874717928a) (w 0x1d065b6856e8e6b 0x1bea3b7c13502c1 0xd3424b478782d6 0x1ea603c8124892f)) (q (w 0x12d42e7878f15d9 0x1f3641a860b0672 0x16a210ac2ed0429 0x1f5e1b0826910c2) (w 0x17b223dc0e108f5 0x5b437847f98b72 0xb240c587608ff7 0x18e43f7409f813e))))) (q (q (q (q (w 0xd6c348835e9003 0x202e04b81648d23 0x204625584b11539 0x1c8212cc2590439) (w 0x18ec04f4817896a 0x174c30086d6813f 0xc441ab8a8a8daf 0x115c3e38664903f)) (q (w 0xbec0dc894d0cb6 0x92c00d835d044e 0x2c741738a230f0a 0xbee07a82af04a2) (w 0x3d4157825112aa 0x208e01387628f8f 0x1f1e2818a230f8e 0xc54164822106c1))) (q (q (w 0x9c3e38706905f 0x20de13c81d88f8f 0x1b3a41cc16b06b5 0x5440aa80850262) (w 0x1b2e1d186ca82a3 0x198a21ec43d1539 0x180440b86d70b9a 0x30c01387210f2a)) (q (w 0x8da331c6670f8e 0x7640e9805d0496 0xd34133405d8582 0x15f40de8289012a) (w 0x158c10e46d782de 0x1741b0483f91ce 0x32c0b5827b06be 0x253c3ba405d818a)))) (q (q (q (w 0x9c1ae811902d6 0x180c399435d81ea 0x18b417a87750dd6 0xd744a681c900ba) (w 0x2c74173833d0496 0x1e7c2e980f5055e 0x140c013879b0e42 0x198c3e380c50196)) (q (w 0x9c3b1805d8cce 0x198e115873886bb 0x356309863101a9 0xd76013835d0e0d) (w 0x18c613d827f0dc5 0x71a399c0930149 0xabc3c641c785e2 0x1f1e0d882e68f1b))) (q (q (w 0x211e07a8841855e 0xaa316c0f50c59 0x1cfa015c331047a 0x6c44824849869a) (w 0xe6c07a8b50909b 0xeac29548518362 0x1f220e0c57f0382 0x3d45b188bb067a)) (q (w 0x15fe13485aa8757 0x16ae2f4855d1539 0x1faa31ec1b10c79 0x1c121a1ca550686) (w 0x1b441b47c980e6 0x246c4e485648fd7 0xa4410e48378d8a 0x215658983908523)))))) (q (q (q (q (q (w 0x5c224ac9570929 0x9dc2b841c18382 0x12a242ec36106b6 0x1cc091486195f2) (w 0x19c1c3883c90cb 0x1cb639687c4870f 0x13fc27d84e30a6d 0x7641be854b02fa)) (q (w 0x9f403688f70b2a 0x3de07b83da80db 0x9f629f89f30f7d 0xf6e29e853f0a89) (w 0x2414335824f1401 0x199213ec27d13e6 0x115c3214545867e 0x7403886290c2e))) (q (q (w 0xe6c2d183bb077e 0x160413288aa8c87 0x1a4c31d885c84cb 0x21761cd83aa8f7f) (w 0x1f5a433c3eb10c1 0x292c47684a10622 0x21242e047d78aaa 0x250447745c18c02)) (q (w 0x187c07b89f89093 0x3de19f85710cd2 0x144a14dc0650535 0xef2438c8bb05c2) (w 0x174c55e487b80ca 0x6962f181a49107 0x762445c0af01a9 0x9ec41e88d509da)))) (q (q (q (w 0x5b436f44ed8856 0x199418982c2912f 0x6e44a6865b0316 0x1ff417280f90312) (w 0xf6a0dcc2af1096 0x143a1edc7c50856 0x13622a0c5410a7e 0x16ec23e46118c22)) (q (w 0x22ce22684849163 0xb9a45dc1ab167d 0x31406588bb0472 0x1540e148bd855e) (w 0x239a45fc5250a46 0x180439d48c58b86 0x233e53483b08e77 0x17021c8c5cd0721))) (q (q (w 0x4d424f85c18b76 0x1da246bc7210956 0x17ba312c86b0c4a 0x23662ad83318662) (w 0x23863b180270ec9 0x2652472c06b0dd5 0x9c54e48e98706 0x20409548f3938a)) (q (w 0x1754485408181d2 0x136c47bc41101d3 0x3fc040800d11f3 0x121c3078a0f020a) (w 0x20625584b50962 0x23ee20780110761 0x10442dd89bb0b05 0x11f411e834706c6))))) (q (q (q (q (w 0x183c2ea864501d2 0x121c30784db11f6 0x20604084ab0962 0xd1e1bb837908f9) (w 0x121c0088013001a 0x2042eb84ab0962 0x121c26b8081082a 0x121c26b40818c1e)) (q (w 0xde43ea43638c1e 0x4400984d786ee 0x12c424384370f82 0x121c26d47c18956) (w 0x1f0404044db8c1e 0x852040c4db06c6 0xc843078081068a 0x8562db88b08103))) (q (q (w 0xd162bd83a71559 0xd8e08c80190229 0x136e3bc8a190f05 0x26223e0c5d51579) (w 0x281408a811b0072 0x223402a83c69163 0xe400e869680ab 0x45408d846908ca)) (q (w 0xad401d8afa911b 0xb9417483630232 0x11f215ac93f09ce 0x1dda47dc5c30b92) (w 0x1b247ec775004e 0x1b042a9406d885e 0xc8c1b649058cde 0x24460138794921b)))) (q (q (q (w 0x1d8c4358b0b0e91 0x24860e78664923f 0x6044c3822503a5 0x1154248846e8303) (w 0xe561f38394844b 0x13fa22ac0270d9d 0x17fc47646cf8aba 0x17c42ae878e9247)) (q (w 0x1a352c4b70d4a 0x1e15780c901a2 0x5942ea84190bf9 0xce06480328833) (w 0x57a494c45308c9 0x24f623f8a0b082e 0x46a4a0c40f0761 0xfb246fc11511be))) (q (q (w 0xfbc0554945819e 0x1a5a4a7c38f07f2 0x20c427749518842 0x14d624385349063) (w 0xc640ab883501cd 0x18043898347090e 0xf642c285d50e76 0x12124aac3cf07a6)) (q (w 0x11742ea837906ee 0x2554580816b1572 0x11ac1e783d307b2 0x255e22e848492ab) (w 0x15224acc33d0f81 0xc644ac835b0622 0x121c36c81150186 0xf6435d834701d6))))))) (q (q (q (q (q (q (w 0xde41e783d306ee 0x11f218cc5d512aa 0xddc4ab447d891a 0x15262ea846b06f2) (w 0x17541bc837708fa 0x33430f43198632 0x1bc59b40c7818e 0x42c261847c8db3)) (q (w 0x11f62ea837906ee 0x11ac23e845d1571 0x12141e783d907a6 0x11f62ea837906ee) (w 0x251c23e86b51601 0xf3c1ec83d30632 0x21c0a6447d8baa 0x23d611788f48d6b))) (q (q (w 0xf3c23e84551389 0x294222ac3d907a6 0xf44e1447d8c0a 0x10ac43f883d0fbe) (w 0x25561c184a50946 0xb0c16280d1031d 0x1b52158c3130562 0x48a4abc0db01c6)) (q (w 0xe0c3c9495981c2 0x1e403986d492bb 0x1dc03e86d492bf 0x1ff458e897692d7) (w 0xbfe17f890e92df 0x28a45ac16d1169 0x74a4b8c0ab0826 0x17c44d497384f6)))) (q (q (q (w 0x2e405f814c9137 0xc442d78830817f 0x16f20f1c1e308ce 0x88416445bd8842) (w 0x3fc38242c98446 0x2d3c3b44831820a 0x424083834692eb 0x1841d2497993ce)) (q (w 0x25ee215887f107a 0x30221fc43f0865 0x29e41d840c1857a 0x17c30c43b19196) (w 0xa43e448cb80ca 0x21ac47a84ff0146 0x11342e2846306fa 0x1d8c10e81310292))) (q (q (w 0x22a424b815f090a 0x1b94380871b0206 0x1d7c19e8a8902d6 0x178430185fd0ee2) (w 0x12842fa85ff0bba 0x1754209840f0822 0x128420e84d311c2 0x104c07487668827)) (q (w 0x1c6a209c8e10822 0x104c1f88433095e 0xb9432d81b48827 0x29422f0c61705ce) (w 0x260c4fc47c98c0e 0x261e526871a90d7 0x180c313c5d50c4d 0x17f44d885f09313))))) (q (q (q (q (w 0x10ca4cec4d30942 0x1944324499f812e 0x10cc25786750bde 0x98c38d8305105a) (w 0x17fc47089650596 0x19462bb82ca8c93 0x1cca33ac37f1129 0xf41d2473380e6)) (q (w 0x118a44ac3bb0782 0x57a231c0cd0d2e 0x24c1fe80570286 0x88c1af40578212) (w 0x88e0b48a6a8287 0x17e439f82630be9 0x268e1788ac68e7f 0xb601683f9071d))) (q (q (w 0x8c6184823104b1 0x228c065801b04a1 0x14ac27185388197 0xe4c0eb81a90a52) (w 0x72458583bd0b12 0x159c590425980de 0xc2613d8a7b03ae 0xeba13ec50304f9)) (q (w 0x115436943f993ae 0x341c686ce8b13 0xd2367c5d10346 0xe3427f403581ca) (w 0xb621c6c5d10346 0x1b4e2e881a1066e 0x15862e881a10ac1 0x228e06e80e50b11)))) (q (q (q (w 0x269638380270e11 0x1d3c4d5c0270ea1 0x17440d088589363 0xf401d88a090b3) (w 0xcc62b183309143 0x21924d9c2ed06d1 0xaec22a48658202 0xb442e881a305aa)) (q (w 0xd8c021896e88ab 0x3d45b187db05d2 0xb940da82e68fb7 0x31c2298260836b) (w 0x19432786550c26 0x180439f496f80be 0xc224dcc4b50b9a 0xe4c285876b09c6))) (q (q (w 0x7241df8a7b123e 0xc2613d88b700de 0x159c12c850b0ed5 0x152c59a42598b0a) (w 0x15ba48fc76902fa 0x6460c8864f0d6e 0x2b4c08b82a70d99 0x89c1ac81af05c2)) (q (w 0x247c2c7824f0322 0x2a4c45b876b09c6 0xdf4508876904f6 0xefc21083bd070a) (w 0x9ec0378b2f00de 0x1dac2eb82588323 0x163c2ca850b0766 0xc242eb876a84b3)))))) (q (q (q (q (q (w 0x9ec45b85870a16 0xa9c22884668613 0x161e345868f0cd6 0xecc2c38b2f0749) (w 0xc242c984270842 0x22dc0c8804304b2 0x2384013876d04f6 0x11a20c8c70100de)) (q (w 0x4cc0b1425988c6 0x118e2ff89ba8613 0x10f22c3c4b70d01 0x14f4482443d886e) (w 0x1a3e2eb89788d03 0x95a0d2c5df0349 0x173c31942578b9e 0x139e1a084e68bbf))) (q (q (w 0x1b20f1c0cf03c5 0x342c4406d8392 0x1ade01387968c67 0x3c415346cd8f46) (w 0x1a8a482c11b0232 0x266452246a3884a 0x2414032805f0472 0x128c0b586950796)) (q (w 0xa9c4b4491f894a 0x2414032805f0c46 0x12d419c8154920b 0x21f643e81d292d3) (w 0x23b217ec2fd1369 0x183c4e849798c1a 0x26ee0138798936b 0x1e924e1c6810b19)))) (q (q (q (w 0x10ec39d49bb9376 0xf5a21dc9bb079a 0x24d44dd843b11ee 0x33c37443d79376) (w 0x12d41eb84d88877 0xc4441643d78c02 0x534118816291ef 0x1662457c8af0262)) (q (w 0x233c10a45998942 0x27360678260919f 0x127e09a84ad093d 0x1aea1fcc3f91191) (w 0xbc41b844ad8fba 0xc5415546bb8542 0x27dc07b45078a0e 0x1f7601c88a081ef))) (q (q (w 0x119422884530431 0x3fc54848a188d2 0xfac34b49d1890e 0x274e1c1846904c2) (w 0x1e842e78a610e45 0x13944a2876501ae 0x16d417f8a9693af 0x25ec26f856b03ca)) (q (w 0x1a5c311868d0162 0x102c4e983cb0d2a 0x1d8c1c1887f0b5a 0x29ec030854d0a9e) (w 0x10ac276838711aa 0x9ec470846b0eda 0x128424a88028163 0x189442780c31112))))) (q (q (q (q (w 0x183c1c1858509ca 0x1d7c47080810e02 0x17640d789d285ff 0x162c4818919116e) (w 0x252c21082ff0a96 0x23843b680810e02 0x12844c342ff8ebe 0x162e2a5838308d2)) (q (w 0x1dac27985d70091 0x1260d481b1039a 0x13cc2d88b1705cd 0x7944bd41cd8706) (w 0x1a5434b868d039e 0x744274895b0816 0x15342a7858b039a 0x16b43af846b0eda))) (q (q (w 0x124030894b070e 0x20f421583bb0726 0x23841c182ff0ece 0x7242c284e50a72) (w 0x213c47489548093 0x1db417f87670092 0x1261c188e108d6 0x3a20e6c39f11c1)) (q (w 0x7343b5891b0ace 0x2c40c882f30ece 0x23840e48049069e 0x6b428740498ec6) (w 0xa7414840b18ad6 0x7362dd88ce835b 0x13420e7c5cd1451 0x194432441d1883e)))) (q (q (q (w 0xa7619d8a288523 0x281a17fc0df0f51 0x92428944e982da 0x69c38244f3848a) (w 0xb9c4ee85108a1f 0x14462d9844d0b5e 0x2382289c3410c39 0x22bc45242918522)) (q (w 0x1ccc2198319012e 0x28bc0438413096e 0x24d40818807103e 0x17f419e871b06b2) (w 0x23542b3854b133a 0x644215895b0dca 0x1243b485cd1262 0x1d9c3b885d504f6))) (q (q (w 0x1d8c47082f30ebe 0x20f2024c7490522 0x2244024419191a6 0x260c10c404991c2) (w 0x10e621c843e8633 0x267a21fc6070d75 0x1fc05580a90112 0x1f741df456b8546)) (q (w 0x10e42b5439d873a 0x69c06f87048873 0x13a437286d70176 0x128438d83210ebe) (w 0xa443b8842b099a 0x208c3b287670092 0x1284354850e8177 0x201c266833b07fa)))))))) (q (q (q (q (q (q (w 0x10e43b884c50856 0x2ec2ea8049126a 0x1d9c38d84e90dca 0x2ee41187650206) (w 0x1d9405d88910ebd 0x22443b240bb9046 0x107c48f43fd9046 0x5ac3b684cf09a2)) (q (w 0x1c041fe875f0ec6 0x1bda05dc7670176 0x2d4206838304ee 0x216c215891f0c82) (w 0x1a8c36082910ee2 0x1d7c0b58763120a 0x1c0405d87670eda 0xc8402443fd87fa))) (q (q (w 0x240416f456b87fa 0x25d4242458b8f12 0x1d8c2ea85bb0b9a 0x1d9c21588230eca) (w 0x9841c988b28b6b 0x2d4183464990fe 0xe1403882690c56 0x13c1dd83bf1156)) (q (w 0x10ac08583930752 0x1c1402b8037806e 0x1d8c05d81c901b2 0x1fc3b887670e36) (w 0x208c3b280490dca 0x15c382404f87fa 0x1d9438d845b08ee 0xff4024807f1046)))) (q (q (q (w 0x121401b850e80af 0x20c4027812500ae 0x1c6c05d85d50392 0x1d9c25184a10ee2) (w 0x1fc41187650ec6 0xde1fe80490dca 0xa2441082650bf9 0xdc3548085060a)) (q (w 0x12842c586e500fe 0x1754024842b09a6 0x1d7c411876507fa 0x1dc43b3871b0ad6) (w 0x8fc04740378522 0xc142b185f0809f 0x10cc04a84b7043a 0x1324284807f1156))) (q (q (w 0x16d4024816d0dca 0x24d41fe87710206 0x1d7c38d88230eca 0x201a02bc767006e) (w 0x25c20c80a3010e 0x40c264850900ae 0x5b4372871b00fe 0x1d9402487670ebe)) (q (w 0xc8401b83fd1046 0x289a02bc04907fa 0x1dbc44088070826 0xa8c21c810308b2) (w 0x5b4372871b00fe 0xdc02b856b0ebe 0x124411876507fa 0x3a447040378ece))))) (q (q (q (q (w 0x3c425f4049806e 0x152c1c1847280af 0xc142f787691026 0x1c6c25a869d0aea) (w 0x1804024833d04c6 0x23e47080370f82 0x1894380810f1421 0x12142a584870726)) (q (w 0xc142dd85ef0fca 0x12425a82630e7e 0x23c07587630baa 0x26e43b4803711c2) (w 0x17e401b88e10baa 0xdc30088e10baa 0x1a5c23340378e36 0x23e20b84748093))) (q (q (w 0x28c1fa800f0885 0x3e04980730152 0xa3a05dc1ab10f9 0x8c42d3410f85da) (w 0x27142bb84350bf6 0x155447684ab0962 0x43c01b41ab8cfa 0xa940348b2e821f)) (q (w 0xccc391406984d2 0x5e60bc87a4847f 0xda132c9d70f25 0xc8c3914289865a) (w 0xa4607689fa851f 0xbca152c3ad1191 0xcb6092812700fe 0x106a1f2c10107c9)))) (q (q (q (w 0x2862c082670142 0x4e415e814b11cd 0x24c499821d0d92 0x2240438097012a) (w 0x1440504139810a 0x87449986c900a6 0xc240b281350262 0x224043813902c6)) (q (w 0x1460438807010a 0x2f404b88451265 0x14c182891480a7 0x14e04a813100a2) (w 0x25402983050299 0x4c40af813100a2 0x28621b848280a7 0x7a43bd816b0231))) (q (q (w 0x29c02c80a10f5a 0x1c34457814f0146 0xf940ae80b9017e 0x4c4028805301d6) (w 0xdc37a831a80a7 0x58a050c7970bce 0x2843d68483012e 0x41c386814f0f46)) (q (w 0x4c402883e50172 0x14c098816100a6 0x1dec37a83228143 0x28602981310142) (w 0x14c05080bf02c1 0x164a029c0510262 0x1622050c3bb11ba 0x1f1c3cc40b981fa)))))) (q (q (q (q (q (w 0x1e4c157805d01ea 0x1e7a05ec2bf0e9e 0x92c2cd40bf804e 0x3f617382e505fa) (w 0x1f84173824b09e1 0x71c05c4135855e 0x4e605981991346 0x27f20a5c9cb1161)) (q (w 0x9c390414f8caa 0x24443d0415d8e46 0x7a618987d0838f 0xfd4125c4110885) (w 0xbf625a85ee857b 0x1dd21f2c0270e45 0xb521fac77b128a 0x35c01b43fd8636))) (q (q (w 0x30c1fe871881af 0xfd61fa870287fb 0x104e25784b71539 0x49417f807306f1) (w 0x2e605c812686f3 0x15c407c801f0c3d 0x2abc16182c50312 0x3e6157884b05ce)) (q (w 0xb94171803f000d 0x4142c44007855e 0x106e1a08740882f 0x19743ff81af063d) (w 0xabc189831510a6 0x105c4f3431f84f6 0x105c07f89e6882f 0x287c50d80b8882f)))) (q (q (q (w 0x10ce12283588173 0x58a21ac3830e9d 0x1ad221bc095069a 0x4c421b83d10636) (w 0x21c1e840dd81ba 0x18ca0a6c437029a 0x1f340ae44398022 0x99613287a288e7)) (q (w 0x17d221cc0130871 0x7b44bb44758af6 0x1be20f6c5b3056e 0x134c42d82b7885a) (w 0x11de4e7890e885b 0x120e25784b70871 0x2ac225fc8e50231 0xc0c17344f18352))) (q (q (w 0x85410d81cc8a13 0x41c08486d0839b 0x143e0d88972842b 0xc72289c33f0a25) (w 0x17b22b5c6e3111e 0xda1c8c5ef0722 0x1954197432b8656 0x86c3ea45758c3e)) (q (w 0x22444d8421b8baa 0xd2408386148aef 0x1606013874e820f 0x221a2c5c45b0d8d) (w 0x33c2d885af098e 0x28c0258940898f 0x166e0478087114a 0x1a5c12c899904c1))))) (q (q (q (q (w 0xeec02f841f084a 0xe0c14d8a110b5a 0x24dc36786c684b3 0x7842f845b5926a) (w 0x15742e684e309fe 0xdf44f8804883c3 0x46c032805f03c2 0x5c42da8037019e)) (q (w 0x1d5438c893509c6 0xe9c1d6874f04b2 0xe54250816b0eb2 0x26c42bb874b0726) (w 0x27a418d820c8093 0x1a3c04281a301ca 0x96424687510eaa 0x1d6401b874f004e))) (q (q (w 0x1e443ae810b0986 0x5ac02484d3083a 0xe4c2bb874b0ad6 0x1d3c067888c81cb) (w 0x109420f875901ca 0x1d2c0b5804909a6 0x1fc2024c7190aee 0x5ac3ac874f0d46)) (q (w 0x166a072c5770e96 0x201c26e837d11ea 0x3940b2898b0c82 0x23c08a849901d6) (w 0x1d5c0b5856b0b02 0x9643aa85cd0092 0xe4c2bb874b0e9e 0xea40b840e58eb2)))) (q (q (w 0x8340d186a50d8e 0x33c01b89370672 0x24d408580e50186 0x1d542e685810ea2) (w 0xe4c2bb874f04b2 0xc22072c7190eb2 0x9a40d68a71067a 0x23c02c87190152)) (q (w 0x1d741c9856b0092 0x394268841d1432 0x1262bb874b02d6 0xef408d84610e9d) (w 0xe4c07284cf0092 0x1262bb874b02d6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,3173222820734786797589),(6,119860593524869),(7,72543814110942078954512519),(8,119860593524871),(9,119860593524883),(10,85771705958532),(18,936845489248256133),(19,712789),(21,135256105033917),(22,1613965),(25,1787975784867209222),(26,59244043621148172366184581),(27,1474612),(35,972895727280881799),(36,896308691333349401),(38,12953559214),(39,130302598029444),(40,1026907036435193956),(41,8412422443576889213028),(42,132506655170695),(43,1677885447),(46,8523206493555462152217),(52,596751783588143081378776686617),(54,9003092097782495125521),(64,123709488111769),(65,14315123785353289572356),(72,123708011618473),(77,125907034874013),(78,508963388110798895),(79,1000287592003342115796875902982),(80,609136323133165821067845468208),(88,508963389318750249),(89,7121289988698641997972),(90,62128782958640),(91,62126769430560),(92,72543518999079440516022417),(93,27490945146916),(94,7895963151853607624729),(95,16107044951),(96,7748474768760792842387),(99,1824004580007124998),(101,29139205824517),(105,1040457421158785193),(106,3099161102320341663748),(107,8412152194057900466201),(110,99516339609745),(116,15973753047),(119,8264848494286016135264),(121,83569326587928),(123,2150190459931704790377071915450372),(124,32040260853939468195242022),(126,3910998007541037047830),(131,118210453282963),(134,132506654875825),(135,132504104411188),(136,508942496181723153),(143,17181302807),(150,9002857846829123764256),(151,83567179104280),(154,262474420308416722501153996804),(156,4868332966698653391481854940618900),(160,981889732597473426),(161,292768064733552672),(165,262473817284528615862038634516),(166,6936791009569344225425),(167,122105234464770586342391812),(168,66497856761722834489753684),(171,123706736353428),(174,1753244),(183,990887586070429841),(184,981897982156013608),(186,16617074122983131224814913216523157510),(187,15369511103),(188,1085485170691981398),(189,132504910045341),(192,463926289976598566),(193,46732801286149),(195,127008693788820),(196,454899300049502253),(198,10773132750418941878276),(199,10773348923201055662084),(200,55616233081561570181939221),(207,828761848849604741),(210,77682044230938697873653928),(211,120956816400531),(213,9445818459158669344854),(217,1153027620096901292),(218,10847144909993683369990),(220,2150187988283678254020764377661480),(224,4990044759108813277451255473561640),(226,1949889),(227,15034138720),(229,292768064666509353),(230,9445840985953234780375),(231,125908846870701),(232,53332622827552),(237,4169428084752600719385),(241,77379369477638995556343833),(242,34156250045217882449068076),(244,382841706414252057),(245,12012994598),(246,3210111799784886149124),(250,15089914069593136472110),(255,9003056068993060470933),(256,1085493416425758873),(258,125909182677180),(259,17181819073),(260,633899053444575281386773512376),(261,140744401141801),(263,436884902009765913),(264,3910998007541573992492),(266,968379483135443008),(267,441403896880578610),(268,32039855016569794759639046),(269,1153040266292773071),(270,12483674284),(273,53327991848977),(274,51133398310982),(276,88255274414892394825711620),(280,12819341489),(283,262462935623810849065494691844),(284,218254736023556),(285,6678482547141717557264),(286,12953575596),(287,117660697731158),(289,56630687809577),(293,1080995317242536140),(294,8855247886883912065045),(296,3557064724),(298,1153027619828400285),(299,1153022671824650388),(303,131404324577447),(304,55531042127892),(306,1026938368556343321),(313,995408780232728640),(318,33853723433401847286186060),(321,3726656680788855595061),(322,14905446628855839596585),(324,12953559092),(327,963876435814367318),(328,2150190451166439119284305637072900),(332,106115355779217),(333,55530035027973),(334,1099004217925148829),(338,69823804979442337566736519),(339,1842018978516606982),(340,8855513613009849483408),(341,1319612968828518444),(344,722987209224391705216009207848),(345,123705595428887),(346,32038932575764623671894038),(347,1080943082923106385),(350,1080995317242536077),(356,29140346839060),(357,16175186135),(358,6678482547142590365841),(359,2015425),(360,846777897163456660),(365,1112492474403037332),(366,828746454143139861),(367,62129789476881),(381,3763527633344072458260),(382,1153051262079959197),(383,7969700589106730508421),(385,262474118076930293647676858374),(386,12685000861),(387,123314603001751481291939888),(390,9076897086833086128283),(391,14429962351),(395,123705594404885),(396,2150190463257173230615574266175506),(397,103915996954781),(398,53331011706888),(399,279806489139340874396209684521),(400,12953395353),(401,106115557081245),(403,508950741579571237),(404,8301904131263621701780),(405,106115556941876),(406,65289078619646335535710353),(407,88255274563517779733061636),(408,1153042464644800685),(417,140753663287468),(418,1044962122311327951),(419,9076770979991910400132),(430,127005673848919),(433,17593863946245),(434,1026941673467519124),(437,210474893807917694734290722820),(442,15302434948),(443,109411205955716),(444,534853873601235722806479700113),(445,124804368744580),(448,454917444944371744),(451,508962289739964421),(452,56631627382820),(454,8707894651364148945029),(455,13691822212),(456,9445813950609830150316),(458,6241755206),(462,5839126535),(463,1040455223410622617),(465,17181761711),(469,1152978135294722073),(471,117661570228358),(472,9076834032590415126734),(482,74357830281905344559308966),(483,132506655170726),(484,12685058222),(485,1837526928123871308),(487,112709740839044),(488,99517480665245),(489,113809252466820),(491,126458937974886),(492,120406322233476),(493,16107004001),(494,140753998561452),(496,53332488495121),(497,1153051811836035277),(498,14362574933),(502,454910295165706260),(506,8412580072307189784617),(507,14429315135),(508,4990044759108665640454318596604038),(510,604170356437490938178124972053),(515,56631426146372),(521,121509860581460),(522,15503990991),(523,8855477605656192819332),(524,118211393077398),(525,274854729019061316246774956076),(529,8265105216507475050632),(534,1080943081916432416),(537,292768064666460199),(538,92365755293736),(539,11745312913),(540,131956026753228),(541,382841706011369489),(542,1013429776952729684),(543,1085473625820438681),(546,14610298723676822290476),(548,131956429430928),(549,1031423831812808851),(551,828761848245624985),(554,69217939977471082215030897),(558,84122774044758),(561,134156593365165),(566,6789217066326187810969),(568,179771359150084),(569,1026944424461377684),(570,140753999028431),(571,3910984491794084233254),(573,73751264213558706180432025),(574,16175128801),(575,118761685827734),(577,131956228079773),(586,12684099636),(587,16510476463),(588,52232909922324),(589,131404458860701),(590,106113073053720),(591,123709756686493),(595,60480052314153),(598,1153052360920580246),(601,17181884588),(607,648564527977406486),(610,1108017465165070486),(611,454917993894682649),(612,12550643862),(619,972895726811005060),(621,8855446067256540790816),(624,508942496047505425),(627,35737282281494),(628,53332622712849),(629,9445602261634255274141),(630,4169419077551399444488),(632,1085495069048881191),(633,56629546852399),(637,1062977070777794724),(638,508967237542346769),(640,131401304367238),(643,144296340242932890410413489578641318903812),(644,2150187975286360548523756845449222),(647,508963387104108580),(648,1108003712746020902),(649,1751958533525987372),(653,262473513724754995070386872324),(655,7969862727489610219653),(656,9445187876036402389033),(660,1071984270166769830),(666,123709488152729),(669,1892545),(672,7181492262),(673,2400521),(674,14499618259234564980780),(675,17247764544),(676,968358042323173508),(680,1639371844329504812),(681,1639370194458083372),(683,32038932580268222359584772),(688,8449626711987857039533),(690,1648379043718479918),(694,5192861425690783130726954893025428),(695,1648378493358686254),(696,1819512527936544812),(698,247613699486277895393197998084),(699,12953387048),(703,97315973308454),(704,11275001896),(705,1080995317645164718),(707,1153034217032368285),(708,131951194325124),(709,7933050303584452771880),(712,9445602264933125562513),(715,56631627259945),(716,707146514753626173),(717,8486398587000874836113),(721,6912925703),(725,77380255497889513020702804),(726,53332421550148),(734,4169441595001659932753),(736,15101296851),(748,810733705034899477),(749,13355786320),(751,140753999012021),(752,30829453254736495840903172),(754,56628070391833),(776,1085491220020068545),(777,213856219611140),(779,216055242866692),(780,218254266122244),(781,97313691607057),(782,1751958533056086060),(783,222652312633348),(784,3318039),(785,224851335888900),(787,140752858046657),(790,436896995362414609),(791,2028401911310838193864330094723078),(792,756683909819277361),(794,9003056068993060020293),(795,132506520559773),(796,15503728829),(797,14905446628856040955950),(798,477438192128532521),(799,1013431426019229760),(800,6375989316),(801,3800421136334898528272),(802,17181630654),(803,1153055659723817117),(804,74356870681846864499310612),(805,1085481871150817416),(808,16174997711),(809,6936804533558808641621),(811,3350821),(812,3186983),(815,130299644903508),(816,140752857964701),(817,4021840617514677665829),(818,1769972931565568044),(819,1974503),(820,1783483730447679532),(821,1769972933713313868),(822,1819512527466643500),(823,1842030525603495980),(824,436884900734509078),(826,53332018872397),(827,508966136890007569),(828,8264952076524132671509),(829,702640711069343769),(831,508960089911697440),(832,4021840609816753848364),(833,16174997685),(834,140753595891862),(835,16175128757),(836,43985163067417),(839,127008090284164),(840,122105677222655503794348064),(841,1824016129241759820),(842,1783483732595425356),(843,32039670540121858879045636),(844,55531511914532),(845,60480052453417),(846,1153047413789147293),(847,95669055627414),(848,101167217746067),(849,53332018831392),(850,1098991021638000788),(852,8117414155484079988869),(853,26391030841351),(854,125909182415005),(855,135256105296079),(856,1837528577726980174),(859,15301640279),(860,4132561606655657517102),(865,1108018012437807285),(867,756685010740740136),(868,1026900988382969956),(869,1153048513569587357),(870,15302574180),(873,1031423832416952468),(874,963850593599782998),(876,382835108136296470),(877,1008886589873487968),(880,140752253198397),(884,35735805788177),(894,9194569796),(905,15503990959),(907,140753864597692),(911,7121298999747664085137),(918,131948576514089),(920,131957302001805),(921,936832844864520327),(922,3910984495093021786149),(923,486444289657053225),(924,4021840617514677665836),(925,1080990369507369166),(926,140750441873565),(927,140753999134940),(928,33551602663459632861003820),(929,106115355779241),(930,55528894308372),(931,15053020599040051159118),(934,454900949786730537),(941,1085467027878158481),(944,262461424171356899302904479748),(951,120409275211926),(953,604187283133148644795462353041),(960,22542538678277),(962,4026966036),(963,702645111263600673),(965,15101255873),(966,55529364168745),(967,72544293960510362747117716),(968,508960090381361177),(974,1099008066215854237),(980,7969682573058819367045),(985,140752589619357),(989,7305658334849832984711),(991,2292174755704676234238282495803424),(992,15101255870),(995,56628204609558),(996,16175128769),(997,414377900465774601),(998,1026944422246588564),(999,8412399899736201928725),(1001,46733271146521),(1003,77380144830940809326501920),(1004,382835107532316694),(1005,391859351230611481),(1006,5838544903),(1007,62129655373895),(1008,4161183766),(1009,1892527),(1010,118761685926038),(1011,118761685926041),(1012,84122774044756),(1013,35736879661073),(1014,60480052568134),(1015,134155184119996),(1016,3911137635074820390988),(1017,14765531317),(1018,123709823844545),(1019,1044961022799618212),(1020,140752723869884),(1021,8412363870939988369441),(1022,5838979091),(1024,134155922538689),(1026,134155519885500),(1027,1564844),(1028,292763115857453076),(1029,113812205387921),(1030,106115691282516),(1031,134153035948125),(1032,123709890871380),(1034,32039854985043497118449708),(1035,15101304916),(1036,77380144655278989490192553),(1037,7181475925),(1038,140750441873584),(1039,73752592072835554580340769),(1042,3172948079714691497988),(1043,84122639433780),(1044,1022420481855627428),(1045,1153054010523623612),(1046,1153054009516851357),(1047,292763115857379348),(1049,46733808001044),(1050,140752589332637),(1051,14462751813578181165097),(1052,436884902144081945),(1053,1652879343401680972),(1054,62128917086216),(1055,71636418833024294757712029),(1056,56628405936150),(1057,4026966052),(1059,463918593932075033),(1060,56630687809558),(1061,4161183782),(1062,56631627538473),(1064,56630687637529),(1065,454892702644117542),(1066,77380107959970117470134462),(1067,1026926273861558336),(1068,1031448572636602541),(1069,62128917282848),(1070,140744401281049),(1071,55531511914578),(1072,3911128627875431432268),(1073,1153027620096827559),(1074,828746454008995975),(1075,4021867640762514702414),(1076,53330877554705),(1077,56631425908743),(1078,83015275585556),(1079,81919790981188),(1080,495452589698629695),(1081,7305658333200229924999),(1082,508960088904769561),(1083,46732801245209),(1084,60480052248614),(1085,38487470579717),(1087,55531042111558),(1088,120960977617053),(1089,15503990974),(1090,4169419059958408093734),(1091,382835108740366361),(1093,3099161103420054618116),(1096,1761473),(1097,4132561614353581309996),(1098,12027736550504988786756),(1099,702640713217089569),(1100,454892702778163205),(1101,2147688455),(1102,3557081110),(1103,75318694191126),(1104,3911124121526621863942),(1105,1080963426908545158),(1107,238708374114582547),(1108,16510730427),(1110,7674552683927042113669),(1114,436884902009708561),(1115,26391030841369),(1116,60480052420678),(1117,32038674240281149647765508),(1118,982956429866872753465600450581),(1119,74357719601440902301991080),(1120,382843355748802580),(1121,62127104729096),(1122,1112493574183149725),(1123,8117414164280441471121),(1124,8523413684433733386406),(1125,218254735982601),(1126,756688860172288040),(1128,8412580035474758303764),(1129,828746454142197769),(1130,508966136890007593),(1131,15101288532),(1132,1153054010523525293),(1133,9076870067985173766183),(1135,218255205802004),(1137,62126970511368),(1140,59380540940373),(1141,105014636109975),(1142,140753663467708),(1143,56630687973398),(1144,1022418282630906004),(1145,119861130412236),(1147,1153054009516597309),(1148,1153045214162247887),(1149,118761685827763),(1150,14362869824),(1151,16510337135),(1153,129757473153181),(1154,224855832395801),(1155,125359157444704),(1156,17181884479),(1157,16510730465),(1158,9445602264933327028381),(1160,15033172055),(1161,22542136057878),(1163,508942496047636512),(1165,60480052568105),(1166,73751411481224184024399904),(1168,118780872928278789386240038),(1169,16175112380),(1170,2324505948611653345288),(1171,17181818943),(1172,50583239294995),(1173,132504104698032),(1174,1107989969521737776),(1175,7584178224),(1176,1098940437995462673),(1178,14698602653),(1179,118209647976595),(1180,17181630527),(1181,140752186679453),(1182,7969961798434873802886),(1183,4160954387),(1185,56631426072617),(1186,454910295165706265),(1187,981897982156210240),(1188,1108004270019067927),(1190,30829305680793252013326340),(1191,887305893347131524),(1192,279806488549036065635348561924),(1193,130299712094288),(1195,7896021699202881994838),(1196,6789217056979600720008),(1197,62129789739056),(1198,117654522871877),(1199,7895895594564756512854),(1200,15973671102),(1201,134156257861820),(1202,16174997694),(1203,283753167555133465),(1204,1013409432497979532),(1205,7895967656007152246870),(1206,59380406648917),(1207,1319610221861216265),(1208,932341889620869256),(1212,132506520658108),(1214,16175128791),(1215,22542136057863),(1216,118761685827607),(1218,382828510462550021),(1220,15369691329),(1221,56631426277455),(1222,22542136057876),(1223,224308627218493),(1224,47833453633555),(1225,12818202662),(1226,59380540940356),(1227,55531578957860),(1229,118761685434439),(1232,17247895616),(1234,14362542104),(1235,454917444675936324),(1236,118761684787223),(1237,117659019157544),(1238,972861642084851847),(1239,103908211408928),(1240,14362673192),(1241,7121298999747328475289),(1242,1013416031782568093),(1243,7181475908),(1244,135255299989661),(1245,15436791910),(1246,56630687506451),(1247,16174997697),(1248,16174719149),(1249,279807698028244488926941003820),(1251,132504104698001),(1252,56631627472937),(1254,454910297111961625),(1255,4094124070),(1256,123709487784083),(1257,269902968825057839341090422788),(1258,122407650382620728698175556),(1260,1080987069898653895),(1271,792713258406576263),(1272,53331616104480),(1273,60480052568151),(1274,463924644199129120),(1275,56629211316271),(1278,88255311515560969450618884),(1281,4161232934),(1286,140753663467740),(1288,55531042029576),(1289,1108009217821393049),(1290,62129655521328),(1292,62128917299232),(1293,7969822201690033627269),(1294,50780529785106249844572200),(1295,972878684850626695),(1296,62129319985231),(1298,972878684850651271),(1299,7674638263315883761800),(1301,7600914337965114785926),(1302,6198813158030546354216),(1303,6789108968389319204997),(1307,4132561614353581309989),(1309,62126970576913),(1311,55531511914516),(1312,436899747497435168),(1314,436884899660742676),(1317,16175112412),(1319,8449455562006065258644),(1320,17181843687),(1321,56631157776425),(1322,140753663287486),(1326,54432000286740),(1327,134155519623325),(1331,6789163011584847675537),(1332,1108004270019068039),(1334,81917643235378),(1335,67076786634805),(1336,436884902143983641),(1337,77380144857966262831538351),(1339,140751515803838),(1341,508967236401635369),(1343,8892253978219175354504),(1346,16174997679),(1347,10133848102),(1348,508960088569397265),(1358,119860593524820),(1360,815235655193903188),(1361,707149264137011284),(1362,2150190453282059294599408634609668),(1363,62129185644621),(1364,120410953269398),(1366,1071984270166999238),(1367,5838782483),(1368,1085495069048881318),(1369,454910295635566617),(1371,1842018980395655174),(1372,981897982155882520),(1373,123709756727450),(1379,8265105216507475050644),(1382,131957436235919),(1386,1918569481602930360324),(1387,55531914567716),(1390,17181761726),(1392,14315123789751604518916),(1394,1044961022799421613),(1396,13429734144349726933060),(1398,1099008066551513245),(1400,62127776063527),(1406,8412679160296561352741),(1408,1008926177124515936),(1410,995408777883877400),(1412,60480052051990),(1414,85765463941141),(1419,1918569482702643314692),(1420,14610298741271156154444),(1422,47832916992025),(1423,454917444138770437),(1424,9076870067985174806567),(1426,9076870068535266394247),(1431,56628070391816),(1432,56629010014249),(1433,17181819095),(1435,382835107062530056),(1436,108308070047764),(1441,16510730433),(1445,508942496182009901),(1446,56630687957060),(1448,391851653038546966),(1452,15973802174),(1453,6789108968389319131269),(1456,508942496182009897),(1457,47833453936665),(1458,15973802047),(1463,508967236401504301),(1464,62129789599789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2078210 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ac51280ff1439 0x15dc3a5408f824e 0x15e453985f681cb 0x74625e81d0835b) (w 0xec2070c0e1006d 0xaec01b41e187aa 0x96630688d8841b 0x1604150880d1369)) (q (w 0x197c29d8799109a 0x57440b890304b2 0xaee013846b0b0a 0xda176c2ed006d) (w 0x64c01b4309866a 0xb4e16980368327 0xda16bc2d7006d 0xb5401b419f833e))) (q (q (w 0xb6616c803685ab 0x39a168c2d1006d 0x36c01b40e7857e 0x38e071803681b7) (w 0xda19ac5cf006d 0xbac01b43a98ba2 0xbbe177803685d7 0xda0ccc199006d)) (q (w 0xc9401b42b98572 0x66e0cd8036864b 0xda0d0c1a1006d 0xafc17a41a38346) (w 0xbce15f82f285eb 0xda19cc339006d 0xc6c01b4337866e 0xec61e480368637)))) (q (q (q (w 0xda1e4c829006d 0x24dc01b44cf91e2 0x16062c880368ad7 0xda2c8c9c1006d) (w 0x1fcc01b45b58d06 0x97e12f80368b9f 0xda2e8c835006d 0x293c01b45e78d86)) (q (w 0x185655080368c1b 0xda312c637006d 0x1d6c01b444b8896 0xb3616680368c57) (w 0xda319c93b006d 0x26c01b46379436 0xca619480368137 0x176232ac2bf0cf1))) (q (q (w 0x34c01b45d9857e 0xf461e8803681a7 0xda126c2bf0499 0xd9401b40918122) (w 0x8ee11d803686cb 0xda16dc2db006d 0x95c01b446d88da 0x113e227803684af)) (q (w 0xda100c201006d 0x177c01b465d8f9a 0x19e657280368bbf 0xda33ec6a1006d) (w 0xafc02e46838d0e 0x69615f81a480bb 0xda1aec2bf06b9 0x256401b40b38166))))) (q (q (q (q (w 0x1a364d980368d0f 0xda01ac035006d 0x158401b438d871a 0x1a8636980368ac3) (w 0xda35ac8a3006d 0x216401b445588aa 0x1b0e4b480368d77 0xda09cc139006d)) (q (w 0x11ec01b46cf92ae 0xafe15f832c88f7 0xda196c3fd006d 0x2e401b43fd8ca6) (w 0x37606e80368173 0xda0a6c14d006d 0x20cc44c403788e6 0x12d40ae438b8716))) (q (q (w 0x194e11e836e88e7 0x183c19a82890bd9 0x1b4e23987f48da3 0x30c1b9856d02b9) (w 0x16bc57e826105e2 0x1b341c184ef09ea 0x17bc2a586d10f26 0x17b22b6c4730c1e)) (q (w 0x1b4c245856d0b9a 0x572239c4730c1e 0x1e92239c4730666 0x48a034c10d00d2) (w 0xefa086c3710afe 0x1ac22b6c1d711b6 0x15c4219457f83ea 0xae42e5443381f2)))) (q (q (q (w 0xc6c46383d08b97 0x53421b831a8d63 0x22ec355861e829b 0x1aae19e8882886f) (w 0x2542368c53b0f31 0x234414d887f154e 0x21ea14dc77f0ef6 0x108421386970432)) (q (w 0x34a10cc45108a6 0xeec1be83850aea 0x86627284530432 0x196430980ed0369) (w 0x34c157832f0c9e 0x864233837d070a 0x15c281877f0e96 0x19340b9421989ca))) (q (q (w 0x10bc07683850c32 0x1a2408d8117077a 0x15c14d821900de 0xbdc24a845480af) (w 0xeb41be885701a6 0x33c06187830216 0x251c04486c28237 0x108421383cb091e)) (q (w 0x46c51d83bb0dce 0x30c1d3877f054e 0x130c02b871d019e 0x2263ba83930f06) (w 0x91c18082750555 0xba417381d70452 0xdf4069874b035e 0x17c50883bd0ef6)))))) (q (q (q (q (q (w 0x33c066808901e2 0xe4c3bf877500ae 0xb5a02bc4c30f06 0x2092044c5b70b86) (w 0x16cc22982e710d6 0x4a406c895e819b 0x40c24240d3824e 0x1b603687aa8237)) (q (w 0x49e18882fd0e45 0x1c42185130105 0x8c42d2408381a2 0xab43e341738bee) (w 0x5f416b41af8ea2 0xce407082d483af 0x93c129884a8433 0x1c8c462892c8453))) (q (q (w 0x1d0c3d086ed0862 0xda43048269053e 0x10fc3d5828f06da 0x147c22e42318692) (w 0xabc5368489158e 0xcac39142478622 0xda43048247049f 0xd24118828706e2)) (q (w 0x9b411485928463 0x2274075810c8453 0x1e943c281b10186 0x180c1b683110c72) (w 0x43611887510692 0x93c1a4860306d9 0x91e07087228463 0xb52086c10d0461)))) (q (q (q (w 0x91c3064231841a 0x94e0d1845c849f 0x1b5443287eb0dd9 0xb540be81a3041a) (w 0x91c18883a905a2 0x9d4127875084eb 0x14cc3d5424f8622 0x80e134827f0406)) (q (w 0x1bb40d48a870599 0x25ac134820303fa 0x91c16b82ad0896 0x17f2101c19b0752) (w 0x1c8c0fe847b04b6 0xd64173833d0352 0x112c4b5824f01d6 0x91c16b82ad0112))) (q (q (w 0x48c101819b0752 0x80e225896b048e 0x1c8a12dc00908b9 0xae419e83f90612) (w 0xb9c0d481af0f4a 0xb4407582e5055a 0xb5c15684cf0112 0xea4101825b0d9e)) (q (w 0x6be1e387aa8113 0x75a044c2530111 0x1644af81d5041a 0x91c43241d78246) (w 0x1e9413d81ae848f 0x5f40d481b103b2 0x257c10682d703ae 0x1d441d4812300b2))))) (q (q (q (q (w 0x1b3a0d7c0890406 0x1b20d7c1af048e 0x11428085fb0c0a 0x1c8c19e868702ca) (w 0x9e445a83590f42 0x93c1d481af0dda 0x11604482030ea2 0x116022810d0eed)) (q (w 0x2bc41280410415 0x181c18887850f02 0x1e940d8889d0216 0x10fc3a8810f0f92) (w 0x186c37640418692 0x1e9402089c71256 0xd2421f87510f92 0x2732020c7ab0eee))) (q (q (w 0xa3c1b7406d8d2e 0xa84044c6070692 0x1eac2bc87770f56 0x15e404487aa821f) (w 0x181c08782068113 0x17ea087c7ab0eee 0x1d420d7c3490c0e 0x2240d7406980d2)) (q (w 0x1eac3bb810f00d2 0x272020c0410e12 0x8f440c406984da 0x16fc2fe40898c0e) (w 0xe8445c846e813b 0x7aa087c4bd0ad2 0x8bc43982d90352 0x202c051840f067a)))) (q (q (q (w 0x1b1c46680730e66 0x219436341af812e 0x15dc0ac82f3145e 0x8ac2c741318262) (w 0x75e18a82770586 0x201a0ecc42b15e1 0x17340f5c4c5053a 0x1d442ea87190206)) (q (w 0x1d3c2818a4b004e 0x1bfc0b58a188407 0x1d2c525875d0406 0x175439f42038aee) (w 0x81e4d885cd0c02 0x80e101822b8ea6 0x392123c459093d 0x81c3a98a1902d6))) (q (q (w 0x93e52586ff0eba 0x210c0418277064d 0x2864215881f0f0a 0x13943ac82070ea6) (w 0x1d74013824f0216 0x3942e6874f1496 0x80c400875681cb 0x70436342538b9a)) (q (w 0x17c4354816f0aba 0xce4070856b126a 0x138c27486e30e32 0x1d5c4d885d7049e) (w 0x94c3a585cd0406 0xec2072c0e50456 0x16342a585f1034a 0x15f439f875d0856))))))) (q (q (q (q (q (q (w 0x175c27185670ae6 0x97445f41a58b9a 0x694271852516b2 0x10842c641a58bae) (w 0x6960d2822a8383 0x158410e82f90d01 0x139422183df07de 0x11e43dd86c68407)) (q (w 0x68410e85cb08b6 0x10ac2c6854b09fe 0xb7c37182070ea6 0x1d742bb874b0ace) (w 0x175c28b85190afa 0x694296841709c6 0xdf437e894e849f 0x256c134842b049e))) (q (q (w 0xb7c37182070ea6 0x14b43ae85770e96 0x2aa127c567034a 0x68c03c84ff005a) (w 0x80c2a58269049e 0x16344ad827704de 0x1b8c10387530856 0x15dc3a5856705be)) (q (w 0x14b42be857b0eba 0x21b2016c4e3034a 0x5ac23f88fb065a 0x1d2c37f848d05ee) (w 0x15f4103802d0ea6 0xb62bb81a50a2e 0x1c641a680e10d61 0x23ac29541a396b2)))) (q (q (q (w 0x2d64246804908fe 0x138c37f82070ea6 0x2d9454442038bae 0xe9c1c68446849f) (w 0x121c29a841709aa 0x16542a5824f0ea6 0x68c3718631085e 0x1d74271802d0406)) (q (w 0x15dc3a581a50a5a 0x93c1cf8752805b 0x10ec16f86ff0ace 0x15dc3a5874f0eba) (w 0x105c06f808e8347 0x163420687be811f 0x207c33a854b016e 0xc44242844d0be2))) (q (q (w 0x28b424c8785075a 0x175c3ac80c3023a 0x476215874f0e32 0x1ce03981050245) (w 0x176c517858b0909 0x47403981030246 0x10ac38c85d7011e 0x260452240738eba)) (q (w 0x1bfc24680cf0092 0x1b8c103875300e6 0x39401682f30346 0x1d2c3a781a50a5a) (w 0xcf4003402d8aee 0xb62e6802c8093 0xeea039c0cf000d 0xd6a047c37f084a))))) (q (q (q (q (w 0x2dbc05a41058286 0x12943f8411d880a 0x40c0f541438946 0x17543c886ff0e32) (w 0x1d2c2e68a4b0eba 0x1d640a1802d0aee 0x50e3a7846b01ca 0x19042c684dd0c69)) (q (w 0x292c3ae85371442 0x103401687570b9a 0x8ac0a1841f01ca 0x177a016c74f1356) (w 0x12d401640e58c02 0xfc3f041438e32 0x276408d403f9096 0x6bc35088ad0b92))) (q (q (w 0x125c0a683d10292 0x38437180970ad6 0x1e4426986ff02da 0x1d2c2ea85cd0942) (w 0x12dc0b883390aee 0x9c3a8802d095e 0x18943ae842b0e9e 0x52638c81430ea6)) (q (w 0x5940af81470261 0x1b8c37f80970206 0x1d2c25083e10f22 0x5c4328875d0aee) (w 0x52438c84af096e 0x1d440a18753005a 0x11c2016c74f004e 0x2254229803d01a2)))) (q (q (q (w 0x19d40478469107a 0xb62098c42b06fe 0x20b40b8414390de 0x2a1432885ff060a) (w 0x30c16c4147926a 0x57e21585bc8293 0xf400f845315a9 0x217c34c87910776)) (q (w 0x1284215883d147e 0xcd457685f10ea6 0x1d5421a874f0672 0x13a40384171805a) (w 0x185c34a86290c82 0x164a0d1c0c90066 0x230420589f106ae 0x69621583bb13a6))) (q (q (w 0x16b40d280cf0345 0x126c2f741a58a9a 0x12d430080e90f82 0xeec01e81a4835f) (w 0x3441c541a58856 0x1d4c41e81a503d7 0x1d642a58171035e 0xb43aa874f086a)) (q (w 0x68a0b8c5770e96 0x20f425283bb007a 0x1d4a0d1c42b0b5a 0x1d6426381a3030e) (w 0x1d5c4b685770e96 0x98400f80c311d2 0x5c427a84ef0b5e 0xb43aa874f086a)))))) (q (q (q (q (q (w 0x25b42508364830f 0x13bc2d782610186 0x1d543a7843502e2 0x118a016c187005a) (w 0x175454284b3060a 0xb40a3875c82e3 0x6c1d28a10805b 0x195c34589fd0002)) (q (w 0x2b5c22883cb0cd6 0x100c50841478b5e 0xb44d841878782 0x100421c402d8e32) (w 0x128425884ab1142 0x81e258882a8407 0x1e12115c02708e5 0x29dc26c424f961a))) (q (q (w 0x96e178802c84a7 0xe6c190820b0059 0x20411584730da2 0x240c2ec426d8c1e) (w 0x7ac01f854b13a6 0x1c3419e8383132a 0x105431386450e1e 0x1c1c38884010c1e)) (q (w 0x11ca13ac26d134a 0x9d4307889110ba 0xa3e2eb847484eb 0x1b213ac2750da1) (w 0x62c14189b7134e 0x8aa036c383098e 0x9d613a829b9122 0xa76307823d0c89)))) (q (q (q (w 0xc443c28b0d0df5 0x12c42ac817b0bde 0x235c54e417b8c1e 0xaae40d87b8854f) (w 0x441c189790d91 0x12ac234800d0026 0x168432942c38942 0xb0c12c85ef09b2)) (q (w 0x183c3e980cf0622 0xf1438742c384ea 0x87447485b710c6 0x152c3fc85ed0b3a) (w 0x240c19986110276 0x964506870d0df6 0xb0c55c84ab1576 0xa9c11582750c1e))) (q (q (w 0x11ca09dc27502f6 0x4ee09d80810576 0x28c025807b07b1 0x21540ac815b090a) (w 0x4fc14c84590e62 0xccc37d404b827a 0x1e3c0618260827b 0xe0c37d84ef0b5e)) (q (w 0x152c2ae813f8e1a 0x4ec30784b10bde 0x4fa0adc707027a 0x17bc1c8854b0abe) (w 0x4f40ad84390956 0x4ec13a860f0e0e 0x4fe198829c827b 0xdcc223804b05e9))))) (q (q (q (q (w 0x157c11a85b709b2 0x2aec2f783910bda 0x9d430784390956 0x4f43e983110276) (w 0x12c258813e8097 0xf8c2f7404b8c1e 0x4fc153413b8962 0x9d4307804b1022)) (q (w 0x1b4209ec22b0097 0x269409e879310ba 0x1b32025c60f0096 0xc84016863d040a) (w 0x8ac408879b0da2 0x4f613a804b0102 0xc84016811f0f8d 0x1b4402682af0c1e))) (q (q (w 0x12c040822b027a 0x2144048802c8097 0x1c1c02587930da2 0x19b2025c89104da) (w 0xa6c025404d886e 0xcd452f815c8097 0x24619c815c8103 0x101c03640818102)) (q (w 0x21ac1c18ab310ee 0x1e4c036c2af09be 0x1e9c4e98792823f 0x19a419f8006827b) (w 0x62c09e87930066 0x25744ca8389080e 0x137c4fb886b023e 0x23f404082af0312)))) (q (q (q (w 0x47e3d386cd0096 0x10e01d80431421 0x1a09ec2b31139 0x4f4021894d0682) (w 0x23f40f580c90e46 0x1512021c0c30096 0x6d43f0865b0682 0x161578005015e)) (q (w 0x10e0e480430f25 0x13bc2a58601024d 0xb143c982610b5e 0x204157895d0086) (w 0x78a021c11f0d9a 0x12d43c983830c02 0x20436680430e46 0x26ec19f81348087))) (q (q (w 0x17407a8b1d018a 0x176013879b0216 0x3dc170845711dd 0x3143fe80d4818b) (w 0x187c21940c58b46 0x14355803f0372 0x62c02e80c51376 0x6243c2884301f2)) (q (w 0x1e6c02588fd055e 0x4ec21c4005804e 0x180446b841508fa 0x16dc2fa405d804e) (w 0x27cc2b38601100a 0xc4440b805d1376 0x1b340218027000a 0x2012002c1c90102)))))))) (q (q (q (q (q (q (q (w 0xc44021c4151022 0x316070865c80bb 0xc5c0ae40f782ba 0x1aac07b87e10e8a) (w 0x1b34016884d1376 0x1ae402640f7800a 0x32418f8313132e 0xa0c0f587370176)) (q (w 0x2bf41f681890f1a 0xe0c3d3802d055e 0x1340628722809b 0x23f436680f70f26) (w 0x1c22026c04b000a 0x14026802d04ca 0x45c06180368177 0x269407a806f017a))) (q (q (w 0xb402680bb004e 0x1741ac4005800a 0x13618988ba806f 0x159c296869b1375) (w 0x182c22085a70b52 0x9e405f865f0dd6 0x14272826904f6 0x17602580270eea)) (q (w 0x1804037c39b0415 0x26ea05dc6ab1376 0xd6412183110086 0x142e6805d0176) (w 0x10e02580270eea 0x1dd42e686ab006d 0x23b201bc04b004e 0x157c342405d8c16)))) (q (q (q (w 0x3ac02e86010bd6 0xd6402ec8490622 0x1401b89bb0b9a 0x2ee02580270eea) (w 0x21c42b386010bf5 0xe6c05d80bd867a 0xde00280371376 0x235c20a88110b55)) (q (w 0x18ba05dc0270b9a 0x24c30a40c5855e 0x8ec533843d0152 0xbbc3cf827f0dd6) (w 0x269446b80c50402 0x168c4248b6301d6 0x139405d89bb0736 0xd543fe835704d2))) (q (q (w 0x14021802d006e 0x180402580270eea 0x10e30080ba806f 0xe6c05e805d06b5) (w 0x1dd401b80431376 0x9c00285cd0096 0x3b40788612806f 0x2cdc01d81b48087)) (q (w 0x193c32c8043113a 0x15c3bc403b865e 0xee157803a80af 0x17637580270dd9) (w 0x2ee1e683d50971 0x258a05ec42f0ced 0x3162e6854b047e 0x2c40d889cf0421))))) (q (q (q (q (w 0x17e42d785d31376 0x17343f784a108ca 0x9441a486cd02fe 0x180c3d387450f0a) (w 0xd3c0208793047e 0xdbc1348a148163 0x1e843018177018a 0xd3c0208473047e)) (q (w 0x174c02485f8818b 0x3143d185971376 0x1e4c05880cf0c06 0x2c630581aa8093) (w 0xbb408640c5800a 0xb5207cc77701ef 0x258a08bc3350512 0xcd414485cf07f6))) (q (q (w 0x16e42e382d4823f 0x4f60cd802c8277 0x4fe06d820d05ad 0x8220adc42b056d) (w 0x179c301811f1312 0xbb419a82890baa 0x36c11840f781ee 0x18ac51383d081b7)) (q (w 0x22409c41778c96 0x3dc23582ed0326 0xbb408b40898166 0xbb416d85e6822f) (w 0xbb416d8b428273 0x1c7c11782a882f7 0xbb404483490d1a 0x45c15c80b30652)))) (q (q (q (w 0x2c22044c17b0272 0x9c07b40b38362 0x224195872101ef 0x1de03b802c8113) (w 0x22604480f7104d 0x14941c981a916a1 0x13c207bc0f50a46 0xcf45b182e90726)) (q (w 0x15cc07a80f7013a 0xa0c3a6409d8ba6 0x14841c183ed08be 0x7e00f888a81ef) (w 0x1c9208bc6370da9 0x5ac37741398f0e 0x5b4385417b8dba 0xcd452f416782ce))) (q (q (w 0x182c103418b8672 0x9bc1c189c28337 0xc4c05a89f1081a 0x134441787850fe2) (w 0x33c013842b02d6 0x2adc04f82b08357 0x1d1c34988150cae 0x20f41dd803d0fbe)) (q (w 0x163412484a3094a 0x27e215859504ee 0x1d1c40a86570561 0x22820dac4a3094a) (w 0x23a2003c007007e 0x135c47941b993a6 0x12341e983cf07b2 0x119a100c4c30216)))))) (q (q (q (q (q (w 0x13d4574835b0582 0x1a4c44986bf0ae2 0xe0c2d686a313e2 0x46a102c2af0312) (w 0x1524479411b8baa 0xf641008ab9040f 0x52100c3d3079e 0x15e424380e702ae)) (q (w 0x23cc2ea80e9068e 0x16241e983cf07b2 0x127200ac2010db6 0x59c0bd40e78112) (w 0x2e005805282af 0x862029c5d503c1 0x14fc3a04167866a 0x78629f841a82f7))) (q (q (w 0x5ca0e6c5b70399 0x14f44e941738bfe 0x826149802c8403 0xb2106c2950059) (w 0x6540164211852e 0x64e0c9802c832b 0xb210cc2870059 0xa84016422f853e)) (q (w 0x8ee299802c8463 0xb211fc52f0059 0xbac01642438a62 0x966151802c8493) (w 0xb20fcc1f90059 0x7dc01642658516 0x7be0f7802c83ef 0xb203fc07f0059)))) (q (q (q (w 0x1ec016407d80fa 0x1d603a802c80f7 0xb20ccc1990059 0x7c401641fb83f6) (w 0x79e0f3802c83e3 0xb20ddc1bb0059 0x6fc01641bd837a 0x65e0cb802c837f)) (q (w 0xb20cec19d0059 0x7cc01641dd83ba 0x77e0ef802c83e7 0xb2136c2ef0059) (w 0x7240e1402d83fa 0x7f60e482f68387 0x14da13ac1c90a71 0x72417942798392))) (q (q (w 0xa0e07688a68393 0x23cc00a85b50b11 0x561e783d307b2 0x5da0a4c17d0291) (w 0x5de03f8643083a 0x81a12ec25d0385 0x81e1e783d907a6 0x16242b983770a45)) (q (w 0x174c2c4824306f6 0x23f429d89ba850f 0x10c07e428b88d6 0xa4e19986468087) (w 0x84610882650439 0xe0c34c85990e99 0xc0c74185830a 0x188430e80fb0c9e))))) (q (q (q (q (w 0xb1c31d8313062a 0x1cc17281b7058a 0x1312001c2af05c6 0x63e08180fb8baa) (w 0x26ea0dbc5690381 0x2d2a0e0c46b06ba 0x15743ce4295862a 0x3ac3f042978b9a)) (q (w 0x30609b80c08533 0x159c2d8899312c1 0x4de0d884a71286 0xa6e071819905a1) (w 0x86011802104a1 0x1f40f9813f0029 0x15c4501402380ee 0x27ba0f9c271050a))) (q (q (w 0x26f4465428580ea 0xa7e44881c6853b 0x526130814915ad 0x71a015c5d50055) (w 0xfc40d642a18b6a 0x156438b85e90762 0x2cc43d741ad866a 0x71c3228a51067a)) (q (w 0x154447442a18542 0xc443c280330d7a 0x2c041ef882d0f2a 0xabc4358189126a) (w 0x1de432885850e4a 0x71c52887af09be 0x15e418242a38f5a 0x248c11d81730e4a)))) (q (q (q (w 0xa842ea82a30aaa 0x9cc38e4173838e 0x248c01586511496 0x9ce19e87e08057) (w 0x28da151c0eb0c8a 0x137c4748389080e 0xaa62b98b32854f 0xac612181bd0789)) (q (w 0x17240c9824905a5 0x262410d823d01ae 0xa2419a85d50bf2 0x824275872e8437) (w 0x96c0d9825b0426 0x1cba0d9c08901ee 0x6ce3de81b30666 0x52109c1b110f1))) (q (q (w 0x3600680110026 0x5d2008c4b10956 0x1f3c3868467127e 0xe4c28687ed0b5e) (w 0x1f8401f80eb090a 0x12c3bd4013855e 0xace025877482eb 0x4439f85bb1425)) (q (w 0x121215bc5d5051e 0x15e26180570532 0x2b7214cc9450f79 0x3ac25642bb8692) (w 0x84c17483930ace 0x28a105c1b10416 0x164c13480a9057a 0x1c7215ec567159a))))))) (q (q (q (q (q (q (w 0xb0625085f1060a 0x24a424c898b0631 0xb042668a5d08d2 0x151c3ba87830856) (w 0x157c0cb84f88587 0x1f400a41978b9a 0x187c348407780ee 0x33c24c81aa80fb)) (q (w 0x1eac3c98a190cfe 0xe5443042c582d6 0x1e441cd84bb058f 0x9c05f810f1432) (w 0x26ec1ed816b058a 0x21c4b840bf934a 0x2fe05f88fc859b 0x118434083130f09))) (q (q (w 0x15a40db811d09be 0x12443df89f513e2 0x1a8c2158a1909a6 0x21fa16ac2af13ee) (w 0x256c42580030a16 0x27dc215835706a6 0x101c0dc42d7855e 0xc26f838303d6)) (q (w 0x6e603982af13ee 0x6e43e181d90605 0x1cc10f87850626 0xcf4403884b007e) (w 0x11ac0858103098a 0x13120ecc3db0baa 0xb861ad82db867a 0x1acc25483c30981)))) (q (q (q (w 0x124417081f50d4e 0x17542358a1909a6 0xb86081879f0856 0xbae2098aa302a1) (w 0x166c0d4897110e6 0x83419d884b010e 0x1c8419e880700fe 0xb840b684c50dd6)) (q (w 0x7643cc89f70206 0x7661ed85d5055e 0x17342af82c30bd5 0x1e1432483110ef6) (w 0x201c1a687e100e6 0x10ac08184c5067a 0x7643ba877d0f06 0x7661ed85d508d6))) (q (q (w 0xf02161c33d00e5 0x119c00d845102be 0x344010825108d2 0xcf401f81b881a3) (w 0x1ec4235810b031e 0x7643ca87790f5e 0xd541938134807f 0x1cc06480eb067e)) (q (w 0x1744218785057e 0x10ac0b682d714da 0x1e943d582d501a2 0x23f4157810b004e) (w 0x15fc1b0413587b6 0x9fc27480bd07c2 0x27dc215864302da 0x1e643cf8793021e))))) (q (q (q (q (w 0xabc08583db026a 0xfc24481c711fa 0x17c419f89ae807f 0xe0c2c6854b0d02) (w 0x1fc44f8840d023a 0x2dc26984910942 0x10ac01386a31432 0x76647f895a826b)) (q (w 0x175415fc33d06aa 0x5400786de85c3 0x64c14d80db089e 0x40c2628807066e) (w 0xbb619a85d504da 0x64c106844f112d 0x40c17684c5100e 0xf6c1368931026a))) (q (q (w 0x1cba176c3350baa 0x63c4038193089e 0x83440342ef84da 0xbb617682ee85e3) (w 0x20f4349801b029d 0x2b5c2a68a210b5a 0x1e8c26f88e90706 0xbb43d287ab008a)) (q (w 0x53e01383db04da 0x3a176c19308d9 0x38430a8807041a 0x1bac03f8123098a) (w 0x1e7c13683351262 0xfc0a785d50206 0x8b419f81e4801f 0x2a241f483610976)))) (q (q (q (w 0x9fc27480bd05be 0x1e4c3218b4d02da 0x1e643cf842b001e 0x3e01f810b029e) (w 0x152c09e88e90ef5 0x125438e85f1089e 0x2f619a826d0942 0x1dec0618b390d75)) (q (w 0x64c1fe82d10792 0x2f42628807066e 0x40c2ea877d04da 0xfc007877511fa) (w 0x159c16f86ee801f 0x24440c787a0817b 0x64c2278724829f 0x3c136814f100e))) (q (q (w 0x12440d5400f807e 0xb5450c84d30e1e 0x186201fc6a30856 0x27dc417866901da) (w 0x7a444d80cb0fb2 0xfc38a87c3049a 0xafc039403f855e 0x1c5438782d70f0a)) (q (w 0x11ac1ed803f02d6 0x8dc270403f8baa 0x53e25f86eb01da 0x131415e80eb113d) (w 0x24fc03e418f8bfa 0x1f419e818e80fb 0x32c4fb842b029e 0x1e643cf816b1136)))))) (q (q (q (q (q (w 0xf6c157803f0e0e 0x10c327403f8baa 0x1b40688043865e 0x1e0c38187d3110e) (w 0xf6c01f87750efa 0xfe157800f017e 0x7a403680d10a0d 0x1c2c32a89f70fa6)) (q (w 0x1e543d787790f6a 0x3c157803f0f62 0xfc19a8134807f 0x166c40340bf87b6) (w 0x53e2ea847f098a 0x54156819905b1 0x3ac08482e50d6a 0xbc40a7418f8ad6))) (q (q (w 0x17540d5c18f098a 0x1c2419a82e10672 0x2fc09c815702d6 0x9c007803f091a) (w 0x21a423086e8817f 0x7960b5842d0df2 0x1a94042824b0149 0x46435a801500b2)) (q (w 0x131456680eb0212 0xce42ea83350bfa 0x166c23f42378ad6 0xcf4403818f041a) (w 0xce40f282370497 0x1eac19a816b0e5e 0xfc24680bf0e2a 0x1fb205fc027001e)))) (q (q (q (w 0xfac34088150812 0x17f42b3858d16e2 0x124419e833f0682 0x6dc1ca87f083cb) (w 0x17c423f854b0726 0x41415a831101d6 0x11ac2ea81e51072 0x286424884a10856)) (q (w 0x43c163410582d6 0xcd408287930736 0x1e440b58a190922 0x2fc38387990f3e) (w 0xfc007848d07b6 0x6dc1c18552817f 0x1b044f8840d023a 0x241426984910fe2))) (q (q (w 0x9c3be84db0d46 0x4163bf87830856 0x131415e807b0429 0x92c2ea87830bfa) (w 0x1b9c38e8335092a 0x23f4215810502d2 0x2fc3ba87830e06 0x2fe01f800f091a)) (q (w 0x1ed42fe82370179 0x9a40a740bd8baa 0x4441af818f0dde 0xcd419c80bd067a) (w 0x1de438587250f6a 0x29205ec0270f42 0x5420e808500f6 0x159c56681090b26))))) (q (q (q (q (w 0xcf41aa85fd098a 0xcd419c81ab0baa 0x4e40ab856b0baa 0x1ed401387a1017a) (w 0xfc05f87950ef2 0xa9a007c00f091a 0xc3db403f8b5a 0x212c1af8205048a)) (q (w 0x17e4525833d0556 0x9c2c283e10942 0x29fc00640a58bfe 0x24d412c807f017b) (w 0x81439386f1017f 0x41632885850556 0x4462ff823b0fad 0x44408580a50209))) (q (q (w 0x8143d140a58baa 0xaac0138585014a 0xe0c01f40a58222 0x1e943d186a3007f) (w 0x161408880a50b6a 0x88404140a5804e 0x9c421878506c2 0x296052800e8107)) (q (w 0x1edc4fb89390005 0x24e40394105855e 0x248c1888785023b 0x96405e41578bfe) (w 0x1ca43798059126a 0x129426582a70782 0x2f61c186510b0a 0x16b405e811d147d)))) (q (q (q (w 0x17fc0b681050706 0x55c155802702ae 0x295400640bd804e 0xc525833d095e) (w 0xe3d385ff0f46 0x8040dc80330889 0x137c474886b080e 0xc1c181eb0312)) (q (w 0x27dc12c807f14fe 0x1e943d3815d0dda 0x9c085800f017a 0xe15780a502da) (w 0x1bb450f867d022d 0x9b42da848902ba 0x5b4013800f0006 0x1dbc0064003814a))) (q (q (w 0x23dc3e940a58832 0xaac102870d0e4e 0x4162ff85850222 0x34082816b0179) (w 0x1e8a05ec65100a6 0x1e940b5806d0222 0x123400780bd0e12 0x3205ec003004e)) (q (w 0x17543288053035a 0xfc36640538bfe 0x1e940b581110d46 0x161405e80530e12) (w 0xc013848d001e 0x218424982168007 0x1ae44ca403f855e 0xd6c1af83b30626))))))))) (q (q (q (q (q (q (q (q (w 0x17e42b3833d0fda 0xe0401f84d30596 0x4443cb84df13ea 0x17fc2ea879b0b0a) (w 0x1c8205ec2af13ee 0x2f40b686eb017e 0x1e6400785b50ca2 0xfc52040bf8006)) (q (w 0x1adc26f838104fa 0xfe2c2811103a2 0xc1404b809305d5 0x1fc20e864b0152) (w 0x1bac321872104b2 0x42c3cd803f02da 0x894520403f8f26 0x1adc26f838104fa))) (q (q (w 0xe6c2c2811103a2 0x1bac0bb87208153 0x42c01f80a902da 0x1e6400780bf0f26) (w 0x2f4029403f8006 0xc72029c16b0f32 0x88c03580eb1336 0x1234029800e817b)) (q (w 0x14e001803f0e0e 0x5ac02980a90f25 0xc3cc803f0e0e 0xa8c2da4003801e) (w 0x23c4a383931552 0x1dec2d682a707be 0x17fc328802b10ae 0x1df447e800f0b0a)))) (q (q (q (w 0x5ca001c0030eea 0x9c3d085b50bfe 0xe00780030f2a 0x121c30088f90e75) (w 0x220412988f2801f 0x1a7433085c1069a 0x5743008005096a 0x1ca201fc003001e)) (q (w 0x104426c405387ae 0x180439d80e9096a 0x2a62dd873e811f 0x12d419e85670026) (w 0x26e430087c101d2 0x34428d40138baa 0x9443c281e900da 0x176439586fb0e5e))) (q (q (w 0x14c15789f70026 0x1eca009c03f0006 0x4c245815d0c02 0x5d2009c03f0006) (w 0x6bc4dc854b11d2 0x23f43be871d0baa 0x3ca009c0030026 0x94027403f8986)) (q (w 0x19ec13485eb014e 0x10441ad83590762 0x174419e8acd04c6 0x1cec3e080e9066a) (w 0xfe01f80258c02 0x152c47480e5120d 0x180419a88050bd6 0xc44027c5d50986))))) (q (q (q (q (w 0x3e029800f007e 0x20201fc26d0089 0x3e0098003001e 0x15c433480c711bd) (w 0xd4c1a8889b125e 0xec402740458682 0x1df43e080e904c6 0x4c001800f11fa)) (q (w 0x3c0478720801f 0xdc3c940138006 0xc0078013006f 0x1cfc3578010801f) (w 0x17543028487039a 0x24d42ac800c8027 0x4c37d86af035e 0x1754001800f0fa6))) (q (q (w 0xc013800f018a 0x156c00885ee809f 0x2aea040c6050ca2 0x15e4006821d0616) (w 0x3a4328819b0102 0x13c18880818f82 0x3c0628003001e 0x3a027c003004e)) (q (w 0x312027c04f0b6a 0x3c001804f004e 0x29e008873e809f 0x15e41888305049d) (w 0x1c1c07480810b6a 0x13c001800f0026 0x9b417683d0801f 0x2061d587068027)))) (q (q (q (w 0xc027800f006d 0xda4134892c8007 0x47c10d800c801f 0xf42027c46b0c06) (w 0x2fe1b482090432 0x224400140e58692 0x1c9419580be81e7 0x207205fc3490492)) (q (w 0xabc021410584b6 0x256a021c8770fa6 0x4461b48269061e 0x20f400d801904a1) (w 0x1dc01640198042 0x35444e80ad0352 0x210c3c2817d003e 0x96c085831106ce))) (q (q (w 0x8612d810c803f 0x84384806d0085 0x1eac3d287a70032 0xc1a780270f42) (w 0x9c020402181e6 0xc1a780210b0a 0x2a8c390402181e6 0x4a409581010087)) (q (w 0x10ac1df805904b6 0xb22036c39b0f2a 0x13cc42d82810226 0x19cc58c830707ce) (w 0xa7402f84bb0c46 0x1c1c0ed899100d6 0x2d341df801d00da 0x1e6c1a7842b021e)))))) (q (q (q (q (q (w 0x20200ec39b0f2a 0x1e7c1188607020a 0x1e643c9839b003a 0x3cc00184890042) (w 0x86411e890c803b 0x96c30482550412 0xe6c304808102ba 0x744dd8473004e)) (q (w 0x39200ec0f30006 0x3cc01387230656 0x86001801d0492 0x1e4c383860310b9) (w 0x22407980210f32 0x13f2001c003003a 0x6a4016401d84fe 0xcf4403884b041a))) (q (q (w 0x17e07584c48043 0x32035c0270f55 0x32036c76f1016 0x254c2f840818ac6) (w 0x128425187f1081a 0x16541348284815b 0x1dcc2a587310d6a 0x161425084cb0be2)) (q (w 0x171c0a140d5866a 0xea427d84f906fa 0x6ec04c826681e7 0x201c00a857904ca) (w 0x560c9819907a2 0x1c84195824901c9 0x69404f896c8133 0x6940d1896c813f)))) (q (q (q (w 0x1dc5ad837681cb 0x177408d81a7075a 0xa1a080c1030b76 0x21c091828501b2) (w 0x134a06cc07f145e 0x2b633f84d1015a 0x1bc41c181910c91 0x238c4698648820b)) (q (w 0x5b442b877b021b 0xaac23580ad020a 0x5b4102410582b6 0x43e3c187bd0df2) (w 0x36408783050209 0x1f8c264821d0202 0x45e15585d30206 0x40c41e80e50c91))) (q (q (w 0x1c9c068842b0706 0x174c08b871d0e5e 0x10bc08640e58556 0x132410e80d90dde) (w 0xe0c39281030fc6 0x174c07287ad0f6a 0xc4c20689c281b3 0x134c05b8083036a)) (q (w 0x110a041c67f09a2 0x2ac4b8824107e6 0x1fec04140e5810e 0x3242ab80728107) (w 0x21fc324883d007a 0xf623580190706 0x43605a833f03c1 0x20e155803d0105))))) (q (q (q (q (w 0x16c06488250bc1 0x1dec00c883d0c92 0x11ac04186e710ae 0x56c087805b855e) (w 0x132410e821f01ca 0x45e08182ab060a 0x10ac08ec1890079 0x45c38e872f0e4e)) (q (w 0x174c28181030fc6 0x46a08bc2ab055e 0x2841c9811f8b8a 0x1bbc217827f10fe) (w 0x1324182821d01ca 0xe0c39281030fc6 0x45c3bc87ad0f6a 0x3640f881e703f6))) (q (q (w 0x1c5a094c23f0ba6 0x1e142dd84390622 0x145c039811b1552 0xa3c3228b33067a) (w 0x4a40a1c10308d6 0xe0c04f83c08253 0x1c3404fc0190856 0xaac38187150e16)) (q (w 0x8414a808282af 0x256c2b38b59067a 0x55c08185d30856 0x414106821c8043) (w 0x174c08083050992 0x1c72041c7e30206 0x9a40ab80830042 0x1cbc106869e8043)))) (q (q (q (w 0x40c3f18021021e 0x7bc0fb82ab0286 0x8fc0ab812903f2 0x11a4228815e8043) (w 0xb74041c64904c2 0x1eb43da83830206 0x4a40fb81f90042 0x174c11f82ab02ae)) (q (w 0x19d413786808043 0x11340eb895b0b1a 0x2d6417c830d0ace 0x65c403821d02c2) (w 0x139415785d30b9a 0x40621587e309c6 0x19042d681310e71 0xb0427b84cd06fa))) (q (q (w 0x159c5b8858d0a96 0x17340cb880716b2 0x1f8c27184e50a06 0xa5c21c41058856) (w 0x40c08081048253 0x416001802108d6 0x120c49a87e30251 0x138c1a2872f0253)) (q (w 0x41409486fa8263 0x8427183450262 0x65414341058006 0x2c0288285022e) (w 0x87c01e805b00fe 0x40c2e984c9043a 0xaac28187e302ae 0xabc08e400b8856))))))) (q (q (q (q (q (q (w 0x834005403d8856 0x132410e821f00b6 0x174c215803d0e4e 0x140c3f181570206) (w 0x1f9a005c2ab0006 0x17c40aa85bb0242 0x161c2b1808d01b2 0xc1449a84830872)) (q (w 0x55c08184c9043a 0x1a9405240518fc6 0x1cc08d833d0b76 0xc1432483930186) (w 0x1dec38e842b0776 0x40c2e9800b10ae 0xc23587e302ae 0x21c4b880508017))) (q (q (w 0x132403f821d041a 0x1f8c005872f021e 0x4140ab82ab0206 0x65c10e400b8006) (w 0x138c08184c90fc6 0xe9c08f405b8e4a 0x37c1ba40d9868a 0x8cc224815507fe)) (q (w 0x14421c820d046a 0x87418280d90906 0x24d408184c90fc6 0x2c385872500b6) (w 0x29ba005c0030042 0x188c4c787e5089a 0xa0c0a580eb01e2 0x86067816b148a)))) (q (q (q (w 0x1f4a00bc0170d1d 0x139415584c70042 0x42c24680170076 0x1f82010c0030a06) (w 0x984022844d1292 0x174c0f480210f6a 0x33c12887d3044e 0x42c24680170076)) (q (w 0x1922010c0030a06 0x1de421580fd01d6 0x139415580210f06 0xabc3e980170076) (w 0x42c067848d04a2 0xc2e985030016 0x15ec24186a88017 0x4045ac830508ba))) (q (q (w 0x138c0cb88070fc6 0x173449886ed047e 0x1ac01387090e46 0x1e8a00bc00b0006) (w 0xaac01387ab013e 0x5e00581c7002e 0xbec3d382c50f41 0x2c47e8017019e)) (q (w 0x392005c0030a06 0x180415b4017841a 0xd2c2c3800c8043 0x1f0420a8713048e) (w 0xc01086fb0c02 0x24bc06840518016 0xec3e980cb06ae 0x1b2a02dc50309ca))))) (q (q (q (q (w 0x4300872f0406 0x139402d87c50076 0x20a000c0cf0a06 0x1f8401d80eb0706) (w 0x89c0f4804501a2 0x140c06782510fa6 0xee00082ab0ba6 0x180439784b503c5)) (q (w 0x401d87bd0706 0x6005800300a2 0x18fc38180a900ad 0x1f0420a8021067a) (w 0xc2e980010c02 0x174c4dc40018016 0x4005815d0006 0x60058001000a))) (q (q (w 0x1fe42f885f3107d 0x149c29485b90b8e 0xaa2002c3050ba6 0xa005c5851342) (w 0x6000803b8cce 0x1161a789a10365 0x6000853b0005 0xa1a028c6090575)) (q (w 0xae40c981df054a 0x19f4227829b0276 0x9b419c80e102ce 0x7fc2f182d080af) (w 0xcd4271813d09f2 0x8742be8b2480b7 0x4ec15c8193050e 0x59c33e844f0536)))) (q (q (q (w 0x9b42e9833901c2 0x16c0ff82568107 0xcd4271823f027a 0x232419285f080b7) (w 0x21fc27a83930a96 0x1284251815f0706 0x64c0ef8699066a 0x15c39382ab02fa)) (q (w 0xc000826d00b6 0x10ac1c180a0813f 0xa6a016c02d04d2 0x6fc0de82870762) (w 0x174c04f813f005a 0x15c39383350046 0xc000826d00b6 0x171428a811a8047))) (q (q (w 0x402b872f0046 0x150c03840238006 0x102c2a782df031a 0x6c43f87df0732) (w 0xb61c181870842 0x402b80230e49 0x36c14340238006 0x149c0df825f0536)) (q (w 0x47c19a826d0a46 0x174c215887f0726 0x1c9c39780030002 0x4041826d00b6) (w 0x8c04187250006 0x4d2011c0010006 0x1ef4386805782d6 0x20ec2b7405b8556)))))) (q (q (q (q (q (w 0x16542c687df04de 0x128425285f10a96 0x2a9c016814680e3 0xe0c3c8885f0d32) (w 0xce43c38134805b 0x21fc2d6802d00e2 0x20e19a842b0706 0x66403d801707a1)) (q (w 0x5e19c868f0fc6 0x20e23585030105 0x8fc19a805b0556 0x241435183ca813f) (w 0xe0c0b585ad13e2 0x16c04f80a98e2a 0x27e19a823f0556 0x27f406a811314b9))) (q (q (w 0x1b9c032896f015a 0x10ac41e84950e3a 0x4bc3bd885710d2 0x11ac04f80658f06) (w 0x27e19a823f0556 0x28ec37780170e49 0x1ed438587ad0706 0x27e11f809f002f)) (q (w 0x11642e587e30439 0x65c1a287f70872 0xcd42e984e3027a 0xaac04180a88197) (w 0x19202dc33500b6 0xcd4235805b0efe 0x123404f80cb002e 0x5e00180010046)))) (q (q (q (w 0x8e043820d0155 0x5e001897d002d 0x2ab40de831b0275 0x16e12185731562) (w 0x21fc251809100e1 0x1ddc19a87a7005a 0x1c22016c7ab0856 0xb43d1803f00ae)) (q (w 0x1ddc19a87a70f56 0x40018503004e 0x5e00b81c7002e 0xc00b80010d05) (w 0xa4a016c989002f 0xff43938603066a 0x13c14485cf0942 0x123412480e7005a))) (q (q (w 0xb600080170112 0xea40ff828905a1 0x924271823f027a 0x13e25085ce807f) (w 0x400b802d017d 0xa2402783fc805b 0x92401f80270f46 0xb40018001002e)) (q (w 0xb630080a6802f 0x180419a8415014d 0x424439403f8ba6 0x13e1d681bf00ea) (w 0x5c000803f0005 0xf7c0ce838e8003 0x152c34084f909ee 0x75c4ad858d04de))))) (q (q (q (q (w 0x8745ac82f90ace 0xabc21587e3100e 0x138c11f85cd032e 0x1e7c3ca800309ca) (w 0x7200bc0010eea 0x9fc54484e9021a 0x104c10682cc803b 0x1fc264816f043a)) (q (w 0x13c00081030086 0xa0c30f40578006 0x5ac44d807d0ae2 0x1bac39080570e0e) (w 0x640c487e3003a 0x1e6c0018503055e 0x5c3cb879f0f2a 0x1aa202bc0010eea))) (q (q (w 0xc1404b87e90826 0x1963f1816302c2 0x10e50f80430255 0x201c10e813300c9) (w 0xebc00240658fc6 0x110c0f881dd0826 0x8c072828512e2 0xc14032820d010e)) (q (w 0x1fc021807f0fc6 0x1e5c0c4801d0dd6 0xabc2448721002e 0x1e7c00185030382) (w 0x15c3ba87950f26 0x51409140058002 0x41c088816100ee 0x1e5412d83490206)))) (q (q (q (w 0x1c8400080050f3e 0x7c00740178002 0x64215825b0e7a 0x174c215839d0692) (w 0x1e4c00080030e42 0x43cf8795002e 0x39410e400f800a 0x5440a9802f0266)) (q (w 0x110c04a83f10646 0x1ec4b880ab0146 0x8bc027868f010a 0xc24680bd0dd6) (w 0x3c3838721000a 0x1e4a002c0010f2a 0xc007800506ba 0x1c1a002c03b0002))) (q (q (w 0x8401b400f813a 0x5e00080050006 0x24d41d1808107b9 0x7043c98721035e) (w 0x140c3008415002e 0x400280030ba6 0x4e3f18012800b 0x400280030e42)) (q (w 0xd401886b0802f 0x1284375807b010a 0x12343c8801d0d1e 0x1c1c3ca80030a06) (w 0xf440c9821f0002 0x5c39087e3000a 0x5e000879f0006 0x1dd200ec8910ee9)))))))) (q (q (q (q (q (q (w 0x400280170132 0x9b441380b8802f 0xcfc13b8508803f 0x24740f687dd09ce) (w 0x4541b181190fb6 0x7c38380f502d6 0x24c439086eb0672 0x1e7c3cd84890856)) (q (w 0x140c19a87930f2a 0x400b8003000a 0x5c1678774802f 0xfc00080030ba6) (w 0x87200bc003000a 0xac422d80ff0182 0xb4409d82870326 0x7e070826d0536))) (q (q (w 0x7c017c7e30635 0x9b4070805b075a 0xc2e98005002e 0x167c03d8022803f) (w 0x2f452882410dd6 0x87400a808b0636 0x15ac34787e30422 0x7c383848d1152)) (q (w 0x15cc23e87950e42 0xc2e98005002e 0x4c00740158002 0x543c982430e42) (w 0x40018005002e 0xcf413d81d88003 0xf0c0bd40039662 0x1d1418980058d02)))) (q (q (q (w 0xcf40398b61052a 0x165411485670bfa 0x9c001842b12b6 0x19a2001c5d504f6) (w 0x261411c8809016e 0x33c0f4816b0fb2 0xe0018000801f 0x2cbc07580590845)) (q (w 0xc4dd89a51082 0xd3c0e4827b001e 0x17a001c0010e5a 0x2cc442085d5067a) (w 0xc3e187ab0027 0x71a001c0270002 0x400187af0026 0x17544848b308007))) (q (q (w 0x5e448877c802b 0x3ec00fc0490eed 0x3ac598833d004e 0x4001877d1082) (w 0xc013801f1122 0xe4c09b40038002 0x324494402388fe 0xd614f87788063)) (q (w 0x8a009c0130001 0x4c029403b81d6 0x152c09340138006 0x159c19e858f16c2) (w 0x180413d890b0bf2 0x1d8418886ac809f 0xe400d817f154a 0x2cbc28787a302ba))))) (q (q (q (q (w 0x6c4420859713ee 0x1e9c3bb827b055e 0x4c11589bb0f56 0xe0008003004e) (w 0x1c9424180ef02dd 0xb7c37781650126 0x159c2bd857d12b6 0x9ec5b0833d16b2)) (q (w 0xce01987608027 0xc4c114800511a9 0x4c215895b062a 0xc2e98503007a) (w 0x16000872d04f6 0xcf42e28b211095 0x15ec1d384190236 0x160818004807b))) (q (q (w 0x173406187450f59 0x158c04685f102aa 0x87401e8483001a 0x1f8c49a84c90622) (w 0x1c9400185d30026 0x1608180050002 0x22140c480c90099 0xabc3a2878d03d6)) (q (w 0x180c07b87268027 0xf6000871d1312 0x173406187450ef5 0x158c04685f102aa) (w 0x1a026c483128e 0xcf42dd855f0582 0x36420c811b04ea 0x8740268401074e)))) (q (q (q (w 0x1f8c49a84c9060a 0xf6c01e88910206 0x42c000846b0006 0x160028035000a) (w 0x14ac2f883a71609 0x23542b381c30a96 0x1a3c215895b0012 0x413d85d3091a)) (q (w 0x1f8c27185cd060a 0x3c00986fb0e1a 0x1400080030e5a 0x21d44d486d8807b) (w 0x424688910e06 0x22ea01ec03d000a 0x7a445b86d901da 0x1ec40c1803504f6))) (q (q (w 0xf4385887702fe 0x112002c001000a 0x30c1f6403d9312 0xf43c14045830a) (w 0x100419e8006807b 0x128425b8483014a 0x21c022400788d6 0x1c0e787bd021e)) (q (w 0x1f8c2648305043a 0xf41a7872f0206 0x1f1400180010216 0x2632003c0050f6a) (w 0x1ef44c4878302d6 0x1c38a824d0e8a 0x1600287b50002 0xc02881c9073d)))))) (q (q (q (w 0x163a003c001000a 0xf613d8b610dc2 0x173401e804b07e9 0x440168567067a) (w 0x180420a80e90f82 0x400280030ba6 0x173414c4007800e 0x1054010802d0e2a)) (q (w 0x400280070ba6 0x9cc5ac40058006 0x256c069856701d6 0x413d87a10912) (w 0x7c2e6893100ba 0x4c3d187a10002 0x7c024815d0392 0x9c00287a70006))) (q (q (w 0x3c00f40078002 0x1c38487a10f4e 0x1e0008027000a 0x8ac3bb85d3009d) (w 0x1c0018001004e 0xe002806b000a 0x4d2002c2db16c1 0x1284079400786a6)) (q (w 0x201c0d0855f039e 0x40c0028311098a 0xc00085d504f2 0x4dc28887ca801f) (w 0x462ea8b2f0362 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,40),(1,16106823733),(2,609139043363761848978120343593),(3,604148895236816326948844724285),(5,132506655055936),(6,14631420108),(7,594280740541187516928208052289),(8,7932563873039965880361),(10,1153039709019480105),(11,126458266435648),(12,62128916963333),(14,14429093952),(17,972895727079186473),(18,594280740393613515956462977049),(19,712789),(21,132506520838208),(23,127006277869620),(24,50583239565331),(25,8052379081629929173741124454498308),(26,15033172032),(27,15101247572),(29,972895723924561943),(30,77379369531695934778884137),(31,15503990836),(32,117655261069376),(33,7969822186296333893716),(35,972895727280881799),(42,132506655170695),(52,508963388110790697),(53,131955757547605),(54,918838788125540497),(55,140744401281065),(57,387356301359226901),(68,12953264180),(71,1080990369507369117),(77,125907034677300),(80,609136323133165821067845468208),(86,4949373442901844437179840554729504),(88,1085493419378917462),(89,60480052076566),(90,62128782958640),(91,62126769430560),(93,123160135065756),(98,132506252394582),(99,1824004580007124998),(102,255045269948591727322652147716),(107,8412152194057900466201),(108,1044962121573064857),(110,86321528971316),(112,86321931657268),(113,84122639835188),(115,12952436760),(116,15973753047),(123,1152977035648737321),(124,963854438668697652),(125,1080990368836075670),(141,118211594469529),(150,9002857846829123764256),(151,83567179104280),(154,73748644438087930535747616),(155,118204412772393),(156,1008892088639037473),(160,981889732597473426),(164,604171565252283269406723293236),(166,707149813825806388),(167,594280740061572183659096752273),(184,1153055661200433309),(188,1085485170691981398),(189,4095636594410358423596),(192,463926289976598566),(193,46732801286149),(196,454899300049502253),(197,15100780596),(207,828757449729155124),(208,125905692565556),(224,83569729527861),(226,1949889),(228,105565531840553),(229,292768064666509353),(249,14905446628855235551270),(250,15089914069593136472110),(254,105565532651561),(259,84122438516868),(261,1153039709019553833),(263,436884902009765913),(265,60480052248617),(270,12483674284),(276,508950741915131945),(284,218254736023556),(302,105014568730665),(314,131957033566249),(316,131957033582633),(324,12953559092),(325,6845816896),(328,2150190451166439119284305637072900),(330,508942496181952557),(336,1153054010791165993),(345,15100182592),(353,860234813532446741),(357,16175186135),(361,9002857885867223318580),(364,9002857882567748780084),(368,7932608911783676600353),(383,7969700589106730508421),(397,103915527053364),(410,2007092),(412,12684861492),(417,140753663287468),(437,210474893807917694734290722820),(444,534853873601235722806479700113),(451,508962289739964421),(468,16443547700),(472,12685000756),(483,132506655170726),(488,95669055627316),(498,14362574933),(507,14429315135),(523,8855477605656192819332),(571,3910984491794084233254),(574,16175128801),(575,118761685827734),(577,131956228079773),(586,12684099636),(595,60480052314153),(610,1108017465165070486),(630,4169419077551399444488),(647,508963387104108580),(648,1108003712746020902),(649,1751958533525987372),(666,123709488152729),(672,7181492262),(681,1639370194458083372),(690,1648379043718479918),(693,118208037281844),(694,609138438938087785239549386760),(704,9445602264931514851380),(705,1080995317645164718),(708,131951194325124),(712,16174653492),(721,6912925703),(730,16174997556),(743,14765531188),(754,56628070391833),(780,218254266122244),(786,132506520363060),(790,436896995362414609),(793,140752186482740),(798,477438192128532521),(802,17181630654),(817,4021840617514677665829),(818,1769972931565568044),(819,1974503),(820,1783483730447679532),(823,1842030525603495980),(824,436884900734509078),(826,53332018872397),(828,1044961022799355956),(832,4021840609816753848364),(833,16175128628),(839,127008090284164),(848,1031422182813761588),(850,1098991021638000788),(861,1031448572636536884),(870,15302574180),(918,131948576514089),(922,3910984495093021786149),(930,55528894308372),(931,15053020599040051159118),(962,4026966036),(965,15101255873),(966,55529364168745),(980,7969682573058819367045),(992,15101255870),(1001,46733271146521),(1008,4161183766),(1009,1892527),(1010,118761685926038),(1012,84122774044756),(1027,1564844),(1031,134153035948125),(1035,15101304916),(1039,73752592072835554580340769),(1042,3172948079714691497988),(1043,84122639433780),(1046,1153054009516851357),(1051,14462751813578181165097),(1056,56628405936150),(1059,463918593932075033),(1061,4161183782),(1065,454892702644117542),(1071,55531511914578),(1075,4021867640762514702414),(1096,1761473),(1104,3911124121526621863942),(1108,16510730427),(1115,26391030841369),(1117,32038674240281149647765508),(1118,982956429866872753465600450581),(1121,62127104729096),(1130,508966136890007593),(1161,22542136057878),(1163,508942496047636512),(1165,60480052568105),(1168,118780872928278789386240038),(1169,16175112380),(1170,2324505948611653345288),(1171,17181818943),(1174,1107989969521737776),(1176,1098940437995462673),(1178,14698602653),(1182,7969961798434873802886),(1197,62129789739056),(1199,7895895594564756512854),(1200,15973671102),(1202,16174997694),(1203,283753167555133465),(1214,16175128791),(1215,22542136057863),(1220,15369691329),(1222,22542136057876),(1232,17247895616),(1238,972861642084851847),(1245,15436791910),(1247,16174997697),(1252,56631627472937),(1255,4094124070),(1256,123709487784083),(1258,122407650382620728698175556),(1289,1108009217821393049),(1292,62128917299232),(1295,972878684850626695),(1301,7600914337965114785926),(1311,55531511914516),(1320,17181843687),(1321,56631157776425),(1332,1108004270019068039),(1336,436884902143983641),(1341,508967236401635369),(1361,707149264137011284),(1362,2150190453282059294599408634609668),(1367,5838782483),(1379,8265105216507475050644),(1390,17181761726),(1392,14315123789751604518916),(1419,1918569482702643314692),(1420,14610298741271156154444),(1423,454917444138770437),(1431,56628070391816),(1432,56629010014249),(1446,56630687957060),(1452,15973802174),(1456,508942496182009897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2078210 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x28fc42f838706d5 0x443db801389da 0xcd4215881f0942 0x1c1af801f84f6) (w 0x42c2ea8103000a 0xcd4000872d04f6 0x2352003c00f0006 0xc441db8011101e)) (q (w 0x2cbc0818137000a 0xcd42ea80070f5e 0x16001800104f6 0x46c13a85c90d41) (w 0x2282003c3a701b2 0x19c03082e9162e 0x3e295856d0352 0x3c1be851d0141))) (q (q (w 0x3e27186bb0cf2 0x36424180130e4d 0x133405a800f04ea 0x22a42f8821d0942) (w 0x23542b382e10a96 0x1754215895b026a 0x9ec39683350216 0x400287e30762)) (q (w 0x1c006400f8006 0x38449a86a507a2 0xec419a8725000f 0xc002800f0fc6) (w 0x128c33140058002 0x10ac0e980110b2a 0x144433a8137072e 0x2ca007c1b10baa)))) (q (q (q (w 0x460d882e907ee 0x19e428281490ef5 0xd3440382130762 0x17242e284c5067a) (w 0x14441c9811b04f2 0x1df40d88103026e 0x1400083350baa 0x1a009c0030112)) (q (w 0x1c74003c3b1066a 0x1400980010fc6 0x3a002c0030112 0x7c387800f89ca) (w 0xcf409a8a7116c2 0x144ad856712c2 0xc19a872d04f6 0x179400040138002))) (q (q (w 0x9ec002870b0f5e 0x2b2009c0130002 0x1dfc23583350856 0x35a00fc003092a) (w 0xc097846b001e 0x4c3be8001000a 0x53c0758010801f 0x1b9c246800f04d2)) (q (w 0x1df438e801f02d2 0x4bc23580d71312 0x4c0018001000a 0x4b2007c013006a) (w 0x4e13d89170622 0x7e00183350002 0xf440cf848d0d1d 0x4e40fe80218fc6))))) (q (q (q (q (w 0x41a7801f005b 0x7e00780050006 0x26240fe80210e39 0x400f812f01ae) (w 0x3c002846b0006 0x17c42418724803f 0x159c2bd858f0a96 0xcf448b831116b2)) (q (w 0xd3c016827b06be 0xcd400780050002 0x7c01a801f0006 0x16242468a68800b) (w 0xe4c02c88c2801f 0x11fc1bc81250de6 0x40c2ea80230902 0x121c00180e10002))) (q (q (w 0x8a00fc00513a2 0xbc16c40218206 0x4942dd85c90052 0x38402385890fca) (w 0x7c08189d1090e 0x1ca200fc0050006 0x8e24381030046 0x11640a087e31455)) (q (w 0x40c3d4893d074e 0x2407185351426 0x17540008023082e 0xc002848713a2) (w 0x23c0024009803e 0x9ec2f28728803f 0x2ca011c6fb0e3a 0x17ec2b380fb01d6)))) (q (q (q (w 0x1824394820b067a 0x400280090046 0xc002803f003e 0x7cc1da89d4800b) (w 0xb640be81d303aa 0xe4c1cb84850b92 0x4409b867501d6 0x1ed43e285d50a22)) (q (w 0xce419a80e10362 0x2639787c30f06 0x1400487e3000d 0x1439780030002) (w 0x123401d89128013 0x1c543da816b0e2a 0x143c180010012 0xb4c2e4800e8023))) (q (q (w 0xf4418d81a1033e 0x15ac00887c30fc6 0x7f406b83a90e5e 0xc00080090e2a) (w 0x143da85d508d6 0x121c01040099122 0x25fc063898c801f 0x441ab80248023)) (q (w 0x3c38a88b703e6 0xfc3e287c30362 0x1e0c00080090006 0x16004878b000a) (w 0xb9c19e80eb00d9 0xb6437682ad05c6 0xcd419c86a51262 0x6c4384872301c2)))))) (q (q (q (q (q (w 0x9c3d0850f02fa 0x2dc4e787348013 0x143c004816b041e 0x1e843d3800304f6) (w 0x40d88027000a 0x35c04d87228013 0x3e3bb80f90e12 0x1e8400187a50012)) (q (w 0x260008027000a 0x5344af81590249 0x12242b385fd01ba 0x413d87a112b6) (w 0xcd449886ed01c2 0x1e8400180090ba6 0x143848005004e 0x259c5384009804e))) (q (q (w 0x9ec1f2800902d6 0x401380050f42 0x9c00187a1001e 0x62a004c0050002) (w 0x1439180090006 0xe002806b004e 0x134c05a849110cd 0x154a002c42b1432)) (q (w 0x1b0405783c30e8a 0xc4c0fa88bb02f6 0x72c3f0884b052a 0x159c4b0833d1662) (w 0x644ad822911aa 0x1e7c13d879b0856 0x1e7a004c0030002 0x3e00180010026)))) (q (q (q (w 0x1e640d8806908ed 0x201c5b08007043e 0x1b421582e1069a 0x1c8441383390d4a) (w 0x24c43758103001e 0xcd4000879f0f36 0x1e00187950012 0x8e406b88bd0229)) (q (w 0x10a4340866909ca 0x159c2c78a7b045a 0xd0449285fd00c6 0x83c1af833d067e) (w 0x1e6c003870702d6 0x9ec3ca85d508d6 0x7400080030f3e 0x205c01e40078006))) (q (q (w 0x3a43e08567067a 0x1e7c00386010566 0x2b1a003c0030002 0x10c55180790fd2) (w 0x140b686eb143e 0x1e6c244842b11aa 0x724390827b0f2a 0x1c000879f069e)) (q (w 0x1bc14540058006 0x400287750c06 0x1600380030f26 0x1438388470381) (w 0x1c00187930002 0x23541f48b18800b 0x18642158a53169a 0x143c5978aaf0036))))) (q (q (q (q (w 0x2613d81b10b46 0x534103815905fd 0x12244d6892d01ba 0x209c13d86eb0856) (w 0x243cc85d30e42 0x2243ba83351262 0x1c3c98795000a 0xc000879b0f3e)) (q (w 0x1c1c07a86708013 0x1e4c3ca80010012 0x160a007c003000e 0x2ec14681c515ba) (w 0xa241a4858106de 0x3c3ba86030b9e 0x1e543c9862d0dd6 0x1c0048707000a))) (q (q (w 0xda002c0010006 0xe0018005000e 0xed4268840d094d 0xd4c23387470772) (w 0x209401984530062 0x5fc334866f154a 0x6c401c854103a6 0xd0419f8b2f1082)) (q (w 0xa002c2af0306 0x22ea003c33d12ca 0x1d1442981890192 0x2b82004c2af0306) (w 0x5fc148400f8a26 0xcfc1578841000a 0x6c40e9801b0682 0x20dc0074005965e)))) (q (q (q (w 0x3e1a0833f0cca 0x1e8c008c6250e45 0x6c002800f0302 0x1e9c59781b103a6) (w 0xc2c2802702f2 0x160038001067a 0xcf42c289a10c89 0xc2c280270082)) (q (w 0x9c4b28040800f 0x1a007c0030b0a 0x25943d04005800a 0x1419e8003004e) (w 0x246c05887a2800b 0x17ec2b385731376 0xc302833d0f82 0x1600280270002))) (q (q (w 0x16d2009c9bf0ef1 0x159c10987b701ee 0x17fc00082cb14a2 0x6600189230006) (w 0x6e1e3805504b9 0x141ac83110031 0x762ff82a08033 0x2c0008b31002d)) (q (w 0x159c109400b8006 0x5e073877d0596 0x400b802b01ad 0xc005897d0006) (w 0xd243be400b804e 0x64002800a802f 0x4e00180190026 0x32004c3130011))))))) (q (q (q (q (w 0x242c886330686 0x17fc491882d0f46 0x41ac83110f4e 0xc2c28041000a) (w 0x9c0098723004e 0x161400580408013 0xa005c0270006 0x2400c8027018a)) (q (w 0x3c5288016801b 0x10400280010416 0x18140138585001a 0x2592002c0030012) (w 0x40018b31067a 0x17fc2e681708013 0x2600180090e52 0x248c16585790761))) (q (q (w 0x1d12004c0030012 0x543db89650586 0x17fc00080270006 0xc00485b50006) (w 0x30c56387088013 0x21043c287d301d6 0xc441a780270392 0x9c00089230022)) (q (w 0x334490400d8006 0x35c2b28b1f0d8a 0x272431e891b09be 0x1e9c0d8800d0f46) (w 0x9c400e80090f4a 0x14001858504d6 0x2a006c0270002 0xc00e800d000e)))) (q (q (q (w 0xd4403940078002 0xa006c78d0e8a 0x1a0a007c00712fa 0x5e400d86cd001a) (w 0x140c0028003001e 0x160008027000e 0x144d089270015 0xc00385730b0a)) (q (w 0x160018001003a 0xc002847d0011 0x140018027018a 0x159c19e8212800b) (w 0x400182cb12ca 0x1ba003c0050f32 0x43cc80030bfe 0x600280070f26))) (q (w 0x86670005 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  intro h14 h15 h27 h28 h33 h36 h44 h52 h58 h59 h60 h64 h79 h80 h81 h91 h106 h111 h126 h127 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u125 := (R u127 (R u126 (R u121 Z3132 121) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2078210 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1039,Z1958,(R u127 (R u126 Z3293 126) 127)⟩,⟨(R Z190 u100 100),Z1203,(R Z2219 u111 111),Z3604⟩,⟨(R u79 Z543 79),(R u21 Z1458 21),Z2593,Z3923⟩,⟨Z896,(R u36 Z1724 36),(R u127 Z2852 127),Z4074⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1077 21),(R u36 Z2017 36),Z3326⟩,⟨Z395,Z1226,Z2329,Z3745⟩,⟨Z607,(R u126 Z1530 126),Z2639,(R (R Z3950 u14 14) u106 106)⟩,⟨Z927,Z1782,Z2901,Z4124⟩⟩,⟨⟨(R u1 Z103 1),Z1128,Z2057,Z3441⟩,⟨Z455,Z1305,(R (R Z2408 u15 15) u63 63),Z3817⟩,⟨(R Z669 u69 69),(R u27 Z1558 27),(R u37 (R u21 Z2719 21) 37),Z4003⟩,⟨Z981,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u121 Z2937 121),Z4149⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1169 85),Z2135,Z3505⟩,⟨Z497,(R u27 Z1358 27),(R Z2511 u33 33),Z3898⟩,⟨(R (R (R u79 Z773 79) u80 80) u111 111),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2798,Z4037⟩,⟨Z1020,(R u37 Z1906 37),(R u126 Z3198 126),Z1020⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1049 21),(R u37 Z1969 37),(R u127 Z3300 127)⟩,⟨Z288,Z1214,(R (R (R Z2270 u100 100) u106 106) u124 124),Z3642⟩,⟨(R u79 Z556 79),(R u85 Z1475 85),Z2610,Z3930⟩,⟨Z901,Z1729,Z2869,Z4086⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1082 21),Z2025,Z3352⟩,⟨(R Z404 u80 80),Z1231,(R (R Z2354 u14 14) u62 62),Z3752⟩,⟨(R Z616 u80 80),Z1537,Z2645,(R Z3954 u14 14)⟩,⟨Z936,Z1809,Z2911,Z4128⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1133 21),(R Z2062 u100 100),Z3469⟩,⟨Z469,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2444,Z3823⟩,⟨Z706,(R u127 (R u79 Z1589 79) 127),(R u101 (R u85 Z2745 85) 101),Z4017⟩,⟨Z989,(R u37 Z1885 37),(R u121 Z2944 121),Z989⟩⟩,⟨⟨Z158,Z1182,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3521⟩,⟨(R Z510 u106 106),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2548,Z3905⟩,⟨Z795,(R Z1653 u80 80),Z2812,Z4042⟩,⟨Z1025,(R u37 Z1911 37),(R u126 (R Z3205 u125 125) 126),Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),Z3310⟩,⟨(R (R Z326 u5 5) u15 15),Z1218,(R u37 Z2278 37),Z3661⟩,⟨Z570,Z1500,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3934⟩,⟨Z908,(R (R Z1762 u100 100) u106 106),(R (R Z2882 u52 52) u184 184),Z4096⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1104 85),Z2031,Z3412⟩,⟨(R u1 Z414 1),(R u57 Z1242 57),(R u126 Z2369 126),Z3756⟩,⟨(R u79 Z645 79),(R u126 Z1541 126),Z2680,Z3981⟩,⟨(R u27 Z945 27),(R Z1814 u100 100),(R u57 Z2927 57),Z4135⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1143 21),(R u57 Z2070 57),Z3489⟩,⟨Z479,Z1335,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3865⟩,⟨(R Z720 u80 80),Z1608,(R Z2777 u62 62),Z4024⟩,⟨Z1001,(R u101 Z1892 101),(R u121 Z2981 121),Z1001⟩⟩,⟨⟨Z162,Z1193,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3546⟩,⟨(R u27 Z520 27),Z1437,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3910⟩,⟨(R (R Z799 u14 14) u15 15),(R Z1657 u80 80),(R Z2832 u63 63),Z4046⟩,⟨Z1030,(R u101 Z1933 101),(R u126 (R Z3209 u125 125) 126),Z1030⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1068 85),(R u101 Z2000 101),Z3321⟩,⟨(R u79 Z343 79),Z1222,(R u37 Z2287 37),Z3668⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1525 u14 14) u62 62),Z2627,(R Z3943 u14 14)⟩,⟨Z923,(R u36 Z1772 36),Z2889,(R Z4117 u106 106)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1109 85),Z2047,Z3420⟩,⟨(R u65 Z434 65),(R u121 Z1268 121),(R Z2377 u106 106),Z3810⟩,⟨Z651,(R u126 Z1545 126),(R (R Z2699 u100 100) u124 124),(R Z3995 u106 106)⟩,⟨Z959,(R u36 Z1831 36),(R u121 Z2932 121),Z4142⟩⟩,⟨⟨Z141,(R u85 Z1157 85),(R u121 Z2102 121),Z3498⟩,⟨Z486,Z1339,(R (R Z2485 u80 80) u111 111),Z3871⟩,⟨(R u79 Z762 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u126 Z2793 126),Z4028⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1898 101),(R u57 Z3124 57),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z178,Z1199,Z2200,Z3599⟩,⟨(R u27 Z532 27),Z1447,Z2589,Z3914⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1703 65) 101),(R u127 Z2841 127),Z4070⟩,⟨Z1034,(R u101 Z1938 101),(R u127 (R (R Z3260 u111 111) u125 125) 127),Z1034⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1041,(R u37 Z1959 37),(R u127 (R u126 Z3294 126) 127)⟩,⟨(R (R Z268 u5 5) u14 14),Z1205,(R Z2221 u111 111),Z3606⟩,⟨(R u79 Z545 79),(R u21 Z1461 21),Z2594,Z3925⟩,⟨Z897,(R u36 Z1726 36),Z2855,Z4075⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1078 21),Z2019,Z3327⟩,⟨(R Z400 u80 80),Z1227,Z2330,Z3746⟩,⟨(R Z612 u80 80),Z1532,Z2641,(R Z3951 u14 14)⟩,⟨Z929,Z1785,Z2903,Z4125⟩⟩,⟨⟨(R u1 Z104 1),Z1129,(R Z2058 u100 100),Z3443⟩,⟨Z459,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2435,Z3818⟩,⟨Z702,(R (R Z1577 u15 15) u63 63),(R u37 (R u21 Z2720 21) 37),Z4005⟩,⟨(R (R Z983 u81 81) u91 91),(R u37 Z1873 37),(R u121 Z2938 121),Z4150⟩⟩,⟨⟨Z155,(R u85 Z1170 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3506⟩,⟨Z499,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u121 Z2516 121),Z3900⟩,⟨(R (R (R u79 Z774 79) u80 80) u111 111),Z1633,(R u126 Z2799 126),(R Z4039 u106 106)⟩,⟨Z1022,(R u37 Z1907 37),(R u126 Z3199 126),Z1022⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1050 21),(R u37 Z1970 37),(R u126 Z3304 126)⟩,⟨Z290,Z1215,(R (R (R Z2273 u100 100) u106 106) u124 124),Z3644⟩,⟨Z565,(R u85 Z1487 85),Z2613,Z3931⟩,⟨Z903,Z1732,Z2875,Z4088⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1083 21),(R u36 Z2028 36),Z3359⟩,⟨(R Z405 u80 80),Z1232,(R u126 Z2358 126),Z3753⟩,⟨(R Z617 u80 80),Z1538,Z2646,(R Z3955 u14 14)⟩,⟨(R u27 Z941 27),Z1810,(R u57 Z2923 57),Z4129⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1140 21),(R Z2063 u100 100),Z3470⟩,⟨Z473,Z1316,Z2450,Z3824⟩,⟨Z717,(R u127 (R u79 Z1595 79) 127),Z2753,Z4019⟩,⟨Z990,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R u121 Z2945 121) u125 125),Z990⟩⟩,⟨⟨(R u36 Z159 36),Z1187,Z2170,Z3522⟩,⟨Z512,Z1431,Z2551,(R Z3907 u106 106)⟩,⟨Z796,Z1654,Z2813,Z4043⟩,⟨Z1026,(R u37 Z1913 37),(R u126 (R Z3206 u125 125) 126),Z1026⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1060 85),(R u101 Z1988 101),Z3317⟩,⟨(R u79 Z331 79),Z1219,(R u37 Z2281 37),Z3663⟩,⟨Z576,Z1501,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3935⟩,⟨Z920,Z1765,(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4114 u106 106)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1105 85),Z2035,Z3413⟩,⟨(R u1 Z417 1),(R u57 Z1245 57),Z2370,Z3757⟩,⟨(R u79 Z647 79),(R u126 Z1542 126),Z2686,Z3983⟩,⟨Z946,(R u36 Z1819 36),(R u57 Z2928 57),Z4136⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1144 21),(R u57 Z2074 57),Z3491⟩,⟨(R Z480 u14 14),Z1336,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3866⟩,⟨(R Z721 u80 80),Z1609,(R Z2778 u62 62),Z4025⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1894 101),(R u127 (R u121 Z3036 121) 127),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z172,Z1194,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3547⟩,⟨Z521,(R (R Z1442 u91 91) u124 124),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3911⟩,⟨(R (R Z801 u14 14) u15 15),(R Z1658 u80 80),(R u127 Z2837 127),Z4066⟩,⟨Z1031,(R u101 Z1934 101),(R u127 Z3246 127),Z1031⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1073 85),(R Z2009 u111 111),Z3322⟩,⟨(R u79 Z344 79),Z1223,(R u37 Z2290 37),Z3670⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1526 u14 14) u62 62),Z2628,(R Z3944 u14 14)⟩,⟨Z924,(R u36 Z1773 36),Z2892,(R Z4118 u106 106)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1110 85),Z2051,Z3424⟩,⟨(R u65 Z437 65),(R u121 Z1271 121),Z2383,Z3811⟩,⟨Z654,(R u126 Z1546 126),Z2700,Z3997⟩,⟨Z968,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u121 Z2933 121),Z4143⟩⟩,⟨⟨(R u36 Z148 36),(R u85 Z1159 85),(R u121 Z2106 121),Z3500⟩,⟨Z488,Z1340,(R (R Z2486 u80 80) u111 111),Z3872⟩,⟨(R u79 Z764 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u126 Z2794 126),Z4029⟩,⟨Z1016,(R u101 Z1901 101),(R (R Z3129 u62 62) u63 63),Z1016⟩⟩,⟨⟨Z179,Z1200,Z2204,Z3601⟩,⟨(R Z534 u15 15),(R u21 Z1449 21),Z2590,(R Z3918 u14 14)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1704 65) 101),(R u127 Z2849 127),Z4071⟩,⟨Z1035,(R u101 Z1939 101),(R u127 (R (R Z3261 u111 111) u125 125) 127),Z1035⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1045 21),(R u37 Z1960 37),(R u127 Z3298 127)⟩,⟨Z284,Z1206,(R Z2222 u111 111),Z3612⟩,⟨Z547,(R u21 Z1462 21),Z2606,Z3927⟩,⟨Z898,(R u36 Z1727 36),Z2859,(R Z4082 u106 106)⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1080 21),(R u36 Z2022 36),Z3328⟩,⟨(R Z401 u80 80),Z1228,Z2340,Z3747⟩,⟨(R Z613 u80 80),(R u126 Z1533 126),Z2642,(R Z3952 u14 14)⟩,⟨(R Z930 u81 81),(R Z1791 u33 33),Z2907,Z4126⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1130 21),(R Z2059 u100 100),Z3446⟩,⟨Z462,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2437,Z3820⟩,⟨Z703,(R u127 Z1583 127),(R u101 (R u85 Z2736 85) 101),Z4006⟩,⟨(R (R Z984 u81 81) u91 91),(R u37 Z1875 37),(R u121 Z2942 121),Z4154⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1171 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3517⟩,⟨Z502,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2541,Z3901⟩,⟨(R (R (R u79 Z775 79) u80 80) u111 111),Z1639,Z2802,Z4040⟩,⟨Z1023,(R u37 Z1908 37),(R u126 Z3200 126),Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1052 21),(R u37 Z1972 37),(R u126 Z3305 126)⟩,⟨Z293,Z1216,(R (R (R Z2275 u100 100) u106 106) u124 124),Z3645⟩,⟨Z566,(R u85 Z1490 85),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3932⟩,⟨Z904,Z1757,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4090⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1085 21),(R u36 Z2029 36),Z3372⟩,⟨Z406,Z1235,Z2359,Z3754⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u126 Z1539 126),Z2674,(R Z3956 u14 14)⟩,⟨Z943,Z1811,(R u57 Z2924 57),Z4133⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1141 21),Z2064,Z3471⟩,⟨Z474,Z1317,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3825⟩,⟨(R Z718 u80 80),(R u127 (R u79 Z1599 79) 127),Z2765,Z4021⟩,⟨Z992,(R u101 Z1889 101),(R u126 (R u121 Z2977 121) 126),Z992⟩⟩,⟨⟨(R u36 Z160 36),Z1189,Z2188,Z3524⟩,⟨(R u27 Z515 27),Z1432,Z2560,Z3908⟩,⟨Z797,(R Z1655 u80 80),(R Z2827 u63 63),Z4044⟩,⟨Z1027,(R Z1931 u166 166),(R u126 (R Z3207 u125 125) 126),Z1027⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1062 85),(R u101 Z1996 101),Z3318⟩,⟨(R u79 Z334 79),Z1220,(R u37 Z2284 37),Z3665⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1511,Z2623,Z3936⟩,⟨Z921,(R u36 Z1770 36),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4115 u106 106)⟩⟩,⟨⟨Z87,(R u85 Z1106 85),Z2045,Z3415⟩,⟨(R u1 Z421 1),(R u57 (R u27 Z1248 27) 57),(R u126 Z2371 126),Z3773⟩,⟨(R u79 Z648 79),Z1543,(R (R Z2694 u100 100) u124 124),Z3987⟩,⟨(R u27 Z954 27),(R u36 Z1822 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4137⟩⟩,⟨⟨(R u65 Z130 65),(R Z1154 u151 151),(R u57 Z2076 57),Z3495⟩,⟨(R Z481 u14 14),Z1337,(R (R Z2483 u80 80) u111 111),Z3868⟩,⟨(R Z723 u80 80),Z1614,(R u126 Z2790 126),Z4026⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1895 101),(R u127 (R u121 Z3037 121) 127),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z173,Z1195,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3548⟩,⟨(R u27 Z522 27),(R (R Z1444 u91 91) u124 124),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3912⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1692 65) 101),Z2839,(R Z4068 u106 106)⟩,⟨Z1032,(R u101 Z1935 101),(R u127 (R (R Z3258 u111 111) u125 125) 127),Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2011,Z3323⟩,⟨(R Z349 u69 69),Z1224,(R Z2299 u173 173),Z3694⟩,⟨Z595,Z1527,Z2630,(R Z3946 u14 14)⟩,⟨Z925,(R u36 Z1774 36),Z2897,(R Z4119 u106 106)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1111 85),Z2052,Z3427⟩,⟨(R u65 Z441 65),(R u121 Z1280 121),Z2387,Z3813⟩,⟨(R u79 Z657 79),Z1553,(R u37 (R u21 Z2710 21) 37),Z3999⟩,⟨Z969,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u121 Z2934 121),Z4144⟩⟩,⟨⟨Z149,(R u85 Z1166 85),(R u121 Z2109 121),Z3501⟩,⟨Z491,(R u27 Z1352 27),Z2488,Z3895⟩,⟨(R u79 Z767 79),(R (R Z1630 u64 64) u160 160),(R u126 Z2796 126),Z4030⟩,⟨Z1017,(R u101 (R Z1904 u69 69) 101),(R u126 Z3196 126),Z1017⟩⟩,⟨⟨Z181,Z1201,(R Z2217 u111 111),Z3602⟩,⟨(R u79 Z539 79),(R u21 Z1452 21),Z2591,Z3920⟩,⟨Z883,Z1712,(R u127 Z2850 127),Z4072⟩,⟨Z1036,(R u101 Z1941 101),(R u127 (R (R Z3263 u111 111) u125 125) 127),Z1036⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u21 Z1048 21),(R u37 Z1961 37),(R u127 Z3299 127)⟩,⟨Z287,Z1213,Z2256,Z3613⟩,⟨(R u79 Z551 79),(R Z1470 u157 157),Z2607,(R Z3929 u106 106)⟩,⟨Z899,(R u36 Z1728 36),Z2862,Z4084⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1081 21),(R u36 Z2023 36),Z3351⟩,⟨(R Z403 u80 80),Z1230,(R (R Z2353 u14 14) u62 62),Z3749⟩,⟨(R Z614 u80 80),(R u126 Z1536 126),Z2644,(R Z3953 u14 14)⟩,⟨(R Z932 u81 81),Z1808,Z2909,Z4127⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1131 21),(R Z2060 u100 100),Z3449⟩,⟨Z463,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2439,Z3822⟩,⟨Z704,(R u127 Z1588 127),(R u101 (R u85 Z2742 85) 101),Z4009⟩,⟨(R (R Z988 u81 81) u91 91),(R u37 Z1879 37),(R u121 Z2943 121),Z4155⟩⟩,⟨⟨(R u36 Z157 36),Z1180,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3519⟩,⟨(R Z509 u106 106),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2547,Z3903⟩,⟨Z794,Z1647,Z2806,Z4041⟩,⟨Z1024,(R u37 Z1910 37),(R u126 Z3204 126),Z1024⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1053 21),(R u101 Z1985 101),(R u126 Z3306 126)⟩,⟨(R Z298 u69 69),Z1217,Z2276,Z3651⟩,⟨Z567,(R Z1496 u125 125),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3933⟩,⟨Z906,(R (R Z1760 u100 100) u106 106),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4094⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1103 85),(R u36 Z2030 36),Z3384⟩,⟨(R u1 Z408 1),(R u57 (R u27 Z1239 27) 57),(R u126 Z2365 126),Z3755⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1540,Z2677,(R Z3957 u14 14)⟩,⟨(R u27 Z944 27),(R Z1813 u100 100),(R u57 Z2926 57),Z4134⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1142 21),(R u57 Z2067 57),Z3488⟩,⟨Z475,Z1322,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3854⟩,⟨(R Z719 u80 80),Z1606,Z2766,(R Z4023 u106 106)⟩,⟨Z995,(R u101 Z1890 101),(R u126 (R u121 Z2979 121) 126),Z995⟩⟩,⟨⟨(R u36 Z161 36),Z1191,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3525⟩,⟨Z516,Z1434,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3909⟩,⟨(R (R Z798 u14 14) u15 15),(R Z1656 u80 80),(R Z2830 u63 63),Z4045⟩,⟨Z1028,(R u101 Z1932 101),(R u126 (R Z3208 u125 125) 126),Z1028⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1064 85),(R u101 Z1997 101),Z3319⟩,⟨(R u79 Z335 79),Z1221,(R u37 Z2285 37),Z3666⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1524 u14 14) u62 62),Z2626,(R Z3941 u14 14)⟩,⟨Z922,(R u36 Z1771 36),Z2888,(R Z4116 u106 106)⟩⟩,⟨⟨Z88,(R u85 Z1107 85),Z2046,Z3417⟩,⟨(R Z429 u137 137),(R u57 (R u27 Z1251 27) 57),(R u126 Z2375 126),Z3774⟩,⟨Z650,(R u126 Z1544 126),(R (R Z2698 u100 100) u124 124),Z3990⟩,⟨(R u27 Z956 27),(R u36 Z1825 36),(R u121 Z2930 121),Z4141⟩⟩,⟨⟨Z139,(R u85 Z1156 85),(R u57 Z2080 57),Z3496⟩,⟨(R Z484 u14 14),Z1338,(R (R Z2484 u80 80) u111 111),Z3870⟩,⟨(R u79 Z761 79),Z1620,Z2792,Z4027⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1896 101),(R u121 Z3039 121),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z175,Z1197,Z2198,Z3598⟩,⟨(R u27 Z528 27),(R (R Z1445 u91 91) u124 124),Z2588,Z3913⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1698 65) 101),(R u127 Z2840 127),Z4069⟩,⟨Z1033,(R u101 Z1937 101),(R u127 (R Z3259 u125 125) 127),Z1033⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1076,(R u36 Z2016 36),Z3325⟩,⟨(R Z376 u136 136),Z1225,(R (R Z2325 u111 111) u125 125),Z3742⟩,⟨Z599,Z1529,Z2632,(R Z3948 u14 14)⟩,⟨Z926,(R u36 Z1775 36),Z2899,(R Z4120 u106 106)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1112 85),Z2053,Z3428⟩,⟨(R u65 Z443 65),Z1288,(R (R Z2406 u15 15) u63 63),Z3816⟩,⟨(R u79 Z660 79),(R u27 Z1554 27),(R u37 (R u21 Z2716 21) 37),Z4001⟩,⟨Z972,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u121 Z2936 121),Z4148⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1168 85),Z2124,Z3503⟩,⟨Z496,(R u27 Z1355 27),(R u57 Z2490 57),(R Z3896 u14 14)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u126 Z2797 126),Z4035⟩,⟨Z1019,Z1905,(R u126 Z3197 126),Z1019⟩⟩,⟨⟨Z184,Z1202,(R Z2218 u111 111),Z3603⟩,⟨Z542,(R u21 Z1456 21),Z2592,Z3922⟩,⟨Z894,(R u36 Z1723 36),Z2851,Z4073⟩,⟨Z1038,Z1957,(R u127 (R u126 Z3292 126) 127),Z1038⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
