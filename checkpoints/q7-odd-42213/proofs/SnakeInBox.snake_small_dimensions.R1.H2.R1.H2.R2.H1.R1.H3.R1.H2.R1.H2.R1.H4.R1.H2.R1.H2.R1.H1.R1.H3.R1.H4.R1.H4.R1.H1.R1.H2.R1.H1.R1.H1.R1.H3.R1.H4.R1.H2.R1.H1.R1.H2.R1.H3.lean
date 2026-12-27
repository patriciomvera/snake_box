import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s284774 : Store4 := (node (node (node (node (node (lf 9798992004) (lf 123710025162959) (lf 9798992004) (lf 9798992004)) (node (lf 55528357437477) (lf 2056439) (lf 55528357437477) (lf 55528357437477)) (node (lf 434227) (lf 3309873) (lf 434227) (lf 434227)) (lf 14295801989)) (node (node (lf 11611021453) (lf 15504023779) (lf 11611021453) (lf 11611021453)) (node (lf 468400752277372964) (lf 16577781975) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 4161159190) (lf 3219847) (lf 4161159190) (lf 4161159190)) (lf 22549241872)) (node (node (lf 12147925139) (lf 7047258153) (lf 12147925139) (lf 12147925139)) (node (lf 12684992677) (lf 9445872513900345000124) (lf 12684992677) (lf 12684992677)) (node (lf 68723839311917) (lf 1884262) (lf 68723839311917) (lf 68723839311917)) (lf 9003002018649834406084)) (node (node (lf 12684845205) (lf 17114718383) (lf 12684845205) (lf 12684845205)) (node (lf 35737416605737) (lf 141304359002337) (lf 35737416605737) (lf 35737416605737)) (lf 140200686117051) (lf 14698569883))) (node (node (node (lf 13221666949) (lf 140202699579599) (lf 13221666949) (lf 13221666949)) (node (lf 99517145063557) (lf 2056403) (lf 99517145063557) (lf 99517145063557)) (node (lf 1482805) (lf 3178833) (lf 1482805) (lf 1482805)) (lf 14430101703)) (node (node (lf 11745239183) (lf 59380608049188) (lf 11745239183) (lf 11745239183)) (node (lf 8560118009301034123400) (lf 17114833147) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12886417588) (lf 138548129792016) (lf 12886417588) (lf 12886417588)) (lf 15101206733)) (node (node (lf 14295670933) (lf 1908905) (lf 14295670933) (lf 14295670933)) (node (lf 3288719399) (lf 2089087) (lf 3288719399) (lf 3288719399)) (node (lf 12953559227) (lf 139652204838996) (lf 12953559227) (lf 12953559227)) (lf 9076798002144061571270)) (node (node (lf 990895282853150860) (lf 17248936169) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 11215841098488869093392) (lf 141304358772929) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1581121) (lf 139103053766869))) (node (node (node (lf 13356032135) (lf 53332690051105) (lf 13356032135) (lf 13356032135)) (node (lf 1026915284316102788) (lf 9224480056518695862450) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 9002857885867424759972) (lf 3162463) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1044953874766020804)) (node (node (lf 7674638256168252833928) (lf 6980165670) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1532077) (lf 1144052860663316666) (lf 1532077) (lf 1532077)) (node (lf 8254890043) (lf 1572928) (lf 8254890043) (lf 8254890043)) (lf 14430150867)) (node (node (lf 14429642899) (lf 16980484325) (lf 14429642899) (lf 14429642899)) (node (lf 11879702695) (lf 69826371108926) (lf 11879702695) (lf 11879702695)) (lf 12953559213) (lf 9076798002144061472918)) (node (node (lf 6509830161) (lf 1153052362061512880) (lf 6509830161) (lf 6509830161)) (node (lf 12953460911) (lf 17248821441) (lf 12953460911) (lf 12953460911)) (lf 35738154827808) (lf 15101305045))) (node (node (node (lf 9731907719) (lf 53332488618016) (lf 9731907719) (lf 9731907719)) (node (lf 127004935774343) (lf 16443547829) (lf 127004935774343) (lf 127004935774343)) (node (lf 4228276263) (lf 3195245) (lf 4228276263) (lf 4228276263)) (lf 14631420108)) (node (node (lf 14161240211) (lf 9076870068535266164902) (lf 14161240211) (lf 14161240211)) (node (lf 7315267629) (lf 68727664771132) (lf 7315267629) (lf 7315267629)) (node (lf 9224227824150620029082) (lf 1736788) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 753749)) (node (node (lf 2147647496) (lf 1957999) (lf 2147647496) (lf 2147647496)) (node (lf 8781505959783715618958) (lf 9445881521099197104318) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 4362592303) (lf 15101272279)) (node (node (lf 12953329809) (lf 2056437) (lf 12953329809) (lf 12953329809)) (node (lf 12953460909) (lf 3195179) (lf 12953460909) (lf 12953460909)) (lf 9445602264933327044768) (lf 16980353237)))) (node (node (node (node (lf 13221568645) (lf 140202833862871) (lf 13221568645) (lf 13221568645)) (node (lf 55528894308389) (lf 2023651) (lf 55528894308389) (lf 55528894308389)) (node (lf 483379) (lf 3178813) (lf 483379) (lf 483379)) (lf 15369543813)) (node (node (lf 13758505101) (lf 7248609381) (lf 13758505101) (lf 13758505101)) (node (lf 468400752277372936) (lf 2056315) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 3355754518) (lf 105562780467216) (lf 3355754518) (lf 3355754518)) (lf 15101206735)) (node (node (lf 117110136283283) (lf 15638257893) (lf 117110136283283) (lf 117110136283283)) (node (lf 11611185293) (lf 9445872513899808129212) (lf 11611185293) (lf 11611185293)) (node (lf 11658630518499585720364) (lf 2064508) (lf 11658630518499585720364) (lf 11658630518499585720364)) (lf 9003002018649834406036)) (node (node (lf 14832328853) (lf 16040714415) (lf 14832328853) (lf 14832328853)) (node (lf 26941055115281) (lf 141304359002305) (lf 26941055115281) (lf 26941055115281)) (lf 12953575599) (lf 9224371956933029675162))) (node (node (node (lf 11208302727) (lf 14967038159) (lf 11208302727) (lf 11208302727)) (node (lf 125906229469349) (lf 2056371) (lf 125906229469349) (lf 125906229469349)) (node (lf 32988906012708) (lf 3211601) (lf 32988906012708) (lf 32988906012708)) (lf 15503843527)) (node (node (lf 6493974569610265067656) (lf 9003056068993060733092) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8560118009301034107016) (lf 16980599003) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12886417576) (lf 139647641436176) (lf 12886417576) (lf 12886417576)) (lf 1712333)) (node (node (lf 117110136283269) (lf 1941613) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228259887) (lf 69827243532351) (lf 4228259887) (lf 4228259887)) (node (lf 106115557138605) (lf 139654889193596) (lf 106115557138605) (lf 106115557138605)) (lf 8191327264458147414166)) (node (node (lf 12819062935) (lf 17248936113) (lf 12819062935) (lf 12819062935)) (node (lf 11215908654132681342992) (lf 17249050849) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 35738356260913) (lf 14832853205))) (node (node (node (lf 7305658333200028598407) (lf 53332622934096) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1368103) (lf 16980549845) (lf 1368103) (lf 1368103)) (node (lf 9002857885867424759956) (lf 3293535) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1044949476048404616)) (node (node (lf 10403094675) (lf 7382818854) (lf 10403094675) (lf 10403094675)) (node (lf 12483674284) (lf 2072701) (lf 12483674284) (lf 12483674284)) (node (lf 12819325083) (lf 116561118134336) (lf 12819325083) (lf 12819325083)) (lf 14698602707)) (node (node (lf 14429642887) (lf 16980484301) (lf 14429642887) (lf 14429642887)) (node (lf 12819243183) (lf 9445881521099734106334) (lf 12819243183) (lf 12819243183)) (lf 16980123837) (lf 9076798001593970114710)) (node (node (lf 6510092321) (lf 1007667) (lf 6510092321) (lf 6510092321)) (node (lf 11879702673) (lf 1157564759124213952) (lf 11879702673) (lf 11879702673)) (lf 141300197695665) (lf 16980386013))) (node (node (node (lf 11342520455) (lf 8302034753247350751392) (lf 11342520455) (lf 11342520455)) (node (lf 95668787273862) (lf 16443416757) (lf 95668787273862) (lf 95668787273862)) (node (lf 4228276247) (lf 3285391) (lf 4228276247) (lf 4228276247)) (lf 14027432133)) (node (node (lf 7748434236364146507923) (lf 1908841) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315365933) (lf 68726725247036) (lf 7315365933) (lf 7315365933)) (node (lf 1548349) (lf 1753174) (lf 1548349) (lf 1548349)) (lf 696340)) (node (node (lf 1269907) (lf 201219084509230) (lf 1269907) (lf 1269907)) (node (lf 1450033) (lf 9445881518900173848766) (lf 1450033) (lf 1450033)) (lf 8523358271) (lf 14967087323)) (node (node (lf 15101075617) (lf 2007267) (lf 15101075617) (lf 15101075617)) (node (lf 12953460905) (lf 3309867) (lf 12953460905) (lf 12953460905)) (lf 9445602263833815416992) (lf 16980353229)))) (node (node (node (node (lf 11074117765) (lf 15101321431) (lf 11074117765) (lf 11074117765)) (node (lf 55528894341157) (lf 2023635) (lf 55528894341157) (lf 55528894341157)) (node (lf 12550840499) (lf 3195197) (lf 12550840499) (lf 12550840499)) (lf 125908377182341)) (node (node (lf 13758734477) (lf 6980149284) (lf 13758734477) (lf 13758734477)) (node (lf 468400752277356552) (lf 8523849851) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 4161060886) (lf 1179664) (lf 4161060886) (lf 4161060886)) (lf 1712335)) (node (node (lf 12147925125) (lf 1908967) (lf 12147925125) (lf 12147925125)) (node (lf 8707709976289488437388) (lf 9335178535360133824700) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 11658900734477227950124) (lf 2080894) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 9002984002601856041108)) (node (node (lf 846764701211852940) (lf 140203773452495) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 35737416605713) (lf 17249067233) (lf 35737416605713) (lf 35737416605713)) (lf 140200686117039) (lf 1810525))) (node (node (node (lf 11208351879) (lf 17114587351) (lf 11208351879) (lf 11208351879)) (node (lf 125906229502117) (lf 1859763) (lf 125906229502117) (lf 125906229502117)) (node (lf 32988906012692) (lf 3260753) (lf 32988906012692) (lf 32988906012692)) (lf 15503909063)) (node (node (lf 7674566190327676371080) (lf 7382827111) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 163831125229612) (lf 16980598971) (lf 163831125229612) (lf 163831125229612)) (node (lf 4228358203) (lf 1376296) (lf 4228358203) (lf 4228358203)) (lf 1843409)) (node (node (lf 1237015) (lf 68726792429613) (lf 1237015) (lf 1237015)) (node (lf 7449485359) (lf 69827176546366) (lf 7449485359) (lf 7449485359)) (lf 12953559221) (lf 9076798002144061571222)) (node (node (lf 14966546583) (lf 17248886961) (lf 14966546583) (lf 14966546583)) (node (lf 106114751783081) (lf 17249050817) (lf 106114751783081) (lf 106114751783081)) (lf 35738289143840) (lf 16980353243))) (node (node (node (lf 1122313) (lf 53332622934048) (lf 1122313) (lf 1122313)) (node (lf 6912548903) (lf 16980549813) (lf 6912548903) (lf 6912548903)) (node (lf 9002857884217955877012) (lf 3318163) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1044953874094915720)) (node (node (lf 10403111059) (lf 9076870068535266394310) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 68727731888189) (lf 3288703013) (lf 3288703013)) (node (lf 12550824091) (lf 138551351017536) (lf 12550824091) (lf 12550824091)) (lf 14430134419)) (node (node (lf 2147663892) (lf 16980484269) (lf 2147663892) (lf 2147663892)) (node (lf 16040452263) (lf 9445881521099734106302) (lf 16040452263) (lf 16040452263)) (lf 16980091061) (lf 123709622509781)) (node (node (lf 1581217) (lf 999474) (lf 1581217) (lf 1581217)) (node (lf 106114751766697) (lf 3350935) (lf 106114751766697) (lf 106114751766697)) (lf 9445602264933595545760) (lf 139103053717709))) (node (node (node (lf 9731907717) (lf 9445746397715736690848) (lf 9731907717) (lf 9731907717)) (node (lf 1384489) (lf 17114783975) (lf 1384489) (lf 1384489)) (node (lf 4228177943) (lf 3342703) (lf 4228177943) (lf 4228177943)) (lf 14832738501)) (node (node (lf 1220629) (lf 7047274597) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 9445872513900345131228) (lf 11879686309) (lf 11879686309)) (node (lf 68723839311931) (lf 1835104) (lf 68723839311931) (lf 68723839311931)) (lf 119311307415701)) (node (node (lf 1532059) (lf 17114718439) (lf 1532059) (lf 1532059)) (node (lf 35737416622121) (lf 9408965512754617893054) (lf 35737416622121) (lf 35737416622121)) (lf 8523341883) (lf 14832853147)) (node (node (lf 15101075617) (lf 2007251) (lf 15101075617) (lf 15101075617)) (node (lf 12953460881) (lf 3326251) (lf 12953460881) (lf 12953460881)) (lf 14295867589) (lf 1826911)))) (node (node (node (node (lf 11074183301) (lf 14967070935) (lf 11074183301) (lf 11074183301)) (node (lf 99517413531813) (lf 2023603) (lf 99517413531813) (lf 99517413531813)) (node (lf 12148170899) (lf 3277117) (lf 12148170899) (lf 12148170899)) (lf 1026937276964839556)) (node (node (lf 9731956871) (lf 7248584740) (lf 9731956871) (lf 9731956871)) (node (lf 8560118009301034123428) (lf 8389615675) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115288703145) (lf 116557896908816) (lf 106115288703145) (lf 106115288703145)) (lf 14027448465)) (node (node (lf 14295408773) (lf 1908965) (lf 14295408773) (lf 14295408773)) (node (lf 1433647) (lf 9445872510601273245884) (lf 1433647) (lf 1433647)) (node (lf 106115557187765) (lf 126458065109076) (lf 106115557187765) (lf 106115557187765)) (lf 712726)) (node (node (lf 990895282853200020) (lf 140203773452463) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 35737416572945) (lf 17249067201) (lf 35737416572945) (lf 35737416572945)) (lf 17114341567) (lf 68725987057749))) (node (node (node (lf 13355901063) (lf 1843297) (lf 13355901063) (lf 13355901063)) (node (lf 125906229436549) (lf 1728691) (lf 125906229436549) (lf 125906229436549)) (node (lf 6936804533563976614036) (lf 3293521) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14430036103)) (node (node (lf 7674638256168252850312) (lf 60480119693350) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1433773) (lf 17114816699) (lf 1433773) (lf 1433773)) (node (lf 4094124083) (lf 1474612) (lf 4094124083) (lf 4094124083)) (lf 1712273)) (node (node (lf 712727) (lf 200119438647340) (lf 712727) (lf 712727)) (node (lf 4228243495) (lf 69827176415294) (lf 4228243495) (lf 4228243495)) (lf 139101174472885) (lf 9076770979996205891734)) (node (node (lf 1318945) (lf 1153052362329948336) (lf 1318945) (lf 1318945)) (node (lf 106114751783057) (lf 141304224555201) (lf 106114751783057) (lf 106114751783057)) (lf 35738289045536) (lf 139103322218709))) (node (node (node (lf 2751602697) (lf 53332622835744) (lf 2751602697) (lf 2751602697)) (node (lf 96218610196615) (lf 16443547861) (lf 96218610196615) (lf 96218610196615)) (node (lf 9002857885867424645268) (lf 3178861) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1044953874766020744)) (node (node (lf 12013756563) (lf 9076843046387410583718) (lf 12013756563) (lf 12013756563)) (node (lf 4094042157) (lf 68727664902236) (lf 4094042157) (lf 4094042157)) (node (lf 16845856923) (lf 139650862661696) (lf 16845856923) (lf 16845856923)) (lf 1744981)) (node (node (lf 2147663880) (lf 130307497500845) (lf 2147663880) (lf 2147663880)) (node (lf 16040583343) (lf 9445881521099733975230) (lf 16040583343) (lf 16040583343)) (lf 1564735) (lf 14564384981)) (node (node (lf 1843361) (lf 2023669) (lf 1843361) (lf 1843361)) (node (lf 106114751766673) (lf 3162411) (lf 106114751766673) (lf 106114751766673)) (lf 9445602264933595480224) (lf 14832804045))) (node (node (node (lf 9731940485) (lf 9445746396616225063072) (lf 9731940485) (lf 9731940485)) (node (lf 26940786663461) (lf 17114783959) (lf 26940786663461) (lf 26940786663461)) (node (lf 4161159206) (lf 3187075) (lf 4161159206) (lf 4161159206)) (lf 1712209)) (node (node (lf 5704687637) (lf 7047274537) (lf 5704687637) (lf 5704687637)) (node (lf 15906250925) (lf 9445872513900345131196) (lf 15906250925) (lf 15906250925)) (node (lf 68723839311925) (lf 1867876) (lf 68723839311925) (lf 68723839311925)) (lf 121510330671253)) (node (node (lf 1794203) (lf 16040911055) (lf 1794203) (lf 1794203)) (node (lf 26941189333009) (lf 17249067261) (lf 26941189333009) (lf 26941189333009)) (lf 12953575611) (lf 14967070875)) (node (node (lf 1351717) (lf 2007219) (lf 1351717) (lf 1351717)) (node (lf 1466419) (lf 3178801) (lf 1466419) (lf 1466419)) (lf 15369674949) (lf 192422991355990)))))
set_option maxRecDepth 65536 in
private def p284774 : Prog := (q (q (q (q (q (q (q (q (w 0x43e087827f022d 0x19208bc2a5059d 0x2ca032c0c10186 0xb0a060c16102ca) (w 0x7220b0c2c704f2 0x7320b2c29f0412 0xa9415c4209853e 0x72c14281d084ff)) (q (w 0x12c0c081c48397 0x57c0b180b2850b 0xaa417182c082bf 0xb0e15482c082c7) (w 0xb5a009c18f0025 0x63411b42c782ce 0x73e0c681ce869b 0x7021a7c2050399))) (q (q (w 0xaa415f435182fa 0x8340c781d086a7 0x63c0e541d1853e 0xd5e0ad82ce86ab) (w 0x5ea161c2e10585 0x9440b042e181f6 0xd6e15182ce86b3 0xbd605682f505f9)) (q (w 0xbf60aa82950581 0x65a1aec2ad0165 0x2ca0cdc1950336 0x92c0b0435f817a) (w 0xbee17d80ac86c3 0x2aa0f9c1f305f9 0x2a2043c0f5010e 0x8aa054c24901f6)))) (q (q (q (w 0x7b40f140ab82fe 0xabc05940f580be 0x51e0a380b283db 0x44a157c0ff0229) (w 0x4d41484363829a 0x52c0a34137826e 0x5e40ba80ef028f 0x5240a880b286cb)) (q (w 0x41404881108293 0x1fc08740b18162 0x57c068817886cf 0x57a1b4c14b028e) (w 0xdae0ba817b01ee 0x57c077802901b1 0xdac0a5814706d2 0x36602e81388053))) (q (q (w 0x7ca09cc03d06cd 0x34c1af41f385de 0xbbe013802e81a7 0x2e005800d0055) (w 0x3603d815f02f1 0xb6c16b826103d9 0x4840ab82d682f3 0xb6a0f6c2730546)) (q (w 0x24216cc2d90502 0x742002c0050186 0x49c04340c380a6 0x2ae14b80aa810f) (w 0xa20e8c07906d5 0xbdc056402980f2 0x2b617c80ac85b7 0xb6a17bc31f0621))))) (q (q (q (q (w 0xc8418242db863e 0xc16190831885f3 0xc32056c3210159 0xc54187430d8636) (w 0xc4618a8312861f 0x432189c0830449 0x96416643158202 0xc6e0eb81c48633)) (q (w 0x2c408280070221 0x1a60028068800f 0x58416080bf06b9 0x2fe15482d68163) (w 0x44616d83030289 0x1e08280070225 0x3be07b80ef0165 0x1405280150061))) (q (q (w 0x2002c09d00fe 0x41406c40f78082 0x3660bb80ef055a 0x47602b811d0145) (w 0xaac10381b301e9 0xee028803a81eb 0x10402d8107036a 0x6ce01e81ba8083)) (q (w 0x89205fc29f017d 0x4e619f81bb0272 0x70a05fc167017d 0x7e40dac04903ae) (w 0x442181c1b1052a 0x7e416240bb8176 0xc8604a8230863f 0x10e021804b0001)))) (q (q (q (w 0xd42025c18902c9 0x9cc08f416583ea 0x7c00e803084e7 0xc600c82ee803f) (w 0xb8c177c16702ed 0x6c40eb81cc86a3 0xd56029835486bb 0xd7e0d8829b0369)) (q (w 0x72a1b3c10304e9 0x14c0c781990416 0xdae15382b886d3 0xb32142c29b0509) (w 0xb421b6c0cb019a 0x2a168c0cb019a 0x9c02980130042 0x364000815f0032))) (q (q (w 0xcac17681af003e 0xd4a005c04102aa 0xc400040d985c6 0xc60d7801f0082) (w 0xca218cc2a30631 0x840af43538062 0x9bc12a815e8043 0x2a1b7c1af05da)) (q (w 0x9ba005c15506a2 0x43a166c2cd04b2 0x1c41a943518256 0x1d4177435380de) (w 0xc641b7437185ce 0x5dc15f832702ae 0x53c14a82ed0606 0xafe038806f0016)))))) (q (q (q (q (q (w 0xbb412a815f02ed 0x57e03782bf029e 0x57c03983030665 0x9cc1b6415f86a6) (w 0xbba139c0cb0192 0xb6c17f42bf85ce 0x57a17fc0eb05df 0x47a0afc1b901b6)) (q (w 0x6340e4411f82ba 0x2e4127415d8542 0x68418583050446 0x27c081811e8173) (w 0x93c18b822505b6 0xc0c1a4409f8446 0x53c14a824b01b2 0x38c06f809f0446))) (q (q (w 0x27a06cc2190172 0x38e05c80e301be 0xcdc026829f06b9 0x5c07380570666) (w 0x6e406c80e30172 0x57c10a81fd0432 0x36603f82ae8173 0x49205cc0b90685)) (q (w 0x9d2065c0cb0192 0x2dc17f80e3825e 0x39e152827f06da 0xcc41a2814d057d) (w 0x1bc039807101ce 0xbcc166410381b6 0xacc06d816902d6 0x36208fc2a50592)))) (q (q (q (w 0xce411282750536 0x39c00b8059007a 0x4ec12581b9023e 0x83c152827f056e) (w 0x68206cc219033e 0x3ac18080e7861e 0x93405b82ba81d7 0x39e07382fa823f)) (q (w 0x3aa092c13d06d5 0x4f610c80eb823e 0xd140a38079057d 0x9ba0afc331064a) (w 0xb9c1a0824b04ba 0xcc41a2822f0446 0x4f4063815e82d7 0x862063c10301b6))) (q (q (w 0x31c06e812501ce 0xae2063c103023e 0x7fa071c2a701c6 0x37c07182fb0622) (w 0x47c08180d9018e 0x4b417f40c78172 0x36613f811705a2 0x5aa06fc07f06a1)) (q (w 0x3ac06d80cd0192 0x3640cf807100e6 0x854109807300e2 0x2e605c811f018e) (w 0xd2c19580790015 0xd0c17683308017 0x45414582c0818f 0x88c0a783608193))))) (q (q (q (q (w 0x33606383430662 0x27a06cc0b903ca 0x27e06c80dd01c2 0x32206cc35f0665) (w 0x92c15e40c9852a 0x88c14a82df0552 0x79404f8343068a 0x6c40da409f8172)) (q (w 0x3861af833881bb 0x2e40f2809f03ce 0x97416e409f867e 0x38e0eb81c08173) (w 0xb02073c1e501c1 0x3ae14a82a905be 0x4ec073812b0271 0x27c04e816902e2))) (q (q (w 0x10401380008207 0x6bc07e802f003e 0x29401e80de803f 0x3c405940df80b2) (w 0x39c0f380cc81e3 0x362066c1e50206 0x7c19340d980e6 0x7a073c0dd003f)) (q (w 0x5400fc0e70536 0x6400e800081cf 0x7606e8041064e 0xa6c1a382450699) (w 0x25400e827704f6 0x39c0518093003e 0x1c403781e501b2 0xd4200ec09f019a)))) (q (q (q (w 0x9b40c9401f80d2 0x34401180b1030e 0x6bc009802d005e 0x9c0298019031e) (w 0x55400f80450002 0xc8c19a8041052a 0x4e038807300de 0x1c419480fd06a5)) (q (w 0x5dc0ab82ce803f 0xab4078814d0016 0x58417e82550546 0x58c037814d05da) (w 0xa54038814d003e 0x6dc0f38013003e 0x7940668211003a 0x27406f400b813a))) (q (q (w 0x7600581b88027 0x564056401f81c2 0x5c40b781250282 0x684185809f0662) (w 0x8e00b800b0432 0x8c198811d02dd 0x33c05d4023813e 0xb609680a10452)) (q (w 0x514183830d0341 0x5c096802d0102 0x5c40b7813b0026 0x2009c2190212) (w 0x6240e5805100a6 0x7a40eb8199050a 0xccc19a81b103ea 0x27c10a81fd0026))))))) (q (q (q (q (q (q (w 0x4e011800b003e 0x9d2011c27f03fd 0x2040a1812f054e 0xbe40b48109044a) (w 0xc2c18482f70046 0x86410a80170342 0x53414381148047 0x13419c829b06ba)) (q (w 0x1fc02c803d00ae 0x7f4011802d814a 0xc141274023842a 0x8940d080810616) (w 0xce200bc0170446 0x5c016402f86ba 0x86410a802303fa 0x4e005809f0026))) (q (q (w 0x4a00bc04b0331 0x7dc00b4013803a 0x5e0d881d703d6 0x5c00ec1b90665) (w 0x2ca00bc073066e 0xd4400280bd01e6 0x9fc0d3813b000e 0x7ac0fb83350332)) (q (w 0x27414d81f90092 0x27400b812b003a 0x1bc00f800b013e 0x4c03880730646) (w 0xa141b48000800b 0x7dc02081b103ae 0x3f4018400783d6 0x6e4193401780de)))) (q (q (q (w 0x14003801700e2 0x16005801f0026 0x1d40bc80f902ed 0xcfa003c2e702ce) (w 0x30416a4005800a 0x14120833e8017 0x3040bc40058676 0x6c40ae401385ce)) (q (w 0x62c11c401783ae 0x8341a2401d84be 0xd9406b8146803f 0x8e03c81d10052) (w 0xb62014c0f901e1 0x46c13a402d84ce 0x1060d882848063 0x8dc11a80d50135))) (q (q (w 0x65c00181908097 0x1460dc83388007 0x24202bc2ef01d1 0x7f41ab406982fe) (w 0x2060fe835480f3 0x3da034c18100d1 0x6b410e4091808a 0x13c0e3409583b2)) (q (w 0xfe01f81ba809f 0x92c1288227067d 0xbb4064816100fe 0x27e09382e08137) (w 0x5ec0ba813301a5 0x1f410280948143 0xd0c0f3833d05e2 0x79401e814d0136))))) (q (q (q (q (w 0x13c19d80510376 0x1f601f832f036e 0x70a04ac15b0689 0x6e2004c1c10012) (w 0x1cc02a409b83ce 0x29608082748147 0x8b2056c09b0671 0x96412e8341047a)) (q (w 0x9d4152834505a6 0x13c19d40b1867e 0xd1414f82c68177 0x75c05d40bd854a) (w 0x2066c1c30193 0x5b2023c033008e 0xaf409d82df012a 0x11c0664095858a))) (q (q (w 0xd0414e80b8819f 0xc741a2825b0466 0x33a05cc0e505ea 0x90411240cf8526) (w 0x34e098836681a3 0x35610d81a90331 0x35e10081a30435 0x6e206cc05b0001)) (q (w 0xcb206ec33903ca 0x20c06840df81a2 0xa5c0bf81c48107 0x634110804a81c3) (w 0x9041a0833f0542 0x396196823b047e 0x43a073c2a1039d 0x3b400640a18142)))) (q (q (q (w 0x36050814b028e 0x2860458127021d 0x44c04781070001 0x3240e240e9821e) (w 0x90c1a040ed82fe 0x3940c183210456 0x3c6196804f0676 0x3c4079c04f0009)) (q (w 0xcb400081f3067a 0x49c145828d020e 0x53c14a810f022a 0x404480de81e3) (w 0x37a07cc07f01ef 0x3e401b8113024e 0x1fc0a78295067e 0x634121804a81bf))) (q (q (w 0xc841a082210542 0xcb4027833b01ca 0x53c07880df0142 0x75c03481c48097) (w 0x26c02783390676 0x304101802c81bf 0x4dc15880b305d2 0xd0411082a10522)) (q (w 0xcb402f80e50642 0xdc06f833d0176 0x23404580010072 0x12c1a18299011e) (w 0x3603d800c805b 0x3203dc12706c5 0xce404d833d05e2 0xcb4093807b0536)))))) (q (q (q (q (q (w 0x3dc19f803701a2 0xd0c03f802d067e 0x6b4001400d8096 0x91419e81d9031a) (w 0xc8419d80050682 0x49c1968241009e 0xcfc000814d021e 0x49c12480a68007)) (q (w 0x8c4196809301f6 0x1619f823d0642 0x7640eb80ad0679 0x141a080e7005b) (w 0xe401a80bb0686 0x95c06240038006 0x5cc0598199004a 0xb7405e826704ca))) (q (q (w 0xd1400f834102ce 0x41413a82a50642 0x39414380ff0516 0x2840748115065a) (w 0xc14c8343029a 0x2ec02f804b001a 0x1b407340038122 0x8f41a081d7002e)) (q (w 0xa4c18f40058362 0xd1407d8370801b 0xa8c0068343054a 0x9d419f82230496) (w 0xb9c14f800a801b 0xd0c152834504c2 0x340a981510292 0x9d404182a3065a)))) (q (q (q (w 0xfc19d8339000a 0xc1978101009e 0x6c4076400b867e 0xcec012c047052e) (w 0x2c01f8339009e 0xc6a001c003065e 0x2e14c81b1030a 0x1dc0ec80d701a9)) (q (w 0x26c0f2833d040a 0x4005833900a2 0x2e027833b00b6 0x2c01980450001) (w 0xfc01283388017 0x13c19d800b065e 0x960eb833a8017 0x24c1358269014d))) (q (q (w 0x1ac09181ed05ba 0xa7c0128209009a 0xcb403f8345003e 0xc4c08582a3054a) (w 0xce40d8800504ea 0x4a4080813f007e 0xcfc027833b065e 0xc198805f0016)) (q (w 0x13c020833a800b 0x86a002c343000a 0xcf41028077035a 0xce4028809b03ca) (w 0xd0c027833b000a 0x13c0ec833a800b 0xcec01680048017 0x1606c8343009e))))) (q (q (q (q (w 0x2600481d50175 0x24012c1b10175 0x26000829303de 0x44c08a80890255) (w 0xfc1978155005b 0xce40d9828f04fa 0x484026834e8067 0x56c016828701fe)) (q (w 0x7940aa82c3068a 0xa540dd8051007a 0xfc027832f0676 0xcc419c800b0066) (w 0x400280030012 0x794075400980b6 0xcbc0aa81b700a2 0x2dc088402d807e))) (q (q (w 0x5b4139803381a6 0xd1401ac15b02de 0xacc01f802d006f 0x33a016c33100e6) (w 0xb419c81f9004a 0xc0028009067a 0x70c0ce81c48007 0x261528356800b)) (q (w 0x3c0e64025868a 0x2400f400f8392 0xb7c1a1400983fa 0x20410a402d8136) (w 0x75c0d881c303ca 0x3c00483428073 0x75c01c82770526 0xca022c0730362)))) (q (q (q (w 0xce0b7816d0196 0xcc0ad82df0689 0xce404d803f0686 0x13c19d8003008a) (w 0xce051803d00e6 0x6c40eb829302c9 0x5f411d8190808f 0xd040cc82310356)) (q (w 0x46407381df0416 0xa9413a805306aa 0xce41a281b103ae 0x63c063807d05ce) (w 0x20408b404b8662 0x16c061834480b7 0x31c04d833903ae 0xcec00180330096))) (q (q (w 0xc402d4033809e 0x6640238343054a 0x75c1aa81df0416 0x11e03e83388063) (w 0xba025c3310062 0xb8c14f83430136 0xcc40258345003e 0xb401b404b809a)) (q (w 0x12c039809b007e 0xc027833b0066 0xcec0188032805b 0xb419c8003009e) (w 0xd1414f802e806f 0xcc026802d006e 0x252016c04f0676 0xcbc14a81fb06b6)))))))) (q (q (q (q (q (q (w 0x94c0188339007e 0x8340cc815b05e6 0x7f40ef801f0416 0x12c0b48073005a) (w 0xcec10780030066 0x7740e1402d809e 0x4d4089402f83c2 0xce0a380b3037a)) (q (w 0x64a011c1270045 0x4404b81970066 0x67c12480a9010e 0x8c1928071042e) (w 0x38a008c1270036 0x794027833b0362 0x840bb4023842a 0x17407780190056))) (q (q (w 0x1c40a68325004e 0x5fc011801980de 0x46008832d01e6 0x5fc0e0806301c1) (w 0xcbc041833f03ae 0x18c0e240218362 0x67c10940278382 0x8ec1a18197056a)) (q (w 0x434030800d0582 0xa8c080803d037e 0x5fc010832d014a 0xcec0d881d7004e) (w 0xda2006c32f009e 0x9c0be800d005e 0x6c40c781d70036 0x13c19d8021065a)))) (q (q (q (w 0x7c19d400d8022 0x2c4052804f054a 0xa4c19783430202 0x9dc13c829b052e) (w 0xb2c01881208023 0x2f41a180bf068a 0x7f408080a50546 0x12400c80388043)) (q (w 0x2ec0088021065e 0xcba006c011001a 0x340234011807e 0xa540088338801b) (w 0x2405840118526 0xa6c14b832f0202 0x441a1809b0672 0x9dc13c804f0676))) (q (q (w 0x55c14f82d68023 0xa8c152816d068a 0xcec00480a5027e 0x1240224019809e) (w 0x13c19d809b0672 0xcc40398019065e 0xd0c0168003001a 0xa040c781d28033)) (q (w 0xd1403c80530512 0x3419882a30552 0xcbc06e82fc8043 0x332013c339007e) (w 0x6c40fc82c100c2 0xcc40088021004e 0x640168003001a 0xa24007400d8176))))) (q (q (q (q (w 0x7641aa40118502 0xcf4027833b040a 0x142001c003001a 0xd0a006c1e503e2) (w 0xbac1728331004a 0x86c10f81fd05e2 0x2e0058077035a 0x2a00cc0170681)) (q (w 0x3ac1a2400b801a 0x14401a81e502aa 0x26c1a181b700e6 0xfc197800b067a) (w 0x3403e8330801b 0x340fc8338801b 0x8ec0d282708043 0xa4059822304c6))) (q (q (w 0x92c12a82530332 0x58419f82ab055a 0xa4c01083590582 0x31c0a9800d0672) (w 0x4a010c3310686 0xd1414f80af003e 0x13c19d83310292 0xcc400f80068027)) (q (w 0x13c19d8345053e 0x1d403340078026 0x1540f2803d029a 0x2941978003042a) (w 0xa9413a81170236 0x19a009c00b067a 0x1bc0a6804903ee 0x82c10381990026)))) (q (q (q (w 0x13c19d800303fa 0x4e15280a5065e 0x45404f806501bd 0xcc4001814d00ea) (w 0x3fc027833b0362 0x294197829b04ea 0xcf40108007054a 0x12400683390016)) (q (w 0x1c15280a5065e 0x1e010800d0672 0x10200fc0c906a9 0xec00080258192) (w 0xcbc07f801f0086 0xa9400980a504ea 0x6c400382e7068a 0xcc4010804f0676))) (q (q (w 0x1e00683390006 0x4e00680250671 0x4c00081070075 0xce40d880030086) (w 0x76c0cc4001801a 0x2640e18005003a 0xd0406482a1002e 0xcfc112823b047a)) (q (w 0x1fc0d8829b0116 0x3cc06480e0800b 0x2c19e8005065a 0x400683390362) (w 0x3240c78194800b 0x3cc123808d00d2 0xcf40068339065a 0x39a009c0010016)))))) (q (q (q (q (w 0x89411e83410192 0x54009808b067e 0xf40518059009a 0x1c039807f000a) (w 0xce40d8800b067a 0x440f14005801a 0x85c0cc81e503fa 0x65c0cf81a50432)) (q (w 0x63c124801b0336 0x2c19e80030192 0x1cc00683390362 0x4005833d000e) (w 0xa0c0fe800e8007 0x3240bf80ab0046 0xc19680f3048e 0xcf40038073000a))) (q (q (w 0xce40d8829b0016 0x605d8001001a 0xa8c12881f90129 0x24c05c4003852e) (w 0x1fc05a80a700ae 0x42c0ab815901b6 0xa9c004816d02e2 0xc1a1813f054a)) (q (w 0x1cc0068339048e 0x29415181690252 0x2c19e804f0676 0x41978101000e) (w 0x24c0534005813a 0xb5c16e80b904d2 0x1fc042829f00ae 0xd140ab815901b6)))) (q (q (w 0x240b681710216 0x40409f82a5054e 0x62004c09d0546 0x88c0cc823d0416) (w 0x3d404a824b04a6 0x241a1829303f2 0x3419c8005067e 0xa8c0b4812900e6)) (q (w 0xcf4027833b014a 0x419780070016 0x4fc01e8314800b 0xc0eb834301c2) (w 0x141968083067e 0x294027833b0362 0x1c0398001065e 0x2c19e800d0672))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok284774 : (runProg 5 (evenMask 217) (s284774,get4 s284774 0) p284774).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h27 h28 h33 h44 h58 h59 h60 h64 h76 h78 h79 h91 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u97 := (R u33 Z1659 33)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u39 := (R u37 (R u33 Z1878 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u12 := (R (R u33 Z3926 33) u76 76)
  have u17 := (R u33 Z3989 33)
  have u81 := (R u33 Z3991 33)
  have u53 := (R u33 Z4091 33)
  have u117 := (R u33 Z4092 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s284774 := ⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z2413,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z896,(R u121 Z2935 121),Z896,Z896⟩,⟨(R u57 (R u27 Z1239 27) 57),Z3550,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,(R u100 Z1753 100)⟩,⟨⟨(R u78 Z287 78),(R u121 Z2516 121),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u121 Z3039 121),(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z3868,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩,(R (R (R (R Z2034 u36 36) u38 38) u39 39) u56 56)⟩,⟨⟨(R u78 Z491 78),(R u60 Z2662 60),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u85 Z1107 85),Z3207,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1515,(R u33 Z4089 33),Z1515,Z1515⟩,Z2164⟩,⟨⟨(R u78 Z703 78),(R u120 Z2841 120),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1193,Z3293,Z1193,Z1193⟩,Z1583,(R u101 Z2320 101)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2425,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z923,(R u121 Z2940 121),Z923,Z923⟩,⟨Z1288,Z3689,Z1288,Z1288⟩,(R u100 Z1796 100)⟩,⟨⟨(R u79 Z334 79),(R (R (R Z2567 u34 34) u58 58) u178 178),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1040,(R u121 Z3132 121),Z1040,Z1040⟩,⟨(R (R (R Z1443 u76 76) u91 91) u124 124),Z3916,(R (R (R Z1443 u76 76) u91 91) u124 124),(R (R (R Z1443 u76 76) u91 91) u124 124)⟩,(R u100 Z2048 100)⟩,⟨⟨(R u78 Z504 78),(R u120 (R u100 Z2692 100) 120),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u21 Z1130 21),Z3211,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u78 Z1529 78),Z4123,(R u78 Z1529 78),(R u78 Z1529 78)⟩,Z2217⟩,⟨⟨(R u78 Z723 78),(R u120 Z2890 120),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R Z1205 u56 56),Z3300,(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z1606,Z2361⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2439,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z932 u81 81),(R u121 Z2945 121),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1336,Z3750,Z1336,Z1336⟩,(R u100 Z1865 100)⟩,⟨⟨Z405,(R (R (R (R Z2618 u35 35) u49 49) u59 59) u179 179),Z405,Z405⟩,⟨(R u85 Z1062 85),(R Z3155 u117 117),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u21 Z1456 21),(R u33 Z4065 33),(R u21 Z1456 21),(R u21 Z1456 21)⟩,(R u121 Z2093 121)⟩,⟨⟨(R u79 Z551 79),(R u120 Z2790 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u85 Z1156 85),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u78 Z1540 78),Z2221⟩,⟨⟨(R u12 Z795 12),(R u120 Z2910 120),(R u12 Z795 12),(R u12 Z795 12)⟩,⟨(R u120 Z1217 120),(R u120 Z3310 120),(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u78 Z2368 78)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z972,(R u121 Z2981 121),Z972,Z972⟩,⟨(R u27 Z1352 27),Z3811,(R u27 Z1352 27),(R u27 Z1352 27)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,⟨⟨(R u65 Z450 65),Z2645,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1080 21),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1496,(R u33 Z4081 33),Z1496,Z1496⟩,(R (R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58) u170 170)⟩,⟨⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z2806,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z1180,Z3261,Z1180,Z1180⟩,(R u27 Z1558 27),(R u100 Z2254 100)⟩,⟨⟨(R u79 Z811 79),(R u121 Z2931 121),(R u79 Z811 79),(R u79 Z811 79)⟩,⟨(R u120 Z1223 120),Z3519,(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z1657,(R u78 Z2374 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z2414,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z898,(R u121 Z2936 121),Z898,Z898⟩,⟨(R u57 (R u27 Z1248 27) 57),Z3598,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R u100 Z1754 100)⟩,⟨⟨(R u78 Z288 78),(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R Z1014 u28 28) u148 148),Z3105,(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z3903,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩,(R u100 Z2042 100)⟩,⟨⟨Z495,(R u100 Z2676 100),Z495,Z495⟩,⟨(R u85 Z1108 85),Z3208,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R Z1521 u14 14),(R u33 Z4099 33),(R Z1521 u14 14),(R Z1521 u14 14)⟩,Z2166⟩,⟨⟨(R u78 Z704 78),(R u120 Z2842 120),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1194,Z3294,Z1194,Z1194⟩,(R u79 Z1587 79),Z2325⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u79 Z2426 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z924,(R u121 Z2941 121),Z924,Z924⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z3690,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,(R u100 Z1797 100)⟩,⟨⟨Z400,Z2591,Z400,Z400⟩,⟨Z1041,(R u121 Z3137 121),Z1041,Z1041⟩,⟨(R (R (R Z1445 u76 76) u91 91) u124 124),Z3917,(R (R (R Z1445 u76 76) u91 91) u124 124),(R (R (R Z1445 u76 76) u91 91) u124 124)⟩,(R u120 (R u100 Z2049 100) 120)⟩,⟨⟨Z505,Z2753,Z505,Z505⟩,⟨(R u21 Z1131 21),Z3227,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1537,Z4167,Z1537,Z1537⟩,Z2218⟩,⟨⟨(R u79 Z762 79),(R u120 Z2894 120),(R u79 Z762 79),(R u79 Z762 79)⟩,⟨(R Z1206 u56 56),(R u120 Z3304 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z1608,(R u78 Z2362 78)⟩⟩,⟨⟨⟨Z139,(R (R (R Z2456 u44 44) u64 64) u176 176),Z139,Z139⟩,⟨Z936,(R u121 Z2978 121),Z936,Z936⟩,⟨Z1337,Z3755,Z1337,Z1337⟩,(R u100 Z1867 100)⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z2620 u35 35) u49 49) u59 59) u179 179),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z3158,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u85 Z1487 85),Z4068,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u121 Z2102 121)⟩,⟨⟨(R u79 Z556 79),(R u120 Z2793 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u85 Z1157 85),Z3258,(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R u78 Z1542 78),Z2222⟩,⟨⟨(R u12 Z796 12),(R u57 Z2925 57),(R u12 Z796 12),(R u12 Z796 12)⟩,⟨(R u120 Z1218 120),(R Z3313 u124 124),(R u120 Z1218 120),(R u120 Z1218 120)⟩,Z1650,(R u78 Z2371 78)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z2483,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R (R Z983 u81 81) u91 91),(R u121 Z2982 121),(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,⟨(R u27 Z1353 27),Z3823,(R u27 Z1353 27),(R u27 Z1353 27)⟩,(R u101 Z1932 101)⟩,⟨⟨Z455,Z2647,Z455,Z455⟩,⟨(R u21 Z1085 21),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1500,(R u33 Z4083 33),Z1500,Z1500⟩,(R (R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58) u170 170)⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R (R (R Z2830 u39 39) u53 53) u56 56),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1182,Z3262,Z1182,Z1182⟩,(R u27 Z1560 27),(R u101 Z2304 101)⟩,⟨⟨(R u79 Z813 79),(R u121 Z2932 121),(R u79 Z813 79),(R u79 Z813 79)⟩,⟨(R u120 Z1226 120),Z3524,(R u120 Z1226 120),(R u120 Z1226 120)⟩,Z1658,(R u78 Z2375 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R u79 Z2415 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z901,(R u121 Z2937 121),Z901,Z901⟩,⟨(R u121 Z1268 121),Z3599,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z1758⟩,⟨⟨(R u78 Z293 78),(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u57 Z3106 57),(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u33 Z3904 33),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩,(R u120 (R u100 Z2043 100) 120)⟩,⟨⟨(R u78 Z502 78),(R u120 (R u100 Z2679 100) 120),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1128,Z3209,Z1128,Z1128⟩,⟨(R Z1525 u14 14),(R u33 Z4101 33),(R Z1525 u14 14),(R Z1525 u14 14)⟩,Z2167⟩,⟨⟨(R u78 Z718 78),Z2849,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1196,(R u120 Z3298 120),Z1196,Z1196⟩,Z1588,Z2329⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u79 Z2427 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z927,(R u121 Z2943 121),Z927,Z927⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z3692,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,(R u100 Z1799 100)⟩,⟨⟨Z401,(R (R (R (R Z2615 u35 35) u49 49) u59 59) u179 179),Z401,Z401⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z3138 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u21 Z1449 21),(R u33 Z4020 33),(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R u120 (R u100 Z2054 100) 120)⟩,⟨⟨Z512,Z2771,Z512,Z512⟩,⟨(R u21 Z1133 21),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u78 Z1538 78),Z2219⟩,⟨⟨(R u79 Z763 79),(R u120 Z2903 120),(R u79 Z763 79),(R u79 Z763 79)⟩,⟨Z1213,(R u120 Z3305 120),Z1213,Z1213⟩,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u78 Z2365 78)⟩⟩,⟨⟨⟨Z141,(R (R (R Z2458 u44 44) u64 64) u176 176),Z141,Z141⟩,⟨(R u27 Z945 27),(R u121 Z2979 121),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1339,Z3756,Z1339,Z1339⟩,(R u100 Z1868 100)⟩,⟨⟨(R u65 Z443 65),Z2641,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1077 21),Z3168,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u85 Z1490 85),Z4077,(R u85 Z1490 85),(R u85 Z1490 85)⟩,(R u121 Z2106 121)⟩,⟨⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u120 Z2794 120),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1168 85),Z3259,(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u78 Z1545 78),Z2250⟩,⟨⟨(R u79 (R u78 Z806 78) 79),(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),(R u79 (R u78 Z806 78) 79),(R u79 (R u78 Z806 78) 79)⟩,⟨Z1219,Z3328,Z1219,Z1219⟩,Z1655,Z2372⟩⟩,⟨⟨⟨(R u100 Z180 100),Z2486,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z989,(R u121 Z3036 121),Z989,Z989⟩,⟨(R u27 Z1358 27),Z3825,(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R u101 Z1936 101)⟩,⟨⟨Z459,(R u60 Z2649 60),Z459,Z459⟩,⟨(R u85 Z1103 85),Z3205,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1504,(R u33 Z4085 33),Z1504,Z1504⟩,Z2158⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R u120 Z2837 120),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1187,Z3263,Z1187,Z1187⟩,(R u27 Z1566 27),(R u101 Z2311 101)⟩,⟨⟨(R u78 Z819 78),(R u121 Z2933 121),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u120 Z1228 120),Z3525,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u100 Z1749 100),Z2382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R u79 Z2421 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z920,(R u121 Z2938 121),Z920,Z920⟩,⟨(R u121 Z1271 121),Z3602,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z1763 u97 97)⟩,⟨⟨(R u79 Z331 79),(R (R (R (R Z2566 u34 34) u49 49) u58 58) u178 178),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1037,(R u57 Z3112 57),Z1037,Z1037⟩,⟨Z1431,Z3907,Z1431,Z1431⟩,(R u120 Z2047 120)⟩,⟨⟨(R u78 Z503 78),(R u120 (R u100 Z2685 100) 120),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1129,Z3210,Z1129,Z1129⟩,⟨Z1527,Z4117,Z1527,Z1527⟩,(R (R (R (R (R Z2194 u35 35) u41 41) u44 44) u59 59) u171 171)⟩,⟨⟨(R u78 Z720 78),Z2850,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1199,(R u120 Z3299 120),Z1199,Z1199⟩,(R u79 Z1589 79),Z2341⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2435,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z929,(R u121 Z2944 121),Z929,Z929⟩,⟨Z1335,Z3694,Z1335,Z1335⟩,(R u100 Z1800 100)⟩,⟨⟨Z404,(R (R (R Z2617 u35 35) u49 49) u179 179),Z404,Z404⟩,⟨(R u85 Z1060 85),(R u121 Z3144 121),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u21 Z1452 21),(R u33 Z4036 33),(R u21 Z1452 21),(R u21 Z1452 21)⟩,(R u120 (R u100 Z2056 100) 120)⟩,⟨⟨(R u27 (R u12 Z522 12) 27),(R (R (R Z2777 u38 38) u53 53) u56 56),(R u27 (R u12 Z522 12) 27),(R u27 (R u12 Z522 12) 27)⟩,⟨(R u21 Z1140 21),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1140 21),(R u21 Z1140 21)⟩,Z1539,Z2220⟩,⟨⟨Z777,(R u120 Z2909 120),Z777,Z777⟩,⟨Z1216,Z3306,Z1216,Z1216⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2367⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z968,(R u121 Z2980 121),Z968,Z968⟩,⟨Z1340,Z3810,Z1340,Z1340⟩,(R u100 Z1869 100)⟩,⟨⟨(R u65 Z449 65),Z2644,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u21 Z1078 21),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u85 Z1493 85),Z4078,(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2117⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z2798,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1170 85),Z3260,(R u85 Z1170 85),(R u85 Z1170 85)⟩,Z1553,(R u100 Z2251 100)⟩,⟨⟨(R u79 (R u78 Z807 78) 79),(R u121 Z2930 121),(R u79 (R u78 Z807 78) 79),(R u79 (R u78 Z807 78) 79)⟩,⟨Z1222,Z3517,Z1222,Z1222⟩,Z1656,(R u78 Z2373 78)⟩⟩,⟨⟨⟨(R u78 Z284 78),Z2487,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z990,(R u121 Z3037 121),Z990,Z990⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z3866,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,Z2011⟩,⟨⟨(R u12 Z475 12),(R u60 Z2656 60),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u85 Z1106 85),Z3206,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1513,(R u33 Z4087 33),Z1513,Z1513⟩,Z2161⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R u120 Z2838 120),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1188,(R u120 Z3292 120),Z1188,Z1188⟩,(R u79 Z1582 79),(R u101 Z2317 101)⟩,⟨⟨Z883,(R u121 Z2934 121),Z883,Z883⟩,⟨Z1235,Z3545,Z1235,Z1235⟩,(R u100 Z1752 100),(R (R (R Z2408 u15 15) u39 39) u45 45)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p284774 ok284774)
