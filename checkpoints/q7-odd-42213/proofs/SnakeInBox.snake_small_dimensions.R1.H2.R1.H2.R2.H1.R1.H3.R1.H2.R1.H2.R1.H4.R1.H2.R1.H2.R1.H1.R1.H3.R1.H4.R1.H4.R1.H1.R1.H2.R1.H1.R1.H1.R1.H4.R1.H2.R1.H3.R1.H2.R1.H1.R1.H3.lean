import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2755137 : Store4 := (node (node (node (node (node (lf 155655) (lf 3355754518) (lf 55531981545509) (lf 123159530176596)) (node (lf 1543675923) (lf 6912794631) (lf 140203773452463) (lf 1543675923)) (node (lf 6509830161) (lf 7583965261) (lf 17249050865) (lf 6509830161)) (node (lf 3288703013) (lf 53332555767885) (lf 3342703) (lf 3288703013))) (node (node (lf 9463472261) (lf 68723570810925) (lf 130857454854342) (lf 15772418144)) (node (lf 5704687637) (lf 5369266184) (lf 9445818464107210014928) (lf 5704687637)) (node (lf 55528894308389) (lf 1080978823360118928) (lf 3309861) (lf 55528894308389)) (node (lf 7449485359) (lf 1135030266232520908) (lf 139647641436176) (lf 7449485359))) (node (node (lf 1122313) (lf 2089151) (lf 62129722662957) (lf 139654083887216)) (node (lf 2214780949) (lf 7315529805) (lf 1876181) (lf 2214780949)) (node (lf 6912532487) (lf 52232641470535) (lf 3277119) (lf 6912532487)) (node (lf 62125695688721) (lf 123710025162959) (lf 17046986878) (lf 62125695688721))) (node (node (lf 1216014783430647814) (lf 6778626117) (lf 1957999) (lf 1216014783430647814)) (node (lf 4093911061) (lf 6375989319) (lf 69827243663455) (lf 4093911061)) (node (lf 128105521160359) (lf 15034163412) (lf 3277139) (lf 128105521160359)) (node (lf 434227) (lf 53332622934096) (lf 125356405981236) (lf 434227)))) (node (node (node (lf 1335431) (lf 4228358203) (lf 55531914428452) (lf 131955623329876)) (node (lf 10403094675) (lf 127008023109831) (lf 1974385) (lf 10403094675)) (node (lf 1843361) (lf 6510223377) (lf 3162371) (lf 1843361)) (node (lf 3020201997) (lf 6510321741) (lf 10939924496) (lf 3020201997))) (node (node (lf 1543577607) (lf 16980091067) (lf 130857387475110) (lf 126459138850916)) (node (lf 117110136283283) (lf 1695949) (lf 9445818464106941382832) (lf 117110136283283)) (node (lf 88253503491431971867082756) (lf 6107619411) (lf 3309863) (lf 88253503491431971867082756)) (node (lf 4228243471) (lf 69825498701915) (lf 14227767331) (lf 4228243471))) (node (node (lf 2751537159) (lf 12819243169) (lf 68726792429613) (lf 2751537159)) (node (lf 17593662603272) (lf 3984911095072614285324) (lf 8389615707) (lf 17593662603272)) (node (lf 1384489) (lf 51682885648406) (lf 3293509) (lf 1384489)) (node (lf 11216124826914795126800) (lf 15101321423) (lf 117659019165736) (lf 11216124826914795126800))) (node (node (lf 13892968591) (lf 6778560517) (lf 69826572574799) (lf 13892968591)) (node (lf 6241296397) (lf 7449731087) (lf 69827176415294) (lf 6241296397)) (node (lf 6789194545579406164104) (lf 6376087635) (lf 3318163) (lf 6789194545579406164104)) (node (lf 417811) (lf 123709890961617) (lf 138550545711156) (lf 417811)))) (node (node (node (lf 873787397950718084) (lf 4228341787) (lf 61029808365607) (lf 125358687682646)) (node (lf 5704425491) (lf 1035945575395639430) (lf 62129789829200) (lf 5704425491)) (node (lf 417827) (lf 132506252353743) (lf 3252619) (lf 417827)) (node (lf 15906250925) (lf 8389369941) (lf 116557896908816) (lf 15906250925))) (node (node (lf 4764917767) (lf 1564735) (lf 132506789388457) (lf 139653278580836)) (node (lf 5838659603) (lf 1794255) (lf 1007667) (lf 5838659603)) (node (lf 99517145063557) (lf 1744981) (lf 3260715) (lf 99517145063557)) (node (lf 16040468655) (lf 69825364451415) (lf 15033720928) (lf 16040468655))) (node (node (lf 2751537157) (lf 1153025970829459616) (lf 13429788191944442740780) (lf 2751537157)) (node (lf 2147647496) (lf 14027432077) (lf 2072701) (lf 2147647496)) (node (lf 26940786647049) (lf 119311441649815) (lf 3162443) (lf 26940786647049)) (node (lf 16174686383) (lf 17114587355) (lf 15771959336) (lf 16174686383))) (node (node (lf 2951623176328392572936) (lf 117111747289221) (lf 13503521126143398363182) (lf 2951623176328392572936)) (node (lf 12819062935) (lf 16040730831) (lf 140754602934462) (lf 12819062935)) (node (lf 483373) (lf 122060556427418) (lf 3195245) (lf 483373)) (node (lf 32988906012692) (lf 8302034753247350751392) (lf 15033983072) (lf 32988906012692)))) (node (node (node (lf 4630585349) (lf 4094124085) (lf 60480052543526) (lf 138552827412566)) (node (lf 434197) (lf 5436383241) (lf 132507057856721) (lf 434197)) (node (lf 1351717) (lf 132505178579089) (lf 3350935) (lf 1351717)) (node (lf 8707709976289488437388) (lf 123709890928845) (lf 126453501706256) (lf 8707709976289488437388))) (node (node (lf 13355835527) (lf 1564859) (lf 1958123) (lf 16108052592)) (node (lf 5838659603) (lf 1053962173398220994) (lf 67076786634802) (lf 5838659603)) (node (lf 2751782919) (lf 46734747664404) (lf 3211569) (lf 2751782919)) (node (lf 8781505959783715618958) (lf 12913288357382577635406) (lf 1925283) (lf 8781505959783715618958))) (node (node (lf 335881) (lf 1614019) (lf 139104396091565) (lf 335881)) (node (lf 14698373275) (lf 1695823) (lf 68727664771132) (lf 14698373275)) (node (lf 26391030824968) (lf 118761685827734) (lf 3342667) (lf 26391030824968)) (node (lf 11879653521) (lf 17114587343) (lf 13087703092) (lf 11879653521))) (node (node (lf 7674638256168252850316) (lf 5839118407) (lf 132507192058031) (lf 7674638256168252850316)) (node (lf 999903581619536014) (lf 6510223439) (lf 141304358904033) (lf 999903581619536014)) (node (lf 1925295) (lf 6510321755) (lf 3211631) (lf 1925295)) (node (lf 4228276247) (lf 9445746396616225063072) (lf 16107724912) (lf 4228276247))))) (node (node (node (node (lf 1161947396767268868) (lf 4161060886) (lf 59930162274341) (lf 125358553464916)) (node (lf 5570207763) (lf 56630687948871) (lf 8855513644349823500462) (lf 5570207763)) (node (lf 6509830161) (lf 62128917192781) (lf 17249050849) (lf 6509830161)) (node (lf 4094042157) (lf 68725987057749) (lf 3252619) (lf 4094042157))) (node (node (lf 13221568645) (lf 8389107765) (lf 130857454854310) (lf 131956428636256)) (node (lf 3556941829) (lf 647245) (lf 9445818464107210014896) (lf 3556941829)) (node (lf 55528088969221) (lf 5839167571) (lf 3162407) (lf 55528088969221)) (node (lf 4228243495) (lf 1135028616763703500) (lf 11275624488) (lf 4228243495))) (node (node (lf 1140924423) (lf 17114325167) (lf 68727060930637) (lf 139654889193596)) (node (lf 1543675913) (lf 6241755205) (lf 1876149) (lf 1543675913)) (node (lf 88859811084653856798556166) (lf 52232641470487) (lf 3350935) (lf 88859811084653856798556166)) (node (lf 26941055115281) (lf 140202833862871) (lf 98967321215016) (lf 26941055115281))) (node (node (lf 9731956871) (lf 5167947781) (lf 69826572574823) (lf 9731956871)) (node (lf 6241394709) (lf 7449731143) (lf 69826438225983) (lf 6241394709)) (node (lf 101716168319113) (lf 1794139) (lf 3211615) (lf 101716168319113)) (node (lf 3959857203) (lf 53332622934048) (lf 126455917625396) (lf 3959857203)))) (node (node (node (lf 1597575) (lf 4094124083) (lf 59380406452260) (lf 138552693194836)) (node (lf 1220629) (lf 127008023044231) (lf 62129856946257) (lf 1220629)) (node (lf 15100813457) (lf 7583965201) (lf 3187075) (lf 15100813457)) (node (lf 7315234853) (lf 8389402717) (lf 92368640737296) (lf 7315234853))) (node (node (lf 2617319431) (lf 12685058221) (lf 132506789404901) (lf 15772450916)) (node (lf 117110136283269) (lf 1679555) (lf 9445818463007429755056) (lf 117110136283269)) (node (lf 88255274378863047984037892) (lf 5839151123) (lf 3162411) (lf 88255274378863047984037892)) (node (lf 7449600047) (lf 53332690001999) (lf 14228414548) (lf 7449600047))) (node (node (lf 1140924421) (lf 17248542897) (lf 13429788193594314358860) (lf 1140924421)) (node (lf 2147663892) (lf 14027432133) (lf 8389615675) (lf 2147663892)) (node (lf 26940786663461) (lf 47834259308566) (lf 3342661) (lf 26940786663461)) (node (lf 11879702697) (lf 17114603743) (lf 123156577386536) (lf 11879702697))) (node (node (lf 1187857) (lf 55531042086981) (lf 69826572574767) (lf 1187857)) (node (lf 270233571573268492) (lf 4058707078566841466894) (lf 69826371108926) (lf 270233571573268492)) (node (lf 8560081976655523119240) (lf 8255168603) (lf 3228003) (lf 8560081976655523119240)) (node (lf 1482805) (lf 141302345474257) (lf 139650057355316) (lf 1482805)))) (node (node (node (lf 1089541) (lf 4501284810151336230938) (lf 56631493189671) (lf 126458199326806)) (node (lf 3556941843) (lf 5436399685) (lf 62129789829168) (lf 3556941843)) (node (lf 811043) (lf 123709085573265) (lf 3260675) (lf 811043)) (node (lf 12684992653) (lf 8389369933) (lf 117657408552976) (lf 12684992653))) (node (node (lf 4765048839) (lf 8523341883) (lf 128108541542568) (lf 15772467302)) (node (lf 188423) (lf 1925327) (lf 811091) (lf 188423)) (node (lf 1368103) (lf 51132995510293) (lf 3309867) (lf 1368103)) (node (lf 12819226791) (lf 69825364418639) (lf 15301640227) (lf 12819226791))) (node (node (lf 2751602697) (lf 1153025970829394080) (lf 139104396091621) (lf 2751602697)) (node (lf 1269787) (lf 13758931085) (lf 68726792364093) (lf 1269787)) (node (lf 26391030841380) (lf 122060287959238) (lf 3195211) (lf 26391030841380)) (node (lf 11879686313) (lf 140202699579599) (lf 131952670539816) (lf 11879686313))) (node (node (lf 6493974569610265067656) (lf 954875284410613892) (lf 13503584177088541343790) (lf 6493974569610265067656)) (node (lf 12819062927) (lf 16040714439) (lf 1153061708313116862) (lf 12819062927)) (node (lf 385059) (lf 1810525) (lf 3244397) (lf 385059)) (node (lf 29140413874196) (lf 9445746397716005191840) (lf 15302418532) (lf 29140413874196)))) (node (node (node (lf 2483200005) (lf 68723570860085) (lf 56631426072614) (lf 139652339056726)) (node (lf 696341) (lf 5369282628) (lf 132507057660081) (lf 696341)) (node (lf 29140078370853) (lf 132506252353681) (lf 3211535) (lf 29140078370853)) (node (lf 1433647) (lf 139103322218709) (lf 15771762704) (lf 1433647))) (node (node (lf 11208417415) (lf 17114325179) (lf 1941613) (lf 16913358972)) (node (lf 5838659591) (lf 1679437) (lf 2072805) (lf 5838659591)) (node (lf 6912548903) (lf 50583239688212) (lf 3244337) (lf 6912548903)) (node (lf 1450033) (lf 123710025195735) (lf 16107462768) (lf 1450033))) (node (node (lf 92918464454789) (lf 1630403) (lf 139104127590605) (lf 92918464454789)) (node (lf 119859250946194) (lf 5436465223) (lf 68726725247036) (lf 119859250946194)) (node (lf 128104447402149) (lf 122060220711062) (lf 3178833) (lf 128104447402149)) (node (lf 16174686377) (lf 1843297) (lf 116560312827956) (lf 16174686377))) (node (node (lf 7674638256168252850312) (lf 6912860231) (lf 140203907735759) (lf 7674638256168252850312)) (node (lf 1318945) (lf 7583965263) (lf 17249067249) (lf 1318945)) (node (lf 1925307) (lf 68725718605909) (lf 3244399) (lf 1925307)) (node (lf 4228177943) (lf 6913040483) (lf 16913031292) (lf 4228177943))))) (node (node (node (node (lf 1335429) (lf 12416622761) (lf 59380406698052) (lf 126458065109076)) (node (lf 3025491222364862709779) (lf 56630687883271) (lf 9372026984762365821102) (lf 3025491222364862709779)) (node (lf 1319057) (lf 53331750395921) (lf 17248952545) (lf 1319057)) (node (lf 7315267629) (lf 6510321749) (lf 3187075) (lf 7315267629))) (node (node (lf 10000375941) (lf 8389107757) (lf 1071984270166769830) (lf 138553498501216)) (node (lf 5704687637) (lf 745549) (lf 8892402629997261095088) (lf 5704687637)) (node (lf 55528894341157) (lf 6107603027) (lf 3211559) (lf 55528894341157)) (node (lf 3154436111) (lf 1826911) (lf 12080021539) (lf 3154436111))) (node (node (lf 2751537159) (lf 12819341489) (lf 68727060930605) (lf 2751537159)) (node (lf 2214780937) (lf 7315497029) (lf 1745077) (lf 2214780937)) (node (lf 127005338443943) (lf 52232641372183) (lf 3178821) (lf 127005338443943)) (node (lf 62125695672361) (lf 15101321431) (lf 13087604776) (lf 62125695672361))) (node (node (lf 11745239183) (lf 6778691653) (lf 62129856897103) (lf 11745239183)) (node (lf 4093911053) (lf 5302181903) (lf 69827176546398) (lf 4093911053)) (node (lf 128105521225897) (lf 6376104027) (lf 3244383) (lf 128105521225897)) (node (lf 3557187603) (lf 53332622835744) (lf 15772057652) (lf 3557187603)))) (node (node (node (lf 1335443) (lf 8254890043) (lf 1062977070777794724) (lf 139652204838996)) (node (lf 172051) (lf 963883583311200390) (lf 62129856946225) (lf 172051)) (node (lf 303139) (lf 62128917192721) (lf 3195139) (lf 303139)) (node (lf 7315365933) (lf 68725718556749) (lf 98965710602256) (lf 7315365933))) (node (node (lf 4764803079) (lf 16980091061) (lf 128108608659625) (lf 131956697071716)) (node (lf 1237015) (lf 1925325) (lf 1007715) (lf 1237015)) (node (lf 88255274414894044026257412) (lf 6107586579) (lf 3195179) (lf 88255274414894044026257412)) (node (lf 4058562945784431820814) (lf 69825498701911) (lf 14362001443) (lf 4058562945784431820814))) (node (node (lf 2751537157) (lf 855787295642878112) (lf 13429734148748914294828) (lf 2751537157)) (node (lf 1476558856) (lf 14832771277) (lf 8523833435) (lf 1476558856)) (node (lf 22542605918217) (lf 51682885550102) (lf 3211591) (lf 22542605918217)) (node (lf 97318524493969) (lf 140202699612375) (lf 125355600674856) (lf 97318524493969))) (node (node (lf 26940249612297) (lf 55531042021381) (lf 69826438291535) (lf 26940249612297)) (node (lf 10805797015) (lf 14027448519) (lf 140754603065566) (lf 10805797015)) (node (lf 8560118009301034123400) (lf 4501428942933745877018) (lf 3309923) (lf 8560118009301034123400)) (node (lf 33538661720085) (lf 123709890896033) (lf 14228676692) (lf 33538661720085)))) (node (node (node (lf 1409359877) (lf 12819325083) (lf 61029808136231) (lf 15772336214)) (node (lf 46732801122323) (lf 4765294601) (lf 62129789599792) (lf 46732801122323)) (node (lf 1351843) (lf 132506252353741) (lf 3293443) (lf 1351843)) (node (lf 15906349229) (lf 123709890978005) (lf 123154966773776) (lf 15906349229))) (node (node (lf 13355786375) (lf 8523341871) (lf 131957033566376) (lf 131956831289446)) (node (lf 5838659591) (lf 1794243) (lf 811059) (lf 5838659591)) (node (lf 3154452519) (lf 50583239802948) (lf 3326251) (lf 3154452519)) (node (lf 16040452263) (lf 12913153249393756520526) (lf 15302156388) (lf 16040452263))) (node (node (lf 139273) (lf 1153025970560958624) (lf 132507057823917) (lf 139273)) (node (lf 6107389979) (lf 14832738445) (lf 68727664902236) (lf 6107389979)) (node (lf 22542538801160) (lf 999917878962077846) (lf 3244363) (lf 22542538801160)) (node (lf 11879686289) (lf 14967038159) (lf 138549740404776) (lf 11879686289))) (node (node (lf 7674566190327676371080) (lf 1026932878448541828) (lf 13503584176538181550126) (lf 7674566190327676371080)) (node (lf 999887088542466190) (lf 13893165199) (lf 140203706269886) (lf 999887088542466190)) (node (lf 1342104577880981538) (lf 53332555817045) (lf 3309933) (lf 1342104577880981538)) (node (lf 32988905898004) (lf 9445746397716005126304) (lf 15436636262) (lf 32988905898004)))) (node (node (node (lf 4630683653) (lf 8389107771) (lf 60480052314150) (lf 125359358771296)) (node (lf 3556941829) (lf 4698177544) (lf 141303419314385) (lf 3556941829)) (node (lf 55528357437477) (lf 1080987069898670284) (lf 3178789) (lf 55528357437477)) (node (lf 3288719399) (lf 139103322218701) (lf 131951059927056) (lf 3288719399))) (node (node (lf 13355901063) (lf 1564847) (lf 68727060930661) (lf 17047576702)) (node (lf 14429642899) (lf 5436448837) (lf 2072789) (lf 14429642899)) (node (lf 56627600613383) (lf 990910679573102740) (lf 3326257) (lf 56627600613383)) (node (lf 26941189333009) (lf 140202833862875) (lf 16912449571) (lf 26941189333009))) (node (node (lf 79174032212100) (lf 1613893) (lf 139104127590573) (lf 79174032212100)) (node (lf 4093911067) (lf 6376005711) (lf 1153060608667254972) (lf 4093911067)) (node (lf 101716705222823) (lf 123709622509781) (lf 3211601) (lf 101716705222823)) (node (lf 132503030800529) (lf 53332690051153) (lf 117659824472116) (lf 132503030800529))) (node (node (lf 7674638256168252833928) (lf 6912925767) (lf 140203907735727) (lf 7674638256168252833928)) (node (lf 270353) (lf 62128917192783) (lf 17249067233) (lf 270353)) (node (lf 1053944579064430754) (lf 6241869909) (lf 3285391) (lf 1053944579064430754)) (node (lf 4161159206) (lf 1594330349893869602) (lf 17047249022) (lf 4161159206))))) (node (node (node (node (lf 1597573) (lf 12416614568) (lf 59380406698020) (lf 15772319828)) (node (lf 10134659219) (lf 12027736550504854511622) (lf 9372022478413690945710) (lf 10134659219)) (node (lf 15100813457) (lf 7584096337) (lf 1157564759124345056) (lf 15100813457)) (node (lf 4094009381) (lf 68725987057741) (lf 3219847) (lf 4094009381))) (node (node (lf 13221601413) (lf 12685107381) (lf 127558852591782) (lf 139653010145376)) (node (lf 46732801122309) (lf 181425459019852) (lf 9445818464107209818288) (lf 46732801122309)) (node (lf 55528894275589) (lf 5704933395) (lf 3227943) (lf 55528894275589)) (node (lf 7449468967) (lf 53332690034775) (lf 12080930868) (lf 7449468967))) (node (node (lf 73735) (lf 12819308721) (lf 68726792429645) (lf 73735)) (node (lf 2214764553) (lf 7315628109) (lf 8523849851) (lf 2214764553)) (node (lf 783718705347707014) (lf 51682885648454) (lf 3227973) (lf 783718705347707014)) (node (lf 11215841098488869093392) (lf 140202833862863) (lf 116559507521576) (lf 11215841098488869093392))) (node (node (lf 13892722831) (lf 5704818693) (lf 62129856897071) (lf 13892722831)) (node (lf 6241624097) (lf 7449862223) (lf 69827176546366) (lf 6241624097)) (node (lf 128105521160329) (lf 6241869907) (lf 3293535) (lf 128105521160329)) (node (lf 483379) (lf 53332488618016) (lf 131953475846196) (lf 483379)))) (node (node (node (lf 1597587) (lf 4228341811) (lf 1892455) (lf 123159664394326)) (node (lf 3556941843) (lf 1035941177349128326) (lf 62129722499121) (lf 3556941843)) (node (lf 319523) (lf 101553901350691461298487312) (lf 3227907) (lf 319523)) (node (lf 11879686285) (lf 6241820749) (lf 13087408144) (lf 11879686285))) (node (node (lf 2617434119) (lf 16980091053) (lf 132506789404841) (lf 138553766936676)) (node (lf 188435) (lf 1695939) (lf 1007699) (lf 188435)) (node (lf 125905692598437) (lf 12470404365078758055954) (lf 3244331) (lf 125905692598437)) (node (lf 11879702695) (lf 69825498701903) (lf 14362632278) (lf 11879702695))) (node (node (lf 73733) (lf 1153025970829459632) (lf 13429788193594314162220) (lf 73733)) (node (lf 2147663880) (lf 15906513101) (lf 8523833403) (lf 2147663880)) (node (lf 26940786663433) (lf 122610110881991) (lf 3342663) (lf 26940786663433)) (node (lf 11879702673) (lf 14967070935) (lf 126455112319016) (lf 11879702673))) (node (node (lf 44533509529617) (lf 11953940565911115702276) (lf 69826438291503) (lf 44533509529617)) (node (lf 14966595727) (lf 14966989007) (lf 140754603065534) (lf 14966595727)) (node (lf 8560118009301034107016) (lf 14967087323) (lf 3178861) (lf 8560118009301034107016)) (node (lf 32988906012708) (lf 9445746397716005191888) (lf 14362894422) (lf 32988906012708)))) (node (node (node (lf 2483101701) (lf 1548349) (lf 60480052543558) (lf 131955757547606)) (node (lf 172037) (lf 5436399625) (lf 62129655382064) (lf 172037)) (node (lf 1368227) (lf 123709085556881) (lf 3326211) (lf 1368227)) (node (lf 15906218125) (lf 139103322218715) (lf 125353990062096) (lf 15906218125))) (node (node (lf 11208351879) (lf 1432213954964701230) (lf 1941739) (lf 138553901154406)) (node (lf 712727) (lf 1925339) (lf 679987) (lf 712727)) (node (lf 56628003282983) (lf 50583239802900) (lf 3178801) (lf 56628003282983)) (node (lf 16040583343) (lf 12913288357932669026382) (lf 15436374118) (lf 16040583343))) (node (node (lf 2751602697) (lf 1153024871049330848) (lf 139104396091597) (lf 2751602697)) (node (lf 14698111123) (lf 15906480269) (lf 68727664902204) (lf 14698111123)) (node (lf 26391030841352) (lf 122060287959190) (lf 3293515) (lf 26391030841352)) (node (lf 16174686381) (lf 17114587351) (lf 139649252048936) (lf 16174686381))) (node (node (lf 7674638247921714299016) (lf 1630279) (lf 140203907735783) (lf 7674638247921714299016)) (node (lf 999903581619568782) (lf 1712209) (lf 17249067261) (lf 999903581619568782)) (node (lf 1925293) (lf 68725987057755) (lf 3342701) (lf 1925293)) (node (lf 846777897163456660) (lf 9445746397715736690848) (lf 1925315) (lf 846777897163456660)))) (node (node (node (lf 4630814725) (lf 4094074925) (lf 131407277777095) (lf 126458870415456)) (node (lf 5704425477) (lf 5369282568) (lf 141303419314353) (lf 5704425477)) (node (lf 29139809902597) (lf 1008921229322190992) (lf 3227941) (lf 29139809902597)) (node (lf 4228259887) (lf 139103053717709) (lf 138548129792016) (lf 4228259887))) (node (node (lf 13356032135) (lf 17114325167) (lf 62129722662989) (lf 138554572243056)) (node (lf 14429642887) (lf 6241787981) (lf 2072757) (lf 14429642887)) (node (lf 6912598055) (lf 1761367) (lf 3244351) (lf 6912598055)) (node (lf 62125695688745) (lf 15101321435) (lf 16912769148) (lf 62125695688745))) (node (node (lf 112161729912964) (lf 5704884293) (lf 8855504637150434525356) (lf 112161729912964)) (node (lf 4093861909) (lf 7449747535) (lf 2089087) (lf 4093861909)) (node (lf 128104984289447) (lf 14564376788) (lf 3227987) (lf 128104984289447)) (node (lf 16174686353) (lf 53332690051105) (lf 123157382692916) (lf 16174686353))) (node (node (lf 1204243) (lf 5839052807) (lf 140203773452495) (lf 1204243)) (node (lf 794657) (lf 6510223437) (lf 141304224686305) (lf 794657)) (node (lf 1417261) (lf 8389369947) (lf 3309935) (lf 1417261)) (node (lf 4161159190) (lf 1876069) (lf 117661971955796) (lf 4161159190))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1a322c27d068d 0x13a2323c2830756 0xc8c1a44649898e 0x135425783348c97) (w 0x8ec11f817c8c9b 0x8fe25784e88477 0x784327c0a103e1 0x194e1e983528ca3)) (q (w 0x195620d84b50401 0x7f232bc27d0699 0x4ac0ba8235026a 0x142c288851d0a5e) (w 0x196600185090a1e 0xae232dc4b103fd 0xd2232ec3c9077e 0x7840ff465f896e))) (q (q (w 0x198e19183368cc3 0x7c2332c4c709b1 0x114c2f046678132 0x1892229c5e70bd2) (w 0x8f40be46698212 0xfec20b42398472 0x19b62c385528cd7 0x1022337c24109e1)) (q (w 0x131c27246718966 0x19d60f081f28ce7 0x139233bc3c506ad 0x19ee1a38679895e) (w 0x139a33ec3850675 0x74c0be467f898e 0x5c00a86748d03 0x6a40d281fc8d07)))) (q (q (q (w 0x12fc25e85da834b 0x14cc2b485568353 0x19ea342c175054e 0x14d2172c2e505d2) (w 0xce2174c1750a32 0x10ec26e45358646 0x1a1e26684e88cf7 0xce2344c39d07dd)) (q (w 0x14cc0ba468b896e 0x1a3623184ea8a67 0x1a3e1fd8463082d 0x1a461c5822309b1) (w 0x1a4e153866d0af1 0x160c287469588e2 0x1a66001852f0d2f 0xa9c00186970aa9))) (q (q (w 0x1a6e0f081ee8d2f 0x7f234ec4ad080d 0x146428b469f83c2 0x146625984048a2f) (w 0x4840a946a1866a 0x1a9619183468d47 0xf9a353c4c709a9 0x2dc1a646a9860e)) (q (w 0x1ab613283348d57 0xa357c2f707cd 0xcda287c5110a1e 0xa72288c1f3096e) (w 0x9942f046b180b2 0x1ad616284d48d67 0x1234126823109cd 0xc1c14f46b78376))))) (q (q (q (q (w 0x28433a46b980b2 0x1a6634c81748d77 0x7f2297c52f02e9 0x12bc26a46bd896a) (w 0x12b420246bf866e 0x15562aa82a68d83 0x1362361c22702f9 0x1b1e19a86c5895e)) (q (w 0x7ca364c2650535 0x2840f946cb8d16 0x16402a858a8d9b 0x1b4625884e88d9f) (w 0xa369c3810669 0xcda284c50b0a12 0xe141f1450b870a 0x1b5e07f83e28dab))) (q (q (w 0x33a36cc0530b25 0x41412646db8166 0x1b7e02780d08dbb 0x802370c1e10401) (w 0x1352371c34b096e 0x27406846e5887a 0x1ba609081548dcf 0x1362375c3a506ad)) (q (w 0x1bbe0f886ed8962 0x198a378c0590dd1 0xc72379c0a5070a 0xb4603d807305a2) (w 0x3d237ac2230c9d 0xdcc26a40898112 0x111411084d68def 0xa9c33685628df3)))) (q (q (q (w 0x1b0a1dcc3b90cdb 0xbb41f846c38456 0x1bf61c884d88df7 0x12d420346ff8446) (w 0xb3c251470183e6 0x1640ab47038952 0x1c1e25984168e0b 0x73c36147098696)) (q (w 0x8ea385c25504a2 0x1c36128825703aa 0x1ea387c30b053d 0x118c272471180ca) (w 0x1c561c883368e27 0xd4a38bc48102f9 0xeec1a947198782 0x8b431d86c28e37))) (q (q (w 0x1c7e1e584f08e3b 0x1bf2390c3fb0831 0x4640fb46fd898e 0x11b423786848e47) (w 0x1c9e259841a8e4b 0x19762ec85e50cb9 0x94412b81d70471 0x1cae1e283f68e53)) (q (w 0x1cb618883c107ed 0x10a2397c43d09ad 0xbdc1fc473184ee 0x1cd621e840a8e67) (w 0x95239bc30b0541 0x8ac3618239035e 0x95c0ea8238835f 0x1940dc473984a2)))))) (q (q (q (q (q (w 0x1b0c0d78239039e 0x106a0d7c7390456 0xd2a39dc3fb04fa 0xd741ab473d8e4e) (w 0x1c8e04587228e7f 0x1c9e13e8727068d 0x6ce0d9803b028d 0x1d0630484630c09)) (q (w 0x19ca3a1c277053d 0xb5c02f474588c6 0x145e28b80028e8f 0x124a3a4c30b092d) (w 0xfec20d474b88c6 0x42411c82548e9b 0x8bc114817c8e9f 0x1d4e11884f08ea3))) (q (q (w 0x1d5611581d704ad 0x6ca3abc2650c5d 0x10e424341b3822e 0x120e21c8482890f) (w 0xa32147c25b051d 0x964139428d84b6 0x96612c827484e7 0xa420a3c117028d)) (q (w 0x10e4242427584b6 0x117e21b845e8523 0x4a20a1c10f0285 0x4340954129821a) (w 0x4b6086812c8257 0xb92242c1050e71 0x4140d742e58766 0x19660868658835f)))) (q (q (q (w 0xa28ac5150005 0x144c001450d8a1a 0x144e29581748007 0x5d2295c52d02e9) (w 0x154415341758a62 0x14c62a982a68a5b 0xa9a2a8c557054d 0x157c19742a78ab2)) (q (w 0xcbe2b0832e8aa7 0xff22abc56b07f9 0x161429143fd8ada 0x144e2c285128a47) (w 0x15c2296c5850a59 0x161c28645598b0e 0x14ae2c3852a8a1b 0x147a298c5870a61))) (q (q (w 0x160c293451f8b06 0x151e2c185468a4f 0x155a2a9c5830aa5 0x15f400145578b06) (w 0x5d62be81748007 0x159a2a4c5690a91 0x15a428a455f8ad2 0x15462b485508a2b)) (q (w 0x4229ec5430a79 0xabc00845438bee 0x96e12d8010855f 0x42155c2ab0021) (w 0x171400842b5856a 0x159e2f980108ac3 0x422b4c5ed0021 0x17f4008456b8bf6))))) (q (q (q (q (w 0x15c62fc80108adb 0x422bec5ef0021 0x17c400845838bea 0x161e2ec80108b0b) (w 0xae2008c58f0021 0x1c15c400f801e 0x2e00582b8800f 0xff215cc5b90a85)) (q (w 0x44c2ab43fd8226 0x155e2d185608a87 0x15a22b0c5b50acd 0x16fc2b545678b56) (w 0x15ae2e0856c8ad3 0x15f22b6c5bb0ae1 0x16dc2c145718b5e 0x160e2d885848afb))) (q (q (w 0x422c2c5a70b0d 0x48438040118b12 0x1626090840a8b0f 0x163e0f281e30d31) (w 0x1a122e2c1e103e1 0x101c2048185058a 0x17b613e85e28bb3 0xd34195827f0a1d)) (q (w 0x118c2f145ef8692 0x99431845f18bce 0x17d618883ee8be7 0x7ba2fbc3d70cdd) (w 0x12b426a45f98242 0xc9434b45fb880e 0x26c19d45fd864e 0x1c0618382a08d33)))) (q (q (q (w 0xf9a39cc09b01a1 0x46420447598606 0x22c25981f70eb7 0x17f23aec33b066a) (w 0x1a2c0f8475f808a 0x7540e7817c8d17 0x1d86057850e83ab 0x1a1a3b1c05901a1)) (q (w 0xc0c15346878752 0x13341b6476585fa 0x1da604b80d08ecf 0x1a5a3b5c13b0e41) (w 0x4340a94697815e 0x26c19b476d821e 0x1dc608285968edf 0x34419b804d0ebd))) (q (q (w 0xf9a3afc3850136 0x3040ff4773870a 0x1dde05985168eeb 0x344067809f0122) (w 0x2bc04880ca8ef3 0x13402285168ef7 0x7fa3bcc77b0ef2 0x1dfe057877d83d2)) (q (w 0xf8a3c0c3750669 0x1e161ba87838752 0x1d623c3c4b703fd 0x13dc2fb47598702) (w 0x1e0e1bc87828f13 0x1e2e057808d0195 0x13ca3c6c13b0835 0x5623c7c3a50482))))))) (q (q (q (q (q (q (w 0x23428a479180b2 0x1d7c17e83e68f27 0x125a3cac759070a 0xc1c15081590806) (w 0x12c40fe479780b2 0x1e6e13282a08f33 0x4e4100479d80b2 0x1e8612082528f3f)) (q (w 0x43408984070b65 0x1d8605987608f47 0x1dda3d2c059019d 0x3443c580cf012e) (w 0x1e9e21e84048eef 0x1cba3d4c38307cd 0xba43b247ab898e 0x13541f384c9041a))) (q (q (w 0xe0c2fd420d89b6 0x4342d985bd087a 0x8323d6c0ff0f2a 0x16a421e80ff0716) (w 0x6fc3d6860b0c06 0x1502106c4bf038a 0x1eb6104823702ea 0x83407f876d0f29)) (q (w 0x1ebe1c584d48f2b 0x8343ca87970c05 0x1e561188252841b 0x12e2106c4c50419) (w 0x132c26c479783ce 0x68427347b1843a 0x118425347b3833e 0xbc0aa47b589ce)))) (q (q (q (w 0x1ce23dbc045019e 0x156429c47b980a6 0x61416081c9089e 0x14b42b7844e8ab3) (w 0x1eca3dec1850f77 0x1e660cf819d0f32 0x5541fd8033050d 0x7240b881810bb2)) (q (w 0x14c429c854d0f32 0x1e820b8c2e10752 0x144c29b45d989f6 0x14b42ad47a18392) (w 0x79c11981fc8ab7 0x33c0a782008f7f 0x1f0e00e80d08f83 0x5c428b82690d61))) (q (q (w 0x33c04080b3054e 0xea416e805901a2 0x5c62de830905fe 0x190c2dec4fb0cdd) (w 0xe9425f863f02e2 0x83407f83e707c6 0x72429e82a682e3 0x13543d98183088e)) (q (w 0x131c33283a9075e 0x67c0ce82028f8b 0x1f260cf81fc8f8f 0x43e087810d02a9) (w 0xf9c10683090f89 0x1f2e0c184da8f8b 0x9ac35047cd8892 0x16408747cf888e))))) (q (q (q (q (w 0x1f343d887a0821f 0x153c14386b08f9b 0x100c059876b0a2e 0x33c0aa80af0246) (w 0xee426484d500b2 0x4142ec454f85ba 0x153e2a783e68fa3 0x111c15e86c109a9)) (q (w 0x6840ce854e8fa7 0x3fc1f387d30f9a 0xf9c3e28309021e 0x1b5c0b8820d01fe) (w 0x5c6018841a821f 0x79c28680b30f81 0x106e0e487a10a72 0x153e026809f01a1))) (q (q (w 0x17f23e2c3fb080d 0x9ae19b833b04d6 0x1f3617082e7082d 0x5c23e1c04d0f85) (w 0x15642034171805e 0x1f043e38151096a 0xf5c32147d5819e 0x5cc2ac87a28faf)) (q (w 0x1f6623b84a882e7 0x5523edc3fb0809 0xbe42aa47dd80b2 0xb0c163840a8fbf) (w 0x1554046850e8fc3 0x1c607480708fc7 0x14e405980af0a19 0x54409181c9019e)))) (q (q (q (w 0x1f02074c10d0302 0x102c25a87c30d2e 0x1f843de87a3080e 0x18403846978f6e) (w 0x2cc057850d0a36 0x48c07480cf01a2 0xebc34b810d02a2 0x1861ef83dd06ca)) (q (w 0x11c2038c1fb02a9 0x143c272857b05be 0x1edc05784ad0f86 0x1f543e284070816) (w 0x1e642ac817301d2 0x18407f83e50612 0x186087820d0f32 0x1902074c4cf09d1))) (q (q (w 0xee20a8c4f70a02 0x13ec321417386ca 0x10120a8c1510c7e 0xe24153451b858e) (w 0x2bc059851706f2 0x11dc2794379819e 0x18fc32186370fae 0x13cc230876a8ab3)) (q (w 0x190c3eb82410ab2 0x182a2acc151097e 0x1842ac4697898a 0x1343b44061841a) (w 0x1e8e02c829e8ab3 0xebc1f282df09c9 0x11240c184d68f7b 0x1b0636084d68f83)))))) (q (q (q (q (q (w 0xa823eac2f9053d 0x1a743e047e18612 0xe2c03047c18892 0x1343bb4061821e) (w 0x1dde02286da821f 0x1841c584bf0c5d 0xa743e1826e8fcb 0xd6c13b805905fe)) (q (w 0x1f9e00d81548f87 0x145428f812d0f6d 0x1f0a3dbc5330a5e 0x1f0e1d2854b8a96) (w 0x1ddc2d9810f0a2d 0xbfc153410f815e 0x2b4087854a8fd3 0xf8c1f387a5074a))) (q (q (w 0x3c0058560821f 0x3fc087454b800e 0x1352087c0610fca 0x1edc18284cb089a) (w 0x6143e547b78392 0x1dc42ec86308f97 0x66c0de87990d86 0x6f631585b50376)) (q (w 0x8e22ecc7cb0f6d 0x1dc420d825302fe 0x18c43c282a7060a 0x18bc11685010cde) (w 0x16d40f581bd0bb2 0xf9c16e83a50c56 0x143429c87790aee 0xf8c3bb85b30ef6)))) (q (q (q (w 0x3fc2a781bb0c5a 0x83403087e5021e 0x48c026815880c3 0x6f60d18704821f) (w 0x1a5a106c14d0401 0x4cc0ab4305897e 0x8b42df871c8837 0xe141c58304845b)) (q (w 0x1a5e1d283548bb3 0x1c7615e82c10d41 0xf8c05682770d2d 0x9941b080cf053a) (w 0xcc42ec83db00b2 0x1dc62bd84708d2f 0x14ca3bcc4cf09cd 0x55c3b687b1026a))) (q (q (w 0x20408e8515060a 0x3440ac8157005e 0x1db40878059019e 0x3fc34b85d900c2) (w 0xaf4160864c860b 0xf8c16e875f0bb3 0x1a5e2d9838307ce 0xe2c1f387c307c5)) (q (w 0x1ddc057801b0a2e 0x2b402c80d102b2 0x12fc31786970f4a 0x15d422646978b66) (w 0x160423845758aa2 0xc1407f86968ebf 0xe0c1f1406180c2 0x1a5e26484d8860b))))) (q (q (q (q (w 0xc42fe83790669 0x99417c82ff053a 0x164067854f0f3a 0x18442d684c50bfe) (w 0x1c00585708063 0xc21bcc615001e 0xcd2018c0ff00c2 0x8ec2784061864a)) (q (w 0x8ec277454f89f6 0xa722d6c4fb03ae 0x414129476d84d2 0x9dc1aa477b83be) (w 0xe823dbc0ad0f0b 0xb741f143a18562 0x1f2e1c583e28f87 0x1f961d783a90aa9))) (q (q (w 0x18323c0c3250f01 0x10f424b47eb87ae 0x1c2c0db86c28fdb 0x6be0828485035e) (w 0x5f60eb81d102f9 0x18f23f7c30907c9 0xa1a3f8c43909da 0x9dc1ad47f38a9a)) (q (w 0x12e23fbc0ad0feb 0x85c36347f983f2 0x10f435046c78eba 0x6bc2cb475d8706) (w 0x2a412d47fb8c56 0x13b40db84828153 0x1543f041b789e2 0x1ff602380ce8fc3)))) (q (q (q (w 0xc943ffc09b0e29 0x98422384049003 0x201628f81289007 0xf9a403c7cd07c9) (w 0x4fc0fe47c38f86 0x202e0a082009013 0x14cc29785150ec2 0xb7c16d8416901b)) (q (w 0x11ca403c807101f 0x8403c48118af2 0xf341a9481380f6 0x205e0c58128902b) (w 0x9b6136809f0675 0xbce20f82f3051d 0x17a20fc1030fdd 0x8603c807b0042))) (q (q (w 0x63c01282d500bd 0x1b1a012c07500f6 0x10f4360405f84ca 0x11dc2d6407584ca) (w 0x1b1e132829c831f 0x13ba3f7c43b0819 0xc1c1f2481989ee 0x207618683e69037)) (q (w 0x119440fc27b082d 0x208e13e829a9043 0x1992412c38b07c1 0xf82413c38b042e) (w 0x99434c4829860e 0x20ae23484e48d33 0x145a416c18b0f75 0xa9c2f780b1016a)))))))) (q (q (q (q (q (q (q (w 0xb94175482f8aaa 0x1022172c46904f2 0x15439b42eb84ca 0x20c61cd84dc8e6f) (w 0xce2419c3910d31 0x99419d45198a32 0xddc1d383e2906b 0xd941b48336906f)) (q (w 0x20ee05b834a9073 0x20f623082310cfd 0x32a39cc0ff0e71 0x3fc1f3483f81fe) (w 0x210e04c80ca9083 0x26c33e484581fe 0x211e23e84f28cfb 0xfc2424c2170ccd))) (q (q (w 0xc6c1fa484b820e 0x1a407c484d89fe 0x214623b84ec909f 0x213a37dc3c10df5) (w 0xf2c27943c98792 0x11ec1ec84f28797 0x26411181f087b3 0x7fc056867688f7)) (q (w 0x214e18983f6909f 0x21561a9803d06ad 0x33a42bc055019d 0x4cc1014859816e) (w 0x21761b986d690b7 0x12aa42fc4630cfd 0x14c068486183b6 0x21961dd837090c7)))) (q (q (q (w 0x219e17782f109e5 0x1252434c12d02b1 0x784333486b8616 0x21be17b83f490db) (w 0x13b2438c1a708e5 0x4241fa48738786 0x21de32f820090eb 0x2c003800f0acd)) (q (w 0x6c414848798c0e 0x1a060e586808363 0xa9a43dc3230695 0x1a1243ec2c706ca) (w 0xf9243fc233046a 0x17da062c29f018a 0x29c28b488189fa 0x21c0444095812a))) (q (q (w 0x2261cb8864810f 0x7fa053c21501b5 0x7c210ac0b70cbe 0x29c07a458f8b1e) (w 0x3d62638690814f 0x136a32fc22109b1 0x1a4611081ef0316 0x2ec10080330695)) (q (w 0x44c08682ea90cb 0xbae33c83488227 0x13ca33cc2c50535 0x1392441c461074a) (w 0xf9a442c4c7075a 0x13142d448878716 0x44e26185b30226 0x342182c0ff0609))))) (q (q (q (q (w 0xc1c41245a981fa 0xb5c0cb845e8b67 0x43408881f285af 0x1c42086c1130b4a) (w 0xbbc1fc4111839a 0x169404c810c8e23 0xbc4243410d8226 0x942089c4a30956)) (q (w 0xe9440d42f1842e 0x16960ef87d0890f 0x1fea3e7c38d0f9d 0x6043e047d18b6a) (w 0xe8615483a08f83 0x1c72172c3b305c9 0xafc3e9471d857e 0x17661c685d88fa7))) (q (q (w 0x19d2172c2fb05c9 0xe0415347fb8242 0x8843d0437586ea 0x1e4a444c10d0436) (w 0x7ca3c9c10d012e 0x4ec100488b824e 0xce404a8374911b 0xd2a04ac10d0d5a)) (q (w 0x9f41bac32b0162 0x4fc104880c911f 0x2246086820103fe 0x7f2449c35f07e5) (w 0x106244ac2090416 0x1af60d0819f0d7a 0x225e1fd827d082d 0x152a44cc0b70199)))) (q (q (q (w 0x12cc19b454b8c56 0x227605883489137 0xede2988563076d 0x12cc130843f0809) (w 0x2a605580a8913f 0x2ae05c81e90401 0x22861c686b50669 0x21da451c1810259)) (q (w 0x4041f348a5816e 0x1d22080c38b0612 0x1cba3a4c639087a 0x186234ec43d0d3a) (w 0x10e438b48a78f96 0x7415047178852 0x9e4417804f019a 0x20be08680b7069a))) (q (q (w 0x1024202818b089d 0x3c008444f8966 0x22a62cd800b000e 0x17f2388c71107e5) (w 0x110c19b833b04ce 0xd6a455c10d09a6 0xda41f048ad8786 0x69c24a48af86ce)) (q (w 0x12bc41548b1833a 0x1c7e120871e9057 0x17ec2c383330b11 0xcba199c121087a) (w 0xfc1aa432f86d2 0xec427245878076 0x196c2734589899a 0xec41d986848bf7)))))) (q (q (q (q (q (w 0x78c327465b821a 0xf9415f83e283c7 0x1c9608687248c9f 0xa284c10d0a11) (w 0x4342864003821a 0x17f608685fc8a1b 0x143a28bc10d0a2d 0x43428a450f821a)) (q (w 0x14ce08685328a2b 0x14ba174c10d05d1 0x434289452f821a 0x14ae086852a8a27) (w 0x17ba0bac10d02e9 0x43413545ef821a 0x1a16086868484d7 0x1f8a3d0c10d0f41))) (q (q (w 0x4343d647e3821a 0x1d8608687608f5b 0x21fa406c10d1019 0x4342c7487f821a) (w 0x14542948142821b 0x22ce28a85328b1f 0x22d630881210b91 0x4ac290c5150a41)) (q (w 0x22e61838494916f 0x3c003800b0b05 0x145c15348bb8c42 0x80425a8418917b) (w 0x1a7a460c13b117f 0x7ca461c13f046a 0x6c45b48c58242 0x94a45bc1ef03e2)))) (q (q (q (w 0x1a7a0cac1950322 0x21fc342867f034e 0x88410d838d06f6 0x139416e8490918f) (w 0x9e41a348c988d2 0x4940f748cb8766 0xeac1d38554919b 0xe4405286ee919f)) (q (w 0x234e12f88bc91a3 0x7fa46ac1330e61 0xcea46bc1e1016e 0x236e1b988d9814a) (w 0x2376132843709ba 0x166c0ef83330c71 0x4840dd815900ae 0x92c46e863b0667))) (q (q (w 0x236c1fc48dd848a 0x17440ec81db0642 0xacc156826511ba 0x144246dc24b0492) (w 0x28433148dd8242 0x198c1e183788cc7 0xdcc1d286490c7a 0xc84331c3f907ee)) (q (w 0x237e15b82b3055a 0x15c21c841b0845 0x10ac0ed85d10837 0xab40dd88a911be) (w 0x92411882b70566 0x236c31584bb0c76 0x235438248df8496 0x23562e884390f46))))) (q (q (q (q (w 0x2352470c8d70c29 0x76433181bb05ee 0x18ac25d863b11be 0xadc15982ad11b6) (w 0x198e12582490462 0x19941d4821b0d09 0xe943f882e708d6 0xe0c221844507c2)) (q (w 0x236e099842291ab 0x12ec2a584350d46 0x22e424b88d50c76 0x10e40dd8639060e) (w 0x92c15b82b3055a 0x1e6c2a546a38ba2 0xc2402b84a10856 0x1a8c0ef88a9063e))) (q (q (w 0x92c21b84390ba2 0xadc15682b31176 0x10fc2fe809480af 0x125c021804b05c6) (w 0xc2415086c91172 0x235431d404384ca 0x18ac45c84970976 0x22a431c83090086)) (q (w 0x6ec02b81d903b6 0xab415988bb0496 0x12e3318043856e 0x90431e83ad0c91) (w 0x77c31c40578462 0xc2418380958b36 0xd5c1d283e10cc7 0xe2c0f081ff015a)))) (q (q (q (w 0x22ec118805706f2 0x18ec15b82ad0566 0x12e0258607097a 0x238411881e1109d) (w 0x1a7a025c04b0462 0x18ac21684230266 0x8c421c8497087a 0x1a8e260862a80af)) (q (w 0x6ec02b479b887a 0xacc0ec88a90616 0x76c31c82ad056e 0x213e13288d880af) (w 0x12ec1b986070a96 0x18ec46ac4dd097a 0xadc15982ad00ae 0x15e1258245086e))) (q (q (w 0xadc15982ad11a9 0x2356122824b086e 0x77c215841b1151 0xadc15982ad0376) (w 0xd3c35286148837 0x1a9613b87f1074a 0xe9424586f707e9 0x1a9426386490cfe)) (q (w 0x10a413b829f05ee 0x55c09982310872 0x18ac20d863900b2 0x9240dd80430666) (w 0x15c2e8824b0096 0x1a8a021c8d50c76 0x12e02c81590242 0x562199c42b0845))))))) (q (q (q (q (q (q (w 0x12c303441b8242 0x6ec02b85d10086 0x12e26285e48087 0xfc21040578086) (w 0x2262352c4390846 0xc8c41d46f780b2 0x181c13b828b0c2a 0x2dc1ac83788fe3)) (q (w 0x4cc0af81b30406 0xab421c87f10852 0x1a9411882b70566 0x22c38a863a8367) (w 0x12dc08c81f7097e 0x57c2e881fd02a6 0x1fc62f281bb0266 0x1fc4214828b06bd))) (q (q (w 0x8c421c86a50366 0x21bc14d41b38c0e 0x17c1b983830c42 0x12fc2a5863b04ca) (w 0xab4146834f0986 0xa2e13b82b70566 0xe0c31087330535 0x12fc31d805f06e6)) (q (w 0xadc261854b04ca 0xd3e13b82b3055a 0x10a4352c15f028d 0x1cce0bc8439069e) (w 0x10e4399834f0841 0x181c1258249048e 0xd3e02185e500ae 0x7640ed87491151)))) (q (q (q (w 0xadc15982ad0376 0x10e414584288e67 0xa2c39981468517 0x18ec3038179069e) (w 0x6cc261854b097e 0x914124824b00ae 0xadc02185e5048e 0x7f2021c2b3055a)) (q (w 0x4ec0ab40578276 0x15e0f080568367 0x2072124c4bd0c75 0x23742a5428b8206) (w 0xab426e84bb06e6 0xd3e21b82b70566 0x55c23180530129 0x90431e813b0cfe))) (q (q (w 0x10c31982310376 0x217c31c81db0ba2 0x18f4201874a812b 0x76c120833b0c72) (w 0x2841a785110ba2 0xdcc303854b0bca 0x137425e84bb097e 0x91412584370376)) (q (w 0x18cc15682b3056e 0x25431e42458086 0x10c31982310482 0x332021c2450c76) (w 0x1642e840958142 0x92e05b864a848b 0xe8e15b82ad0745 0x2292325c4450d09))))) (q (q (q (q (w 0x9140d947338276 0xd3a122c5d10376 0x12fc30385e50142 0x80a1a7c4371062) (w 0x85c436474989c6 0x207625f863a8fe3 0x13ba418c0b70cad 0x86c2e2486f8872)) (q (w 0xf941d284f491ab 0x13f445d830d0206 0xacc0ec88a910de 0x76c31c82ad056e) (w 0x21be21c8043048a 0x76445481bb10d5 0x118c15682b70566 0x18f412281db0c72))) (q (q (w 0x9dc212424590de 0x236621c842090df 0x174402a81d90b35 0x174246ec7a3053e) (w 0x236c38248df8e0a 0x166c0ec88e18ba2 0xbdc25086390616 0x18cc21b81bb11ba)) (q (w 0x108413b8439048a 0x128621c82450c66 0xec01b810901f1 0x57c43b8147074a) (w 0x2dc02181790266 0xee07e80ce806f 0xdc21448e380aa 0xde21c82450c66)))) (q (q (q (w 0x237e099815f11bd 0x91431981bb0852 0x237a472c4a10872 0x2dc01d48df8376) (w 0x181c1ae861511cf 0x152c02a86b104ca 0x76c21588a90ba2 0xadc15982ad03be)) (q (w 0x1942474c2450c66 0x1794103860705e2 0x42c21a84c30982 0x18e4185859b03b2) (w 0x2374331862111d2 0x128402188e504ee 0x12ec26083a28087 0x764085843507f2))) (q (q (w 0x10c31c830b0b36 0xbc625088dd05ee 0x994090804b0c0d 0x152c02a86b102b2) (w 0x76c21588a90ba2 0x18cc0dd82f103be 0xacc15b84a1048a 0x1d7a025c277055a)) (q (w 0x1a92178c2e90886 0xde41e284290b0e 0x18cc0bc804b006e 0xadc2508439048a) (w 0xde02182ad0566 0x10a413b866311b9 0x237c12286330872 0xacc15b80371176)))))) (q (q (q (q (q (w 0x237201bc4a1055a 0xab40ec88a90616 0x14ba021c2b70566 0x28406687610432) (w 0x1794328811b023e 0x4d421a86070986 0x1640ac849f0e0a 0x13042e881bb006e)) (q (w 0x12e01b849f086a 0x12c0af87310085 0xdc21c849f0c72 0x108201bc2450c66) (w 0x18e418588dd04ee 0x10e40ec81db1152 0xadc1228633006e 0x6ec47082ad0566))) (q (q (w 0xdc12286330872 0x10e09085e4806f 0x12e2025c0b70dc5 0x1bf411640838106) (w 0xb7445e422d842e 0xade36881fc848b 0x2dc1d1c7871075 0x7b60f6833a893f)) (q (w 0x128621c83c309e9 0xd1a2a5c4c30c55 0x63420345878652 0x10e44394407830e) (w 0xa1405d873c8cc7 0x1cc628f852e8d4b 0xdec26a41298252 0x119c342473d8992)))) (q (q (q (w 0x1e1e26384d688cf 0xc1c13e80c50699 0x21ce1048684818b 0x1a12454c3ad07c1) (w 0xa3a46ec441087e 0x237e07c80398072 0x13ec470c24109dd 0x181a474c43911cb)) (q (w 0x137425e8373109e 0x3fc443484f9092 0xa7a443c2f70c42 0xddc41748eb80aa) (w 0x207401883ad07c2 0x18ac02c82a104c2 0x4d44448248905f 0x78437481ef02b2))) (q (q (w 0x16441785e50242 0x23a431e879d0c0e 0x18ac21785d105ee 0xc7c03586210856) (w 0x128c15684a70566 0x18e421b8439006e 0x20be443881c8493 0x18541e2835d06a9)) (q (w 0xec443c0ad016e 0x9dc315879d0c0e 0x174402c82f70f46 0x10e4253831b0b36) (w 0x10bc1248037086e 0x18e421c84a30856 0x213a124c037086e 0x13c3b0484f886e))))) (q (q (q (q (w 0x10543f2829f1113 0x1a7c33f823f03fe 0x23c40648ed83c2 0x85c0f888cd013a) (w 0x23b4118823304a6 0x200c46184b9020a 0x784427863b098e 0x18ac1fd882f0bca)) (q (w 0x18f418f82f70862 0x128c319862111d2 0x10dc21c84a70566 0x1432417c2ad006e) (w 0x1e8429c82330efe 0x60435e81c9003e 0x55c0aa82a10502 0x174409d80590f46))) (q (q (w 0xab418f806b105e 0x18cc25382f70566 0x18f421b8439006e 0x181a0e4c63911d2) (w 0x18ac01d8265110e 0xa7c13b82a10862 0xc6c2cd805505ee 0x10e401b84a3094e)) (q (w 0x130c219403b886e 0x10e4251803b055b 0x139201dc037086e 0x105425c8003065e) (w 0x33410084c7011e 0x181c25e88870c76 0x9dc1fd826504d2 0xe0f0827d0502)))) (q (q (q (w 0x47c159c7610a5d 0x80435e81c30466 0x4ec0d9805702aa 0xc31584310ba2) (w 0xa8401d85e503c2 0x128c474863d053e 0x166c02a863305ee 0x10dc21c84a70636)) (q (w 0x18e412481c9006e 0xee26286068007 0xbdc2a5829b04ca 0xeb435541c384ee) (w 0x46435d86068393 0x92621b840d0982 0x19d40f881870a5d 0x78402780c30ec2))) (q (q (w 0x8d4119829f063f 0x108c099869f0402 0x10e40e185e503c2 0x129446c827705ee) (w 0x18f421b8439006e 0xeb441841c391d2 0x15541bb83e0865f 0x7a404144338fca)) (q (w 0x9a43b0850f019a 0x1d6c0b740838542 0x10cc0418041052a 0x131c01b828104f6) (w 0x5b20b7c3fb1006 0x1d3414f81330082 0xbdc102854b02de 0x10dc21c8037094a))))))))) (q (q (q (q (q (q (q (q (w 0x70c31988e90c7a 0x5be05780ca82db 0x207a355c2211199 0x8cc35586850e4a) (w 0x12e440188af11da 0x131c46181e107f6 0x30c46a831e8d57 0x23c1108890863f)) (q (w 0x5ac08c867503de 0x13c18f82010266 0x92412e82a10082 0x78446186ab0c56) (w 0x129417b816d0bca 0x18f421b8439006e 0x5b60e1863311d2 0x103431580310085))) (q (q (w 0xa840aa825d0232 0x174409d832f00b2 0x18f40e1863302da 0xdc25282f711d2) (w 0x17a021c4370872 0x3d42f2416d8706 0x140431d88e90c7a 0x70e31c85050c42)) (q (w 0x18ec28280430c41 0x18f2021c6390a02 0x205c20240f581ea 0x20c02782950812) (w 0xa0413d84330a3e 0x20e1fd8803098e 0x1ec03f80630571 0x10cc09881050a1e)))) (q (q (q (w 0x15423681690b36 0x4cc0a08041009e 0x20c3a6829f082e 0xfec4018149006e) (w 0x1a12031c5e5040a 0x12e426c81e7080e 0x11bc2aa855307ba 0x1dfc33f86870c92)) (q (w 0x414413824d0462 0x18c17c83090b36 0x1794102816d065e 0x18ac1fd880301ea) (w 0xdc21784310c66 0x140431d849d098e 0x141431088e90c7a 0x1fe2fe833680c7))) (q (q (w 0xab2041c7bf0f41 0x200c34940f5881e 0x9e4259832908e2 0x6ac05b81c90692) (w 0xc41d688850c92 0x3d4319842b0c56 0x10c03185d10386 0x23a431e85010c76)) (q (w 0xc31c85050c42 0x284132868a8007 0xf141ae83f08087 0x9941bd806080c7) (w 0x4c62ad830e81eb 0x1d320b4c0910199 0xf9a09ec13d050a 0x5b617f82a10586))))) (q (q (q (q (w 0x1f8c0e1c7610195 0x48425d862a8493 0xd3c10b809903ea 0x1344281881d0bca) (w 0x1354073872e855b 0xab431d84c7087a 0xae62e880030c42 0xc7e34282090cfd)) (q (w 0x134c34283250edd 0x130430386fd0412 0x192424b84450886 0x131c272846908d6) (w 0x61c3c8432f8006 0xd3e15f837b0d0a 0xf7626a80e709ad 0x131c272832f0916))) (q (q (w 0xc31082ad0c76 0xcbe15c862b0ba2 0x20e4342821b03c5 0x181c26185e50142) (w 0x1114221846b08d2 0xc24b84950982 0xab437e863a83c7 0x21a224ec6210867)) (q (w 0x147400e80c70142 0x1a1428980611072 0x114063807e894b 0x12940d18157009a) (w 0x824249844509a6 0xed203fc00309c6 0xff42b184b90646 0xd3c2a885310416)))) (q (q (q (w 0x11ac24584d506ca 0x176424e807f0cfe 0x18ac0f182dd098e 0xc31082ad0c76) (w 0x129626086068647 0x18ac2e8832f0646 0x1fc24e43238572 0xb7431082ad0c76)) (q (w 0x125442f8443094a 0xc8c231874b0e26 0x1884156863b098e 0xae431585d10006) (w 0xdec1c6887280ff 0x11a424684d509ae 0xc8e263864909ca 0x1a14197c09b1071))) (q (q (w 0x135231cc2090ab7 0x18e433f848d01ce 0x71419184c70dfa 0x1884156863b037e) (w 0xb843d146398006 0x110c1c684d48d17 0xc8c34586390d27 0x1884156863b098e)) (q (w 0x129400181c5037e 0x4ec20e43238c56 0x18e613e87a2894b 0xc8a355c13b0fb9) (w 0xae62e8807f0572 0x1fc15c848f07b9 0x1884156863b098e 0xcda03fc5d10006)))))) (q (q (q (q (q (w 0xc941b680df81be 0x10cc26982090d0a 0x11a42358649088a 0xab431d84c709ca) (w 0x8241a742b98006 0xc26a84d7092e 0xc8c22182b88647 0x1924272846b08d2)) (q (w 0xc156863b098e 0x134c3d8855a8573 0x1254222846b093a 0xc156863b092e) (w 0x156a191c6210572 0x19fc24e8209037a 0xab431d84450916 0x13520dec0030c42))) (q (q (w 0x131c19181bd0722 0x188415c82ad0c76 0xb742348494837b 0xc8c34981bc8647) (w 0xab431d84c70572 0xa0dec0030c42 0xdfc34242b98f36 0x125c10482bf044a)) (q (w 0x11a415c84d509ae 0x131c32484e508d6 0x174400182ad0c76 0xae431d434f8c0e) (w 0x18840de8607055a 0x89434243dd8ba2 0xd9423582bf043a 0x135426b8493092e)))) (q (q (q (w 0x6f41a7832307ba 0x1884156863b098e 0x1e8a0dec5d10006 0x18e41fe84b90682) (w 0x1a142b1820f076a 0x19941b285510a62 0x110c24781c5037e 0x1234272867f087a)) (q (w 0xab431d84c7037a 0x83e00185d10c42 0x1e2c068804d0a29 0x82429987770f26) (w 0x7140df807f041e 0x18ec0de848d0cfe 0x17440018621055a 0x123424784e50d16))) (q (q (w 0x1884156863b098e 0x1fe2e881bd0006 0x18ec263837f09a9 0xa82107c5d1055a) (w 0xe4c2a8432380b2 0x19241048533041e 0x135446481c5037e 0xab431d84c709ae)) (q (w 0x1a12107c5d10006 0xafc191434f843a 0x83c1b2834f0586 0x1fc46484d509ae) (w 0x131c0de81bf038a 0xc2e882ad0c76 0x20a4001407f8c42 0x83e0d18156837b))))) (q (q (q (q (w 0xc07f83070ee5 0x14bc09c850e855b 0xab6156807e869f 0xab41eec4bd0c0d) (w 0x8cc3bc42ad8c76 0x19fc08287948867 0x78c186848b0b36 0x137c2688507006e)) (q (w 0x85c315848907b6 0x10f41c181bd0cca 0x123418f41e38006 0xea41d781e3037e) (w 0x11141c18665037a 0x181a0dec0030886 0x131c3d781bd0572 0x1fe2e8807f055a))) (q (q (w 0x13ba0dec4fd0cc5 0x198c30a82150462 0x1fc31e843909fa 0x13f427941e38c42) (w 0x13241b284d4855b 0x10e427e84ec8573 0x78c1d2807f0c7a 0xc3607f81e38c42)) (q (w 0xf8c1f283770ec9 0x1276120824e863f 0x179410381e11092 0xdc31d881d09ee) (w 0x145a268c07f0c7a 0x1f2a277c0b1016a 0x78e0f184d1061a 0xe94186c24109e9)))) (q (q (q (w 0x18f421c81e309a3 0x86c26b407f80fe 0x92c30341e38996 0x94a10dc63b097a) (w 0x181c32882170212 0x140c40e84bd0bca 0x92e31d80370462 0x7c41b9821709b9)) (q (w 0x28411f86d1066e 0x12f431e85e50c0e 0x92c2818663103a 0x188421b821b0c2a) (w 0x227c315421b8c76 0x1094292842d0a62 0x1c4c41586330286 0x1fc0a480030872))) (q (q (w 0x18ca125c4af0266 0x92c31e87170cae 0x68c01982770652 0x21dc1a683490266) (w 0x5ec2dc8177016e 0x111443f4177842a 0x199426b838d06f6 0x110c153417b898e)) (q (w 0xcdc26a82e9064a 0x179405088c70442 0x5ec10b824d040a 0xc118807f006e) (w 0x5ee1198235098e 0x131c125c72f0d45 0x81411185e48a0f 0x181c2838217049a))))))) (q (q (q (q (q (q (w 0x8c403f803702f6 0x139423481090006 0x86c0018621098e 0x188411884a10c7a) (w 0x18f20bdc1770c2a 0x188432481bd837a 0x5ec0bb86150436 0x5ee07f881a82ef)) (q (w 0x20620bbc00302ee 0x86e31e82410872 0xa6a250c38b0dad 0xa5429a450784c2) (w 0x2dc04d887b1132 0xdcc41a862a8a6b 0x78442484dd0976 0x10dc281881d0bca))) (q (q (w 0xf74310863b0136 0xe041f344378c76 0x166e3b081fe8ab7 0x5dc1d787e510fe) (w 0x174607f84368b73 0x61c00b85b90435 0x19d40f0883901a2 0x20742f280a10ca2)) (q (w 0x18ec0bb85d10eb2 0x1b8a10dc003086e 0x10de05b802d0056 0xc0c2dcc38907cd) (w 0x174605b88428607 0x86e31d821b07b9 0x5dc15c843d0a95 0x18521eec0030436)))) (q (q (q (w 0x14ac292454b8a6a 0x17942a5803a8c57 0x135415f84908a97 0x1be443f46338886) (w 0xecc1d884e30c66 0xc10d8177098e 0xab431e463991ae 0x10e446b82310c72)) (q (w 0x18543108177074a 0x5e411642ad8a96 0x158c349853082f3 0x8c42738469076a) (w 0xdc1ee8179049a 0x1fc102800302ee 0xa6a01bc21b098e 0x42401b407f85c2))) (q (q (w 0xb7403f40378c42 0xcfc01b803a80ff 0xab431081bd055a 0xee3158142806f) (w 0x5de001824b0435 0x131c01b86ff0bc9 0x88c0bb41798436 0x86c26381790c0e)) (q (w 0xab40de80370bca 0xe2c35440378c42 0x86c01b817781fe 0xc6c25340038006) (w 0x5e62568418806f 0x143a0dec0e30b89 0x504352421b8176 0x68c0d58418845b))))) (q (q (q (q (w 0xab60c684968497 0x12521eec2650ce1 0x56220cc2e705ba 0xa141a54439803e) (w 0x19ca142c4ef0a2e 0xecc1a3854b85c6 0x179613283388ac7 0x135a303c0450199)) (q (w 0x60c24b46158996 0x55445181568c43 0x18e600f81548c57 0x1f9a21cc0190871) (w 0x6c0ac463b802a 0x8cc074463d802a 0x78408d865881d3 0x11dc21046638242))) (q (q (w 0x15441fe46718856 0x1a4e13c827d0d17 0x15521fec3fd0971 0x1892351c38d06f6) (w 0x1c7a352c5df097e 0x143c2b946d189fa 0xa9c16284968ae7 0x87c0fa46ff8eca)) (q (w 0x2e4042411b8236 0xcce23b8332810b 0xff6270846307f9 0x8ea270c0b90ef9) (w 0xc11c423b8006 0x1b0e00186c28473 0x121238bc0030e51 0xc3a744858006)))) (q (q (q (w 0x1ca600187508e3f 0x1a385c0030e15 0xc38640078006 0x75600181d48e1b) (w 0x3a005c0030015 0xc2d6400f8006 0x153e001854e8b5b 0x5f20d7c003035d)) (q (w 0xc0c7417d8006 0xe0018680831f 0xd2a096c18b0259 0x1e5a340c0bb04fe) (w 0x1c2c2474f8996 0x1d6643f83b68ea3 0x95412882270005 0x188a3adc24109fa))) (q (q (w 0x21923b9c4fd09f6 0x8ac11d477983c2 0x1e2e12a82570efb 0x74c361823b04a1) (w 0x1d4211dc78b0396 0x16d23a8c00f0016 0x3c2ab478b8986 0x29c07c4797800e)) (q (w 0x3e625881ee814f 0x177a0f7c0a50bd1 0x3e426c44b18142 0x1e8623084f28f37) (w 0xdb23d7c2310d3d 0x2c3cb436d8992 0x1efe0d181428f2f 0x8e23e5c0ab09c2)))))) (q (q (q (q (q (w 0xc38f41d383a6 0x128a001c22f0452 0x179c2f084530862 0x1f7613388d28947) (w 0x1f9e048809f0a2d 0xfd240bc46b09cd 0x124a40cc4ff0622 0x61c095481d88d6)) (q (w 0xafe15f829a903f 0xfd223cc4790845 0xb0414d4827859e 0x20be3d9881c9053) (w 0x1082325c4430c95 0x163a418c1450522 0x59403d484f9162 0xe743a8416782ce))) (q (q (w 0x11c0664869872e 0x21ee230842490e7 0x22f23f7c25d0fdd 0xdec342488784fe) (w 0x100419c4891871a 0x228e0d187ac8803 0xc541fc48af8402 0x21ee13b887a9187)) (q (w 0x942095c7310255 0x424001825703a6 0x74e08f86628007 0x8e2331c10310c5) (w 0x3ec065486388b2 0x1aec40f8650918f 0x21ee099887a919b 0x119a022c045019d)))) (q (q (q (w 0x1240ab446788ca 0x2160f4808491a7 0x8ea3adc2050eb5 0x4fc35e423b840a) (w 0x600087ca8d7b 0x2342042c32b0109 0x140c00147cb8446 0x1eee17f87ba8007)) (q (w 0x124a468c05501a1 0x47c0f948d9831a 0x23b623084a491d3 0x1d9a0f2c1e503e5) (w 0x14ca3b3c3b10652 0x22f2477c219043e 0x2d41d583a70712 0x2c640d86a90162))) (q (q (w 0x17ec230886f093d 0xe2605b885b016e 0x68c02381870075 0x80444c85c50412) (w 0x2dc0f0867503fe 0x21be195858e90b7 0x6a2478c0ff0bbd 0x524207853510b6)) (q (w 0x21ee43d82ea91e7 0x78433a820d10b5 0x1bdc2e1420d816e 0x103c4798899041a) (w 0xd2411a886e841b 0x85605b821510ee 0x804437c0330699 0x9dc14e48f38176))))) (q (q (q (q (w 0x83604c820c91eb 0xa8414f8261110d 0x17bc1718770910f 0xa722f7c34d05d6) (w 0x2d40224771857a 0xd240d5823e808b 0x8522f7c5ef05d6 0x85605b887710de)) (q (w 0x6a2437c0ff0f49 0xd2247bc535041a 0x23ee1d888f98652 0x1f7a44ec32b1139) (w 0x1f7e32783e50f06 0x1e7a47ec51511dd 0x14541fe479f8176 0x1d7e174875e87fb))) (q (q (w 0x22322fcc1e10bf1 0xbfc283488d83c2 0x23fe19482a68a0f 0x240602c809901a1) (w 0xef4428490381fe 0x48c134840890a3 0xf6612083d88247 0x102609d827d0095)) (q (w 0x127c38482310f41 0xe941a64905816e 0x1ca2482c0b7120a 0x8c444141d183a2) (w 0x241e0d386849107 0x33a484c0970195 0xbfc2dc490b81fe 0x1e40c980208b73)))) (q (q (q (w 0x64e0ca845e8043 0x22920cac1bb0f29 0x243609987498e92 0x13ba487c4631181) (w 0xa0c3354911809a 0x6ac238491388ca 0x14242a244e589ca 0x6f607381bc8a8b)) (q (w 0x86a430c50110c1 0x69c40840b98172 0x86e44b873b0a62 0xa7c14d801904dd) (w 0x1cee13e890484df 0x204600b80190815 0x211248ac09910b5 0x26437b4917815a))) (q (q (w 0x246e08383f49233 0x1db23a5c1810e95 0x7ec20e476d809e 0x138c384491d8e12) (w 0x9f405b849f0cae 0x1b760ec86dc923f 0x1b7e3c986df0a29 0x1d72490c5130a6d)) (q (w 0xe0c26c475d84ca 0x24961ae83529247 0xd3a493c09d0a1d 0xbc2c7434f826a) (w 0xefc1ca83f0805f 0x1c7c113817c9253 0x221a0bec7550e2e 0x23404b829f04f2)))))))) (q (q (q (q (q (q (q (w 0x12ec02a860301a2 0xd8c29a84bd0b22 0x1d0c1aa422785ee 0x17fc02a808901da) (w 0x89c17b84bd0b22 0xfbc1f980fb020e 0x26c468471f872e 0xdc407683570b26)) (q (w 0xfbc08382270e3e 0x3b61cb83f301f6 0x117a113c855051d 0x1fdc14f43718976) (w 0x12f42ff445f819e 0x174407d88928e3f 0xe5c38f84bd0bb6 0x163c3d745d1897e))) (q (q (w 0x124434780af08d6 0x213412982f70c12 0x9dc0ec810b07ea 0x13c1ad85c70b22) (w 0x2b4014805900aa 0x1b44306884301a2 0x137425d843b0c06 0x1a3e25f85db0132)) (q (w 0x4340fa818901d5 0x210c0688029009e 0x85c394819b0132 0x16ac25f85db0d1e) (w 0x11ac231802e81d7 0x1a7c0ff81491116 0x81c30184910efe 0x121425d843b0462)))) (q (q (q (w 0x78410b84dd04a6 0x12fc2ed85ab0b8a 0x176c04c86d10c1a 0x3640ea84bf0c12) (w 0xfd42c882f70636 0x16ac07580fb01fa 0x1744044835d01a6 0x1782017c0ed072e)) (q (w 0x1372069c6b30a32 0x1772075c459045e 0x1642086c5db0a6a 0x14d42b3418980aa) (w 0xefc0174459897a 0x1ba40ce81588ba3 0xfd20acc12100b2 0x14d443c468f878a))) (q (q (w 0x2c14746e986f2 0x86432c471f85da 0x1d561e088528e87 0x1eb2076c3bb01d9) (w 0xd4413a47af844a 0x11fc144842084eb 0x1fde111886c86a3 0x210e222843d116d)) (q (w 0x8e203dc10b00f5 0xfc1994853845e 0x1fe41a4403f8ce2 0x192c29783670a86) (w 0x1c4c07484690356 0x111426386730c92 0x1d3c1a181fe8667 0x217c2a1853303ce))))) (q (q (q (q (w 0x21fc2aa8551102e 0x131c19983b306ca 0x1a12199c445058e 0x642fe4367830e) (w 0x34419d83370052 0x96c1a940298196 0xba42bb84508ff3 0xca41d8864488a3)) (q (w 0x14d425e86008c8b 0x224e25e810c910f 0x4743e2818502a5 0xa6c3f785b4823b) (w 0x454183875d0922 0xafe16182be822b 0x136a336c66d0769 0x195a3aec33d06e6))) (q (q (w 0x100c3ae47ef83f6 0x9ec14d475d84ba 0xb84342480f901e 0x504140841c9257) (w 0x24be1938336925b 0x342362c6c5066d 0x71a498c0cb1112 0x118426849219242)) (q (w 0x10f4183849102f6 0x15429e81c689a3 0xe1c22f82a700b2 0x1a9c2b883a507be) (w 0x3426885c1075a 0x1f0415c8009000a 0x12440d0817b05ce 0x158421e8307092e)))) (q (q (q (w 0x16fc0048005001a 0x22f2268c4bd0982 0x20d4193889f002a 0x5ec03f87810d5a) (w 0x99415086c9005a 0x24002800d0ac2 0x5618384d10b56 0xe042aa804f0491)) (q (w 0xa84016801507be 0x9943c086c900fe 0x24002800d0ac2 0x13442d5817b060e) (w 0x13441c285aa802b 0x16fc25d80148493 0x1243ee829a8703 0x1d3c2ab8277064e))) (q (q (w 0x192c211842d0852 0x205c2db854308c2 0x155443f885f09ce 0x1a9c26384450886) (w 0x45c0048005001a 0x110c326404987fe 0x1241dc453d84be 0xd4a024c53d0a6a)) (q (w 0x13d4179854386c2 0xebc08a85c10482 0xe941ed82e705c2 0x16ac29a857102f6) (w 0x24006800509a2 0x1240638838822b 0xc1c1f38381022a 0x5426885ab02f6)))))) (q (q (q (q (q (w 0x14d42d540158492 0xf6c2a1404989a2 0x9dc0248571074a 0x1400a84d1053e) (w 0x5ec1838009001a 0x1262e28584802b 0x1cfa08ac38b09b5 0xb341f9417b8786)) (q (w 0xbce1ca83f28493 0x17021c0c4c50acd 0x16c421e86a70da2 0x12fc2df878b002a) (w 0x13441c8838089a3 0x3400284bf0b7e 0xe4436243818012 0xe043fb858489a3))) (q (q (w 0x150e004800d000a 0x12cc1b9867b0809 0x9942f282170676 0x12f42d586510142) (w 0x3400480050b0a 0x16de05986608ae3 0xe042b884bb0b69 0x16c42a185bf0a06)) (q (w 0x10a42be4015802a 0x80c23084630266 0x96c1ad80ad0bf6 0x121c1ad4381802a) (w 0x14f2243c01504b6 0x26c0144543871a 0x15c602a81c68053 0xb8429c87a3053e)))) (q (q (q (w 0xb1c0c287590a56 0x8d41198491092a 0x19b22d8c36508c6 0xd942d8830105f6) (w 0x24404f85148b63 0x33414a84168123 0xa5604d833b1136 0x28432880e70195)) (q (w 0x12fc2b38585052a 0x21f22dac569097a 0xa2e20f828b075e 0x16419186390ec1) (w 0xa2c0e3890f0276 0x14bc29582e90a72 0xc1c45c8491030a 0x1d142da45bf88c6))) (q (q (w 0x159c05682950b62 0x22ec1e2892506b6 0xcfc12d84630b7e 0x5415582b5055e) (w 0x10a214ac2350466 0x85c09982530362 0x16140f086510402 0x109a0d8c503097e)) (q (w 0xd9c20545b19062 0x3d413287cf1192 0x10b42b0843d00ea 0x6c42b485b1098e) (w 0x54157825b0912 0x26c06641b189be 0x6c42ab836780b2 0x4241ad8567015a))))) (q (q (q (q (w 0x96c45d83c5124a 0x5415582b5055e 0x6c611a82330462 0x5540e2801f0cb1) (w 0x7ec05980af0e0a 0xffc119890b03f2 0x159a0fcc0590e02 0xd6a2d8c4c10136)) (q (w 0x33405685b5878a 0x1640fc88bb0b62 0xabc12d842d0aae 0x7e600a82ab056a) (w 0x109c21081b50521 0x7e40a28434836b 0x96c15784df036a 0x121a2dfc489002a))) (q (q (w 0x78410080ad0182 0x161436181f6890f 0x7de00a808b090e 0x1b7407d88d10021) (w 0x1b0c0244487849a 0x6c40fb8487042e 0x51c0ad816102be 0xabc26f81b50462)) (q (w 0x4cc244801504b6 0xa2c0e340498b7e 0x61429582e90a72 0x6c418388b90922) (w 0xa440cd84610292 0x137c11980490852 0x122400a825b055e 0x12240da81f9086a)))) (q (q (q (w 0x137c00a82af04b6 0x51e26386e48093 0x12602482950af9 0x56e02483a50701) (w 0x11842148133056d 0x56c34684eb0afa 0x12600a804904b6 0x56e02483d70ad5)) (q (w 0xd6c05685b10195 0x3fc00a825b02b6 0x57c36888ba82bf 0x5415582b5055e) (w 0x155a0afc0490ad6 0x28419185850476 0x12cc1fa85e505ee 0x13f4350840506e6))) (q (q (w 0x1e242b4416184ca 0x440858161087a 0xd742b382650e6e 0x5412d815b06a6) (w 0xc32008c0490ad6 0x22ec183849108c2 0x1e242b4843d0022 0xabc024856b02b6)) (q (w 0x158400a82ab056a 0x49407c401182be 0x1bba024c6f90442 0x1a1207cc2230132) (w 0xdfc10e8225105e 0x1de20adc72f0726 0x50c18082fb11fe 0x10d423081490922))))))) (q (q (q (q (q (q (w 0x12242be84270852 0x10f4262858504b6 0x14d42b384c10ac2 0x441bc84590ad2) (w 0x5415a82ab055e 0x1db440641438266 0x149c0a1827d111e 0x8040d1852f05d2)) (q (w 0x12405b81e111ae 0x13042b0843d03c6 0x14d42b384c50b0a 0x441bc84590ad2) (w 0x5415a82ab055e 0xca415c83468023 0x50e257834a8093 0x57e20c84690ce5))) (q (q (w 0xba4325822509ad 0x1a9c464815a82c3 0x14320adc43d098e 0xf7419a419b811e) (w 0x78e1c383e68363 0x249a0fbc08f0b1d 0xc1c42041f9811e 0x96e07f86268443)) (q (w 0x1c62145c05908bd 0x88c3cd42918512 0xaae056886e852b 0x1de03b80ef00f9) (w 0x230a077c22303e9 0x12f432142af8732 0xc3602386da856f 0x136a077c09901dd)))) (q (q (q (w 0x7fa19ac225088a 0x6040fa434b915e 0x17641f341f58306 0x2d41a643818706) (w 0x85c2d240b584fe 0xbbc166875087bb 0xe543a842ef86de 0xc5c18987508853)) (q (w 0x10d602c8738862f 0xd5c05f80bd0ff1 0xc4418a875088b3 0xfcc1fc83bb08bf) (w 0xe617a803887f3 0xfe439682af0851 0x79c1a742af86ba 0x10a60e2849687f3))) (q (q (w 0xa2243c6e50bc1 0x143a014c7a905ba 0x23c226bc04f008e 0xdcc17b83e707b6) (w 0x2b407e80ca8aaf 0xd542ed809b0b1a 0x177c1f4839b0626 0x224c17682ef0aae)) (q (w 0x3fc1b986ae8aaf 0x21a42bec5df0ad7 0xfc14645578aae 0xe8418e403f8ce2) (w 0xc762ab82cd051b 0x8040ff85250f7d 0x12dc193850d0743 0x33419b87a3008e))))) (q (q (q (q (w 0x2b41ca85db0136 0xd4c1ab875104ee 0x4c20783730522 0xc741f485a708b2) (w 0xc7616682ef05ee 0x16342d8c0b711c5 0x14d42ed8395062e 0xb34146831d0bba)) (q (w 0x9dc475431d8aae 0x14d42ee83530b7f 0x117c2c683950bb6 0xbbc17b83e90636) (w 0xbdc42042ef863a 0xbbe177857c863b 0xc9c140827b0fb9 0x15419b833b053e))) (q (q (w 0x16341b185db0136 0xfb418d845f055e 0xbdc2b585df07d6 0x9ee17785e306e6) (w 0x9dc20b809b1135 0x217c10b8794855f 0xabc40a85eb0cca 0xcd423384950376)) (q (w 0xe542ed853d0f62 0x179c1b982f706c6 0x17a417785e304f6 0xabe1f683eb0aae) (w 0x217c10b81950929 0x194c2f586650be2 0xfb415787510e3e 0xb341b982f707d6)))) (q (q (q (w 0xbbc2f1827b0bce 0xb3414685570bd2 0xa320cac55704f6 0xb3413d819507d2) (w 0x90443341958aae 0xb341f583950ea2 0x6542ee85350bb6 0x155c24482cd051a)) (q (w 0xa361ca845e84f7 0x179c14688410bbd 0x176c1b982f704f6 0x9ee0ca85dd0a6a) (w 0x110c24a81c10cb5 0x17c43d8858d0e26 0xe5414683170bce 0x1a9c0c688a90bbe))) (q (q (w 0x9ec2f584c70cca 0x6542ee85350bb6 0x155c2f482ef0bc6 0x202a0cac37305ee) (w 0xf543a8417182e2 0x2f42c241c1879e 0x414032802084f7 0x1e242f54021839e)) (q (w 0x84e0f38212851b 0x13a2157c25f0da5 0xbe41f042cd89ca 0x6541f942ef875e) (w 0x141401b433587ee 0x23d41ac403783be 0x21721e7c33d04ba 0xe643a843d5874a)))))) (q (q (q (q (q (w 0xf542ef83c107d3 0x2fc13d436f86de 0xc1c0ee85e6817f 0x16414d80770b86) (w 0xd641e782770082 0x9c43f0858d017e 0xcf412e82cb05a6 0x61c20540778bbe)) (q (w 0xf1403b81c084f7 0x12f42f4407786de 0x4140ef807c8597 0x9642c68023004e) (w 0x1b942f3825d0fc2 0xbdc1c585e1098e 0xd4c2f482770536 0x177c12e84bd0982))) (q (q (w 0x79c483402380ee 0x21fc33f81ff0406 0xebc03ec6d70752 0x2b40c684470dae) (w 0x17a42f086650d4e 0x12f4260837306ae 0x1dc2ef8023067a 0x1b9426085e08047)) (q (w 0x42439585050bce 0x65425e85e9098e 0x163212cc02306e6 0xa6c02a82f71096) (w 0xd4c12e8277053a 0x1dc0118259067a 0xcf413880be8047 0x2fe011807706ae)))) (q (q (q (w 0x19941d7822500f9 0xdcc1cc85df10ba 0xd5c2f480ad017e 0x1dc01182bb097a) (w 0xd5c056807c8047 0x8941f187bd074a 0x17a426380ff0cca 0xdcc1cc839f0bbe)) (q (w 0x1bac36b40778576 0x19dc16585df0716 0x179c18a8062817f 0x17a42f0807702b6) (w 0x22c46384c1097a 0x1de01180bf015a 0x2b403b883f0bbd 0x1de011808b017e))) (q (q (w 0x2fe02787610aa9 0x3fc06580ad06ad 0x1dc0e080230116 0xeec1e087508383) (w 0x19c012806284b3 0x3f4020858d062e 0x22c06580cd01f6 0x41c01286fa84e3)) (q (w 0xbb402080550b1a 0x21c053402585ea 0xbd401280d101f6 0x22c13880ad06aa) (w 0x177c12c80230ea2 0xa7a012c0770382 0x3f402a80c90f6e 0x21e17b831b0b1a))))) (q (w 0x21c053c50507dd 0x12f42f4815b0bce 0x941ca84c10bc2 0x177c12c80230116) (w 0x1f92011c0770382 0x16e406883e51112 0xd742ef80ff0196 0x258046)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1324114371378741267),(1,1139534413132275874),(3,119860593524869),(5,119860593524871),(7,119860593524883),(8,80273342496881),(10,1335409),(16,936860885364105361),(17,7969961830872479948852),(18,64987621927979475693633556),(20,37782510959200009202532384),(23,9445872500154973249620),(24,1026920227353051177),(27,1085498367919530129),(28,15436669071),(29,30829748429675369062522886),(31,9408924972111030304974),(33,55531041947701),(34,47831507533831),(36,563009333156831302),(37,5839044646),(43,56629010014249),(47,6789217039383924539477),(48,50583642480708),(49,8302025743299115614368),(56,283749318928818184),(58,563012082606972988),(61,8301971678658546483336),(62,314474552489432271337512337430),(63,6375989316),(65,38387527064138660698177552),(66,47830500802579),(68,1139534415481462938),(72,222656809050118),(74,46732801130504),(83,8892344075504718643408),(84,7859209291242790887558),(85,5838782483),(88,4169401057653117083652),(90,6308945927),(92,218258896773124),(95,405366852517289993),(98,508963389252026455),(105,8412526004923814805524),(111,414377900465692699),(116,8523595835),(117,1153060609002799277),(118,9445872500154771898583),(119,8389042212),(122,68726255476821),(124,8389361717),(128,8389402641),(134,117661972725812),(135,55528558764037),(136,7674633757517434462344),(137,633902075796053850299794063534),(138,68726725287996),(141,29140078370836),(142,463926289976598566),(145,55531914207237),(148,17531343052985563626119172),(149,30225285519868054475153412),(150,10773389486384832880644),(152,33853465129440271045066768),(158,463926292795170823),(161,67625804152854),(163,572025879736918108),(168,141295700902000),(172,55528894357545),(173,69827377897573),(175,572025879736737840),(176,1012672735568818532255474860078),(179,70427603671345663134802062),(180,46730720731144),(182,53331481591816),(183,2147647507),(184,56631425908743),(185,4649007399672469897292),(186,220455974060076),(187,8389533793),(188,67627347927078),(189,1148541614467752086),(190,77380144799390878561222816),(196,116557896908809),(199,1148550411634221218),(201,77380107959970117470109856),(202,121510062096436),(205,1769943792024076292),(210,3355828239),(212,16979230772),(215,1153022671824634001),(216,454914145604108324),(217,56628070391816),(218,9372026980913873797318),(219,9445881515601102094542),(222,6241558561),(225,218255205761028),(228,69825498636358),(232,1139543209560907938),(233,38385534833790349327089670),(234,102266460979345),(241,563003285104599072),(242,29139474219027),(246,3394583752918373408805),(247,1135006070466060309),(250,29140346839060),(251,252555787978608090124245843972),(252,218256615055366),(262,1139537711398051893),(263,283753167957860360),(265,549473243426676762),(266,4685932413567103205380),(269,311994743623349231121865490508),(272,7584096348),(275,8486502191785355886791),(278,6912925703),(284,12819202210),(285,9445881483161414942880),(287,69825297276990),(290,28715308994614063085436932),(292,77379554490087315038904480),(293,56631426015279),(301,139653010145313),(309,30528771529027799841030148),(310,55531511914501),(311,11953940565911384195142),(313,116561924366468),(314,1035947224662728838),(317,486444289657118765),(322,15089900570890291265540),(325,999917320145281056),(326,1139528915305349172),(327,126457663250566),(328,1040455223477985487),(330,68725651185700),(339,224306412503116),(341,10134233129),(342,508950742452011053),(343,53332018872397),(345,261234070107906052),(346,986377388634980484),(347,139652271947900),(348,68726725271643),(351,6241755206),(357,117110068969524),(358,110621398517234025747955790),(360,594278926303732231058777817224),(363,131957302001805),(370,69826572378191),(372,224854020571180),(373,572017632124526614),(375,69825498677327),(376,2535576056092172229027221800861740),(377,77379554490088964776173728),(385,62128917159968),(386,68725987065941),(390,262151),(398,14026547292),(399,15053106176229332729888),(401,5369266217),(407,6376087637),(409,38388006967749591673053271),(410,77379554490087313092378676),(421,567487091509133334),(423,2140020493476518051844),(424,1148545463832207567),(435,5704589334),(438,4612109407376003186714),(440,1139542663026540716),(442,5839044627),(444,981902380337037398),(448,563003285440143392),(452,1044962115666501694),(464,14462706748440755486726),(465,47833453936662),(475,4649011904371877331020),(476,4649007398023202455628),(484,8301967182757513920662),(485,1153061708313141438),(492,140754603090127),(494,140203906965565),(500,68010231796105301280063540),(508,1881766076444584329220),(510,21103786620223667493201326541576912900),(512,3726688205987186515988),(515,55531914371117),(516,6912925737),(524,62128782958640),(525,454892702644117512),(527,6510329873),(532,508966136889843753),(537,8523726907),(538,6510256169),(539,5838544903),(540,37936372719621),(551,110016824881920224040419396),(552,37480722248663321169739820),(553,8744567407048492089396),(556,999917878961782916),(559,8892344073304956895284),(572,1085495069048692902),(573,8389042226),(577,1080995317645164718),(578,1153024871049216145),(579,68915413108917429611495476),(590,1153061704957362352),(591,5839044670),(592,8389402718),(593,5192886172401683367290121199845428),(594,60480052314153),(600,1008905279020638229),(616,68725181480980),(619,26642366473),(624,5838979091),(631,224855966539780),(643,55531847393350),(644,213856219611140),(645,53332018872340),(646,216055242866692),(647,218254266122244),(648,414377898519330836),(649,213858904293420),(650,222652312633348),(651,224851335888900),(652,486444290798026772),(653,454917444675936324),(655,3252517),(656,161079661477892),(657,3186983),(659,3252519),(661,216057927548972),(662,213861052039244),(663,217707194990636),(664,216060075294796),(665,222105241501740),(666,712789),(673,68727060734029),(674,178671847522308),(675,3252549),(676,3318085),(677,572025878461669447),(679,1148550411030200482),(680,222657145061452),(681,14647120165776485146642),(682,217709342736460),(684,2751725573),(685,436895898468458528),(687,3318111),(688,1026900988382969956),(689,572025877991931983),(691,954843394345042004),(692,1134987379439861884),(694,1080944183911415920),(696,11215841098488869093385),(697,200662080077828),(698,33853944789827131569438764),(705,1008886589873487968),(707,51683154124870),(708,69826371084375),(711,30829305680793252013326340),(717,218257219272708),(722,140203907317905),(724,1342316552),(726,1148550412103983266),(728,712721),(729,68727060832350),(730,123709488152726),(731,4161183751),(732,6510190624),(734,17114734814),(735,13355319313),(738,4026966036),(744,1153060607929049172),(754,55531042127892),(758,1035926876180766772),(759,38387527302855832113430532),(760,8855473082259450224692),(761,1144039658134085701),(762,77380144799411771899838671),(763,17181958359),(764,55529364168745),(765,69826370846742),(766,3136320334185749331972),(771,22541464928263),(778,68726724984891),(784,508966136889974829),(789,88255274414892394825711620),(793,563017031214809165),(797,22542538678277),(798,26391030702085),(802,69825901322327),(803,463924093772251215),(804,69827377741886),(805,37783101318059662709833774),(807,53332622811168),(808,5704745013),(810,56629546762262),(811,56631157776406),(813,38386900045993434027507756),(814,1013432525396541492),(815,563017029805056045),(816,4161183766),(817,53329065574417),(818,69827377725500),(819,4026966066),(820,138549270642784),(821,60480052568134),(822,3542202753600629358668),(823,17181958366),(824,1148550411634647238),(825,69827377872990),(826,3557064724),(828,59928753053766),(830,6510256196),(831,69827377872958),(832,5839142919),(833,3556843525),(834,3320765255823988736044),(835,69825498669118),(836,77380587521269540660576461),(837,3763586205431351590988),(838,572019281996005438),(839,9445746396616157954208),(840,563000534513369133),(841,3689794720588882346055),(842,33854018585810625662386222),(843,68725651497020),(844,6778749013),(845,4026966052),(846,563012082606768164),(847,4161183782),(848,486444291267928132),(849,1783494178157273166),(850,123153624596532),(851,69827377856604),(852,62128917282848),(853,6912548900),(854,55531511914578),(856,4698177577),(857,1026919676791791668),(858,563017029805252677),(859,465521071262535384121633251377),(860,62128917102633),(861,5704687652),(862,6912614447),(863,563009333223923732),(864,563009333827764284),(865,103915996954786),(867,55531042029576),(868,55531042111558),(869,382843355278901268),(870,46732801359908),(871,11275468809),(872,2089185),(874,53332622876704),(875,6510329948),(876,963849490866184201),(879,222653252255750),(880,3557081110),(881,47833453740054),(882,563017031214735452),(883,29139205685253),(884,981902380739707084),(886,68725651243059),(887,563000534983155732),(888,55528894308390),(889,53332153114677),(890,68725181423666),(891,5838807060),(892,563017031214342189),(894,69827377668156),(895,123314603001751481291939888),(896,62128917086216),(897,9445818464106941358256),(898,3221561382),(899,60480052420678),(900,495452589698629654),(901,77378263046846124922241169),(902,77380661141591754940874897),(903,62127104729096),(904,9445746396616225054880),(905,572024230469492830),(906,68725181661204),(907,9445818436615929086112),(909,1013430327178879174),(910,55531042119757),(912,60480052568102),(913,846777897162416149),(914,38387490413869084560539692),(915,56631157776422),(916,139100905914530),(917,9445746394417134698656),(918,77380144799408473029337248),(919,563017031214735420),(920,161082346160172),(921,56631157776425),(922,563012082606833700),(923,7583858705),(925,140754601959511),(926,68726725238869),(927,1013431976379195542),(928,8855473099851636269140),(929,21103522825090609554189205278069669892),(931,130303671771268),(932,572018181410177046),(933,4685981960860659458085),(934,56631627399206),(935,68726054076475),(937,140754602934335),(938,77379554463065167384281233),(939,1135032458745126981),(940,29017724957491957525372972),(941,9408852887025174724768),(942,534854477731978009061391564837),(943,33854018585804027250196524),(944,26642407428),(945,2751725588),(946,1837530776884428881),(947,572007736318550042),(948,2147549189),(949,60480052568105),(950,6778568709),(951,6174711890),(952,44535388880904),(953,141304357847136),(954,34088216174613),(955,2751725575),(956,47834259169287),(957,1153054008510218385),(958,1148522921024987298),(959,507923),(961,69825498669088),(962,999917878961684551),(963,69827377856572),(964,17114833111),(966,56631426072617),(967,140754603065439),(968,3221561380),(969,27179261958),(971,981897982156013608),(972,8523227183),(974,55531042111529),(975,47832111587335),(976,1153061707239112815),(977,5369282601),(978,2751725590),(979,563012082607079492),(981,572025879736918076),(982,567488191758975020),(983,567522276753776686),(984,8389361723),(985,69827176046639),(986,633898146602546530435076145214),(988,46731995906065),(989,307042983687550624507871477804),(991,10847144917140509089798),(992,68726255132717),(993,53332488609824),(994,59380540940324),(995,3288719382),(996,27491079413798),(997,8389304373),(998,56631426277455),(999,68726255427661),(1000,9445759887621548179472),(1001,68726255394893),(1002,53331616120840),(1003,1135029716073300092),(1004,77380661380308928101482672),(1005,59380540940356),(1006,3320796782121629925382),(1007,1783495277937410080),(1009,3320765255821505380356),(1010,1783495277937418316),(1011,224855832305670),(1012,1837521980321570894),(1013,1004420928631717972),(1014,563012082606932016),(1015,463922444504653863),(1016,1548341),(1017,14462706768234515324934),(1018,122060220317767),(1019,1024053),(1021,55528894308372),(1022,2147663879),(1023,8389304402),(1024,8389353557),(1025,68726255534157),(1026,14646949005897947717636),(1027,463924644199129120),(1028,56629009989679),(1030,31131979902594524645572612),(1031,56631426146372),(1032,59380405968901),(1033,7674638256168252850309),(1035,572024230469156911),(1036,76473450434700800018735264),(1037,62128917299232),(1038,572019282331172911),(1039,10773348932546904498180),(1040,62129319985231),(1041,56630687957060),(1042,68725987065936),(1043,77379997225459182223335584),(1044,59928551669828),(1045,572019281391935567),(1046,37480832969667857997201445),(1049,8389435477),(1050,55531511914516),(1051,563003285842878496),(1052,52232909922324),(1053,5839142982),(1054,131404458352765),(1056,6510313552),(1057,2535581007850779731441294495596550),(1058,6509994006),(1059,9445881516150320775343),(1060,12684009522),(1062,76473450434700800018350225),(1063,279805279438555332391464910852),(1064,9445881516150925041883),(1065,139101040255138),(1066,122060287959175),(1067,2147663889),(1068,5838733320),(1069,459414994304696340),(1072,9335137998565172445353),(1073,1139543212782248098),(1074,47834259144711),(1075,1153061706366836926),(1076,9335065932723052249140),(1077,62129789337617),(1078,491573),(1080,13503584177088541343783),(1081,1476558855),(1082,1153045214564942032),(1083,51682885287958),(1084,981901280825409620),(1085,574473998380395573308752715798),(1087,4685878361574743728172),(1088,17114603735),(1089,1153061699789250623),(1090,572025879535558743),(1091,139103254085719),(1093,454892702778163205),(1094,56628405936150),(1095,6912925715),(1096,37782363340203724858834988),(1097,139102583685172),(1098,4094124070),(1099,60480052568151),(1100,5838635016),(1101,54432000286740),(1102,6308945939),(1103,62129185644621),(1104,563017029335531597),(1105,567488191758958631),(1106,6308945958),(1107,9298122836802494185504),(1108,572010485164728400),(1109,309519165997522238921022537734),(1110,1148541614467629206),(1112,62127776063527),(1113,2140029502323630850052),(1114,8412679160296561352741),(1115,247606143699950350403966746630),(1116,62129789739056),(1118,3320765255821304053764),(1119,60480052051990),(1120,60480052076566),(1122,454892702778335252),(1124,572024230469533775),(1125,69824827506767),(1126,10773348945741916471300),(1127,1783478785128718412),(1128,2147647505),(1129,26391030841351),(1130,68723436593172),(1131,5838979125),(1132,508967235126427693),(1133,130857454854183),(1134,34156176249234388490338350),(1135,69521425910060841983803542),(1136,17181958382),(1137,180241),(1138,17114734830),(1139,5838610440),(1140,238718270792957957),(1141,5369282577),(1142,131398552305705),(1143,222105442885678),(1144,123157382332449),(1145,51682885386247),(1147,139103724535895),(1148,51683154124822),(1149,69825095983126),(1150,2250741493062791380996),(1152,3557105696),(1153,6509994025),(1154,1153061699252314182),(1156,2147663877),(1157,6509740040),(1158,752170964209033238),(1160,1842020079101992969),(1161,508963389520404559),(1162,56080931921960),(1163,10134233141),(1164,5838905385),(1165,9445746397716005126289),(1166,495452589698629695),(1167,8523669591),(1168,2140043014223769698320),(1169,563017030140862524),(1170,1013431976379195590),(1172,8302021240249244057760),(1173,28715308972093318854197292),(1174,7382818823),(1175,50583239294995),(1176,26642481172)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755137,get4 s2755137 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755137 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0c06580bf01a1 0x9417c82ff01fe 0x96011835d0bbe 0x1f7a03bc10310ad) (w 0x16e428780878fca 0x24240678047011a 0xd742ef802501fe 0x1d843f240bf8046)) (q (w 0x2fc06080c302da 0x8c1ae85df004a 0x177c25082ca817f 0x25c05f802306ba) (w 0xe2c1654023804a 0x163417b85be804b 0x249419a83ef0216 0x17ac1ae83c309fa))) (q (q (w 0x942ef40bf8046 0x1552012c373017e 0xe541f440bf89ae 0x9c16982728193) (w 0x99421e8518804f 0x5b604e819a820f 0x136c25681711085 0x7842e2809309b2)) (q (w 0x1a0c373419b8446 0x96636780cc8383 0x1802138c0990bb9 0x14d430642738a6a) (w 0x442b642d38c36 0x5600a85ba8023 0x1342176c3910d4d 0x14d42e442f58136)))) (q (q (q (w 0x1bd430c43178b8e 0x1a8219ac5ff0bba 0xdec1b6435584ca 0xe643cb4359864a) (w 0x844042436d872a 0x149c063853f046e 0x223c14b87bf07ce 0xeb405584e10346)) (q (w 0x12fc47b4085913a 0xa5e08587548423 0x143a1b7c0990b51 0xa821cac559008a) (w 0x1a021cfc2691022 0x2e428a81ff096e 0x21c433540b989c2 0x1efc10043cf8e9a))) (q (q (w 0x98c41443d583fe 0x14cc15f85150d4e 0xa6a1f4c46f0e4a 0xb9416f844d04d2) (w 0xa8c17843eb8aa2 0xba42bb853307d6 0xb7c1cf826e8547 0xa8c35382bf0aa2)) (q (w 0x8d429985490a2a 0x2ec1a183e90c92 0x19e205dc32b0a6a 0xa8e15f86a70582) (w 0xba632481ab0ce5 0x9d2178c4fb07b1 0x14140be403d807a 0x6c613281b082fb))))) (q (q (q (q (w 0x1dba0f2c08f03c9 0x13e4428427586e6 0x85c21d87868657 0x460038010873f) (w 0x5821ecc68b0971 0x1e1a0b0c2a7098e 0xd9426c43e9844a 0x14d430143eb8992)) (q (w 0x33c05987e687db 0xbfc2ad43ef81a2 0x145c3f3816e87ef 0xfbe1f7804f008e) (w 0x7fa0a9c7c902a5 0x332104c20b0412 0x1caa205c04d013e 0x1812124c3c50492))) (q (q (w 0x19b2226c535097a 0x113430944679072 0xb86170854a889b 0x38e07080e30cc9) (w 0x134616f82dd0ce5 0x13862ea84bd0b8d 0x13960d181ab0839 0xd4a179c3bf05e5)) (q (w 0x2842f24227844e 0x14f609d86548a33 0x1e2175c41505d5 0x13ec3ec42d585aa) (w 0xd543dd83e68a7f 0xc9419387dc8a93 0x182a2a5c33b066e 0x1e4c0b74557870a)))) (q (q (q (w 0x179416385fc82df 0x3422adc2650676 0x78a2b5c0cb1222 0xeac1d382a70eca) (w 0x101c3c341e3863e 0x374332431f8892 0xeb41bb876707c6 0x11261d682e8880f)) (q (w 0x16341dc83dd0d2d 0x1aa417f83090bce 0xb7401185eb067e 0x9407f83e707c6) (w 0x1dc414f40258596 0x15e42bd853109ae 0x26c06942cb88e6 0x4e42ad40d387fe))) (q (q (w 0x123c08787050136 0x34e3ce82fb01a6 0x1afa0d4c5e90352 0xb7621e83910136) (w 0x177a17fc05910b1 0x8c01285eb02f6 0x33c05682ff0bba 0x3fc06985db00b2)) (q (w 0x1b440ad85ea81a7 0x34e06985df0352 0x178a024c0491179 0x5ee2308477112e) (w 0xa820d4c0e3019d 0x1f52130c2610fa6 0x24429942ff84f2 0xf7617c83e48773)))))) (q (q (q (q (q (w 0x1782241c48309e9 0x1484315448f82b6 0x1a8c0c388048a43 0x1cbc39a809f1192) (w 0x131c083843d028e 0xc6c1f8455b84ca 0x15de26881308adb 0x15f60ce81a10839)) (q (w 0xe1c1f082c109a9 0x170c21a85da8583 0x386070833a8b0b 0x16ee1c1838104be) (w 0xea42aa876100f9 0xea42ba826d0dae 0x176c1c186d7075e 0x16162c285de80fb))) (q (q (w 0x84e26782330425 0x11d2214c4450851 0x151c2bf826f04fa 0xeac1d388cf0aa2) (w 0x125c24881a1104a 0x151223ac3070662 0x9bc21b8051113a 0x14613c82ff0756)) (q (w 0x4d445c81ab0405 0xd143a7864b037e 0x151c13783410d26 0x1442d983a7119e) (w 0xc1c2e1833108ea 0xb2413180b884df 0x14bc07285330f5e 0x136c24b84cb037e)))) (q (q (q (w 0xe1c22183e709aa 0x170c183842904de 0x178c2f688ec8173 0xbc4120803f09e6) (w 0x39627d85dd074a 0x98e13b86710bd9 0x1e342f182f1007d 0x39413183470966)) (q (w 0x17ac2e180b90bce 0xfe2f080250bba 0x34c2f3817b11c9 0x161401285dd007e) (w 0xfe2f585c30bbe 0x47205cc2e10d29 0x39643f86950276 0x21fa0bdc38b1151))) (q (q (w 0x98e18384690852 0xd3405d831f00a1 0x232c13c82f90966 0xb0413187330d2a) (w 0x2214203864901d2 0x131c2ee83ad0892 0x170c2ef803f0046 0x224a01fc5850662)) (q (w 0xfc2f44051804a 0xfe2ef858500a2 0x8d434280dd06b1 0x19cc32483e105be) (w 0x6341f182c101d2 0x131c49183830d4e 0xe0416280e080a3 0xe0c353818d10fe))))) (q (q (q (q (w 0xebc1d484c71246 0x63403e405180a2 0x131c26c80230d4e 0x13642ed84890b76) (w 0x1f62ef8023098e 0x192c21688db1129 0x179c2f8848708d6 0x1a9c33f846100fa)) (q (w 0xbbc01f84c709b2 0x17a203ec5df0d0e 0x31c38040bb8976 0x176c2f086b3106a) (w 0x8c2f3830707ce 0x2ee03e85df0176 0x62c25b87750a91 0x178441a81b10d5a))) (q (q (w 0x76c25140dd8912 0x12bc27384610a02 0xffc24485e9007e 0x1a1c03e80bb01ba) (w 0x177c01185db05de 0x14b42b7844a81c3 0x3741ff80e1055e 0xbbc2ed80bb0912)) (q (w 0x1f42ef80230d0e 0xd5425d85e08177 0x176c03e85e90176 0x1b40e3407d8046) (w 0x14ac12f85390e02 0x12440c288dd08a2 0xf841d484e31172 0x2ee177830707ce)))) (q (q (q (w 0x114c218831d10c1 0x17a42f385df0bc2 0x62c09440dd807e 0x3741aa81b104da) (w 0x8cc01f81490176 0x1f42ef8051046a 0x176c1c280230bb6 0x1e1a028c5df0046)) (q (w 0xb04325887f0c42 0x101c119823505ca 0xeb42f383070c92 0x1fbc393407d898e) (w 0x224c0bd85e88177 0xbe42ef80510bba 0xb0444280bb0d2a 0xeb43248407046a))) (q (q (w 0x17a403e8489098e 0x177c02885dd1126 0xbf41d583e080a3 0x2dc13c834c80fb) (w 0xdd205dc5df0756 0x10dc4848517010a 0x5243f480b7019e 0x177c41b80bb007e)) (q (w 0x3fc19f88930bd2 0xe2c2ef88410bbe 0x177c19f88930bd2 0x1774028828c807f) (w 0xc142f44051807e 0x177c01285db00a2 0xa2042c03f0bba 0x17a41c188f10702))))))) (q (q (q (q (q (q (w 0x177c01280510bb6 0x96042803f0bba 0x1d1a014c7f50d91 0x13c150403f832e) (w 0x17ac368802480a3 0x942828874810b 0x2e205dc025078a 0x195c17482bb0652)) (q (w 0x19741a4834d0ce6 0x17a408483f5074a 0x2ec2ee8893016e 0x21401285050912) (w 0x2ee32e80248173 0xbc06ec4bb0d65 0x238a017c0250a0a 0x97c13385550ec2))) (q (q (w 0x8c2d885dc81c3 0x17a417080e10bb6 0x2ec150829f005e 0x117c2c6836300aa) (w 0x2e417b831b062a 0x16a2017c085004a 0x2cc43940b98136 0x26c070c54b0177)) (q (w 0x9443482d901d3 0x4a62ed802f06e6 0x76c253883d04a5 0x1c5c35382070876) (w 0x17a426384d9042e 0x14142d381090252 0x6541b98085004a 0x59c2554129805e)))) (q (q (q (w 0x10ec10381dd00ce 0x238c35387170b1a 0x131c26c82170212 0x3242ee85e9016e) (w 0x65409480230736 0x169c042802f06e6 0x92017c0250a0a 0x2b42f488930b6a)) (q (w 0x145c0f483d48193 0xe3c2a882a70a52 0x118c234854b06fa 0x5ee0c289208253) (w 0xbdc0c2c491092a 0x8d412987290222 0x4a42fd84330462 0x3ec28185c303b2))) (q (q (w 0x104027804700b2 0x238c06680cb0b1a 0x942d380c90136 0x224c01185db0bce) (w 0x32601785e9010a 0x524216855b0bc1 0x446042802f0bce 0x176a094c0ad06b5)) (q (w 0x656042802306ce 0x6542e181110841 0x176c23080c90252 0x941e280850046) (w 0xbc0ad85e68223 0x6a437b4129810a 0x10b42e1819580b2 0x3240428461084a))))) (q (q (q (q (w 0x243408885dd016e 0x21408885dd016e 0x65e05b87488223 0x2140648111091d) (w 0x156a088c02f0bce 0x21401785e701a6 0xd6c056836681a7 0x19cc1d28331021a)) (q (w 0x43604280c90222 0x6d416c832f0cd9 0x178408685c3085a 0x137c1ed853501a6) (w 0x19cc01284c70c66 0x324042802f0bce 0x11141f440d38222 0x176c01185dd0cb6))) (q (q (w 0x8d433980d3021b 0x44433f86330466 0x324263802f0bce 0x18cc08640d3810a) (w 0x19fc11a8233098e 0xbc2f885e70ce6 0x1b40654111810a 0x14e404881c7019a)) (q (w 0x7ec0a0852b0a66 0x1064252841d088a 0xcbc33682e11192 0x8d433981110a6a) (w 0x17c433f86330466 0x941ed80d30bc6 0x324263802f0bce 0x4a41ec4091810a)))) (q (q (q (w 0xe8c0b0834303ce 0x9dc2ee83b10546 0x11ac263840f0122 0x192401785e708d2) (w 0x82429740c9810a 0xa7c3bf84d70186 0x20e41f584450916 0x941ed866d0e7a)) (q (w 0xbc2f3846908d6 0x176c151833f0c92 0x24413b80850046 0x37c33240c98192) (w 0x192c448832506b2 0x214234846b088a 0x214176802f0bce 0x8c2c385dc81a7))) (q (q (w 0xa8c06985db02c2 0x11a4235809104ee 0x8cc01785e7010a 0x32604280c909c6) (w 0xbc2f3810d0ce5 0xcbc33940d3810a 0x19fc119823501a6 0x179c04284c70c66)) (q (w 0x15c206fc0c9005e 0x1114295853900b2 0x13444648419053e 0x34c29a80df0cda) (w 0x18cc11982350ce6 0xf6c26380c90cfe 0xbc2f38085004a 0xa6a064c09104ee)))))) (q (q (q (q (q (w 0x4241fa82f701ba 0xa244348277078a 0x224c01185db0122 0x17a40128503010a) (w 0x17f419c40c98192 0x1244458817a81a7 0x129420e8433092a 0x178c13b85e700d6)) (q (w 0xbc06480850be2 0x23aa035c09105ee 0x9dc035858d05ee 0x6341dc406b8122) (w 0x10cc33286a71136 0x176c20e813f0282 0x139c48e85dd0046 0x24413b8417095a))) (q (q (w 0xbc06485e30be2 0xb6446f40dd810a 0xdec1f8866d007a 0xf6c15180dd06e6) (w 0x1c4c1d2823100d6 0x8c2ed80250212 0x12b4273891d0bba 0x17c40488277082e)) (q (w 0xbc2f380c90bc6 0x9d41fa403d810a 0x176c01e85e90a06 0xe942ee81090046) (w 0x12cc2738713123a 0x17c40358417095a 0x24413b80c90bc6 0x9401785e7010a)))) (q (q (q (w 0x9609a81528047 0x6ec0ef86d90365 0xf63618022805f 0x1714035c1eb04e1) (w 0x1ac4624085842e 0x7842e484bb0c22 0x16bc43184dc80d7 0x1ac04281db04a6)) (q (w 0x1984059826a8123 0xb640508511024e 0x32425d86108193 0xdcc1cb839d0dd2) (w 0x94c11885ff0122 0x12f4035808503b6 0x216261802280d7 0x2461cb839d06f1))) (q (q (w 0x1712064c2c30d69 0x16bc361802304e2 0xf1c1bc40dd842e 0x30c0aa40df877a) (w 0x44627f8688821b 0x15d2094c4bd07d9 0x139c1738685102e 0x20ac43f41418c92)) (q (w 0x7a41fc4153847e 0x186429a860a82f7 0x8f422a8112836b 0x19d2089c2470472) (w 0x2bc05981d3021a 0x4ec34f888d0466 0x4fc35e81ac821b 0x74e11a81a508de))))) (q (q (q (q (w 0x18220d6c7990359 0x9120eec4bd0a6a 0xc9400c82bd0166 0x32c1f380d1064e) (w 0x26c285867d0daa 0x1bb20fdc0ff070a 0x8fe23d82230716 0x18fa0eec1dd0c7d)) (q (w 0x224419b4245847e 0x17243dc8592848f 0x14d430242638bfe 0xe7c01b426b8c26) (w 0x12fc01140378ef6 0x9c626281b484df 0x164213ac8870c1d 0x4a4308428d86de))) (q (q (w 0x78e28b81e28253 0xf52157c0310045 0xe9c47c42bb815a 0x7fc0bd8202857b) (w 0x1c343be870a82f7 0x1b043ae869c8583 0x9942e342c5887a 0xc601885c88593)) (q (w 0x183a008c00b0021 0x3c00840318062 0xb7e266866c8023 0x41c39a82170e45) (w 0x13b203ac26500ea 0x33a172c47f07a6 0xf1430842e98312 0xbc61b884dc85db)))) (q (q (q (w 0xbf625c832d0a1d 0x15520bbc1770ba5 0x219428788b7088e 0x12bc26480930146) (w 0x1a4426c85c509b6 0x191a051c1e10446 0x88c05184d9095e 0x1e242ea40a38716)) (q (w 0x1dec080858a85ff 0x168c1d288470d86 0x28c01184fb0482 0x138425081fb09c2) (w 0x1e3c25040a383f6 0x13ec05185cf08ee 0x5dc2e481fb09c2 0x1692051c1fb09c2))) (q (q (w 0xc242a7858b0456 0xf9c01183a50ba6 0xe2c11f84a10d52 0x28c17f80ff0b46) (w 0x27406640a38bae 0x1b442e54101809e 0x2382051c5d70146 0xbfe27e817788ee)) (q (w 0x74612a81d104a1 0x18cc1d9823502c1 0x1624339867f0866 0x10043664161898e) (w 0x94605084b50966 0x25c3f187610ff9 0x3fc18187e51262 0xf9405183a9075e)))))))) (q (q (q (q (q (q (q (w 0x1382182c30701fe 0xc5408843098a6a 0x2fe44780be8223 0x125218ec3ab07b9) (w 0x3aa196c46b0f66 0xc0415040eb8a02 0x8ac011432f8192 0xd0626280228457)) (q (w 0x81a102c2050045 0x6bc011420783d6 0xd0e3e88022835f 0x8a02fc05f0045) (w 0x7ac25840a98152 0xd663ad80228693 0x83211dc23b0045 0x5f4011420d83d6))) (q (q (w 0x7be0f581ee82fb 0x8a0f5c1eb0669 0xb04011427184e2 0xc601880228583) (w 0x1b2a011c0750045 0x81a03ac019002e 0x3a42ff43358292 0x24604882d906e6)) (q (w 0x98a1b3c0b30c0d 0xde2131c59301fa 0x140c38883f3077e 0x94420243718122) (w 0x9bc2ff812904ca 0x24428184dd0876 0xd7e1af83708253 0x13741af845b0251)))) (q (q (q (w 0x1942048c0910a06 0x17fc1378091042e 0x7840f540918212 0x21430841298122) (w 0xb9c33641eb82b6 0xd7e26384e70c92 0xb4c0be81eb0c2d 0x16bc0948359040a)) (q (w 0x4a60848091036a 0x17fc04883910369 0x159404f859a83d7 0x22841da833b096e) (w 0xd7a152c2a50192 0x7ac1ed82a51002 0x17fc273864905ce 0xa9604881b5098e))) (q (q (w 0x8c412981df04c5 0x42430b8505054a 0x7ac26c82170252 0x98e04881b5098e) (w 0x102c026801f00e1 0xcec1b383270a2a 0x4a42e4809b0ffe 0x1a9c0c682330a66)) (q (w 0x6d426381eb09b2 0x13611a85ff0122 0x1c626882e1053d 0x63426388010281) (w 0x2042fe83fc8283 0x4e445584690c7a 0x504104820b112a 0x139c324848d08d2))))) (q (q (q (q (w 0x98c0a38443009a 0x131c0f584d90d4e 0x17242ff8091036a 0x1b44169404d8252) (w 0xbc309404d809a 0x1541b7402f831e 0x95c11e80dc8103 0x76c282810904aa)) (q (w 0x11ec30c40918c2e 0x185c282806b01bb 0x1724048820503c2 0x5fc0bd406b8212) (w 0x4a604e88e88123 0x1452010c0210079 0x4b20a0c34f11a6 0x4b621e84450e62))) (q (q (w 0xd320a3c505052d 0x22fa0bdc87710f6 0x1a9a0bfc13b032e 0x2dc0ca418f8726) (w 0x7f425a878c832b 0x82e108860483d7 0x8f630282110bfd 0x18242d587eb0a9d)) (q (w 0xf3427642638c1a 0x154c2b283b4852f 0xa9625c84e906d2 0x203400f80170539) (w 0x7842e28675030e 0x5e04c84cf08de 0xc941da855f11dd 0x12e415284e90ca2)))) (q (q (q (w 0x235c20a8411002e 0x11bc23681e10d3e 0x7ae09d81ea802f 0x7ac11887a10949) (w 0x744429871683d7 0x6ac34f41d18a02 0x150411b42a5834e 0x17f428c417582ea)) (q (w 0x86410f82b2846f 0x3ec0f081f10196 0xace07d81c10132 0x904159884904a5) (w 0xf424e42b383c2 0x13ec2d782b3040a 0x1c8409f861703b6 0x11dc309847d08c2))) (q (q (w 0x12ec06e42b38c2e 0x184404280dd83c2 0xe9445342b38566 0x3ec137824109e6) (w 0x183c2d784fb0476 0x8ee30b814900d6 0xd6643383d106f1 0xda627984a90e06)) (q (w 0x94a18cc31906b1 0xd660ed80fb0fe2 0xf3c06787610af5 0x7c40382930532) (w 0x137c1fd87db0f8a 0x164c18c84a70876 0xe941f28617083e 0x10c4308429389e6)))))) (q (q (q (q (q (w 0x10bc30983590526 0x183c11d824106d2 0x5240ed82b300d6 0x93a11dc61709f6) (w 0x1d82127c2070fe2 0x1d8c17c85550036 0x184c1bb86ab0f4a 0xc4137842b0c32)) (q (w 0xf8c12783db0b92 0x13cc1d283e50c9e 0x12a412080ff09f6 0x13ec1e5403189f6) (w 0xc612080310c1e 0xe9418c841f0b25 0x183c18a80de849f 0x13ec12084f3049e))) (q (q (w 0x17242d7802e81bf 0xbc06f8030805f 0x156402985208063 0x94c2d280fb0b26) (w 0x1dac30880dd007a 0x22fc05980af0482 0x11dc23e86130276 0x1724017803108c2)) (q (w 0x185c27d85af0476 0xc6084817c805f 0x14e111838b0ddd 0x22940e482eb0429) (w 0x37604e83ad016e 0xb5206fc0b702fd 0xf401081cf00ca 0x2342b54021820a)))) (q (q (q (w 0x1c1c1a3417d872a 0x5fe1d584650506 0x1d620e4c90903c5 0x5ec1c483b307d6) (w 0xccc2e785d30856 0x136416380b7123e 0x13840518787098e 0x162a0bdc5cd0662)) (q (w 0x8c401b81cf8b62 0x1414339864908c2 0xc2425085cb0146 0x96407d856c806f) (w 0x1542bb41e38196 0xcf412e829d0536 0x175415181e30116 0x1c6c2eb84bd04ee))) (q (q (w 0xf6c1b1832b0776 0xd74148836d0912 0xc541ae80a68117 0x22c3cb83c5014f) (w 0x2b41ae829106da 0x238c0a3858a8117 0x1e5a0a3c0ad06ba 0xf140a3836d014e)) (q (w 0xac41dd8226814f 0x1cfc1ae808b014e 0x11ec2ea408b878a 0x215405484bd03c2) (w 0xf141ae85a3124a 0x173411182c4814f 0x12f42ea83410982 0x22c2e9835d014e))))) (q (q (q (q (w 0x65c112803a8117 0x82448f816108d6 0x69c3af40a7816e 0x1dec118867f0406) (w 0xdc0e782250766 0x85c05385d30a0a 0x247c18480b70412 0x29e051808b0b92)) (q (w 0xecc43f818d07d1 0x2d4151849f0762 0x172418480a704fe 0x332053c0a30116) (w 0xc6c0e740a98132 0x14141b983a507ea 0x29c26c8109006e 0x172418480a3098e))) (q (q (w 0x11140bd40378116 0x29c3c383db0f56 0x22c2e483090146 0x22c01b85d28117) (w 0x135c3b4850e806f 0x63443f877f061a 0x1a9c26c82ef0fca 0x3fc25087830b72)) (q (w 0x172c05184c70716 0x81c0e8408b806e 0x162c08285a30ba6 0x9bc2ea40a78102) (w 0x175418280a70116 0xde01b85cb0116 0x1a5a045c31b1235 0x1e1c22286851122)))) (q (q (q (w 0x2d61188660814f 0x17520a3c2fb0921 0x171c04284bb0f96 0x22c40bc417b806e) (w 0x5e20cbc463065a 0x171a0bcc7b3033a 0x1b1a074c03701d2 0x63413d419d84ee)) (q (w 0x73e0f681b0834f 0x74615082db0d8d 0x78e19f8037062d 0x113c137888b0ae5) (w 0x17941c784b7064e 0x122404d86990176 0x173441985d50592 0x7b601b85c702f6))) (q (q (w 0x140c1b9810b0d1d 0xc2c2e580e90b16 0x172417b830705f6 0x17340ad85d503c6) (w 0x7b42e980a302f6 0x17f403f882a81d3 0x1a6402785e5071e 0x174c01b85c70136)) (q (w 0x3a414d82a1005a 0x7b40bd85cd0146 0xdc0bd85cd0592 0xde29a804c805b) (w 0xfc20640a38662 0x59c409802702c6 0x19c0ec807900f6 0x2f406d403f8626))))))) (q (q (q (q (q (q (w 0x1ca403483c901ee 0xac428182530452 0x222c47e40678782 0x5c405780990cce) (w 0x1e2430681d307f6 0x1642034c1e1097a 0x764304874110d6 0x8c403381bb03b6)) (q (w 0x1e2430680690cc2 0x103c08484bd0b56 0x9f448282d280d3 0x140c034804d123e) (w 0x1c3c2c84069897a 0x76c0ec86090312 0x13ac1b583b480f3 0x163c2b282a509ce))) (q (q (w 0x19843bf85b70ec2 0x1e403382310d3e 0x16ac16c83db0eda 0x183410581490212) (w 0x8f4302850305ca 0x143203cc4bd00d2 0xa1c2a6816d1116 0x1ee0f0877f0b6e)) (q (w 0x19c0b2815d084d 0xe14480030212 0xc118807b00f1 0x1a4302823d0416) (w 0xe25e85ab05b2 0xc01680991189 0xfc103400383c2 0xfe0848503090a)))) (q (q (q (w 0x85c01f81890519 0x180c04c85ab03e2 0xe25e81e10006 0x49c0e7851b046d) (w 0x163a01fc26504a2 0x11ac00b814b04ce 0x125c34f877f0e6e 0x10ec11885970922)) (q (w 0x18b40c982f70626 0xdcc40c83f509ba 0x2ec01f863101c2 0xf6c0f88675042e) (w 0x28415481e10a06 0x12ec3c481090782 0xe00180a305b2 0xe7422b87f109b9))) (q (q (w 0x174443c40178a06 0x99425d856080cf 0xcec003800f0016 0x5aa034c373072e) (w 0x14004811700ba 0x95c12982070472 0xfd442684990936 0xf1403480eb09ba)) (q (w 0x1aec10b81190212 0xc28186510142 0x140c00b80670146 0xad200bc4bd0006) (w 0xd6c039803500b6 0xb5c0c980f101e6 0x35c00a80d903aa 0x95c1908207002b))))) (q (q (q (q (w 0x11740c8810907ea 0xeec04484dd05e2 0xc2818011072e 0x16e3288217002e) (w 0x116c16782ed10e9 0x140c02d839d09ba 0x16e3288217067e 0x1761ce882709b9)) (q (w 0x13741fa80150641 0x17400883970112 0xb42818109078a 0x85c02d83ff118a) (w 0xc0f080a10ca2 0x1fc402e4011802e 0x440338109078a 0xe25e80030a06))) (q (q (w 0x247c30640118146 0x17fc11e827d120a 0x140c25e80030022 0x16405c400384de) (w 0x560a085328023 0x10c35d880f007d 0x7841fd817104ca 0xac01986c6807f)) (q (w 0x2bc05985088087 0x25401583d480b7 0x1474291805b0dc2 0xe2c2ab402b919a) (w 0x19e11f860a80bb 0x164a015c1e10055 0x21a034c5910a6a 0x32c2dc804f0ec2)))) (q (q (q (w 0x41412a407381a2 0x12ec45a407983aa 0x183c0a483850a22 0x29400184bd0bfe) (w 0x45203dc4bd0bfe 0x13ec0bb40898446 0x9dc09986e2812b 0x11dc05b84210846)) (q (w 0x2960eb81988147 0x1f6a05cc235102d 0x1ca05ec4470192 0x36607f80d78132) (w 0x159a06dc4bd0ad1 0xc2c140e183f6 0x3c60d0817881d3 0xb203ac09f00e9))) (q (q (w 0x764016409f8396 0x3de0ed802c81e7 0xb208ac4310059 0x8140164117885e) (w 0x5060e6802c824f 0xb20a2c1450059 0x5ac016412f825e 0x3a406d80e0805b)) (q (w 0x159c3e580db8ad2 0x36a070c4c1010a 0x3842b040e98fee 0x36e06d83910d32) (w 0xf3c19482850b01 0x386447827d0436 0x52632281231179 0x63a0a5c8830405)))))) (q (q (q (q (q (w 0xd042b3415d888e 0x1132074c0e901b6 0x163a0b1c33f0422 0x406019827d0202) (w 0x142406580e7125d 0x1892073c0bb00b6 0x11940a341659206 0x20ec20986e0828f)) (q (w 0x1a3a0b3c4b3016e 0x19d20b5c3db0cd2 0x135200ec01f003a 0x5c63ac8443057e) (w 0x24aa0bbc88f09ad 0x139c33586730496 0x5e626383fb0e4a 0x14320bdc78904e9))) (q (q (w 0x15e407d89090eee 0x8c42d6847304a6 0x118417181ab03d2 0x14f446082010406) (w 0x18120c8c13b0912 0xe9439941939182 0x11e20ccc27d03d6 0x17d20d0c117028a)) (q (w 0x42c16041bb8782 0x9dc05688ac8397 0xf0c09d81eb0406 0x2c00380e8839b) (w 0x1c0c1888007801e 0xcac08b80f70a7e 0x1cb4003400b88ee 0x424007c24905e6)))) (q (q (q (w 0xd7400741cf86ba 0x95c0d0803c801f 0xab20d0c12701ee 0x39c28e41d58306) (w 0x134c44d40e7919a 0x2ec2a58821028e 0x18920a3c3910136 0x1e2431241d782f6)) (q (w 0x51c17a41d983f6 0x8820a3c1fb0c46 0x51c30f86350706 0x13ec2fb414783b2) (w 0x19420a3c14703b3 0x6f419d40e781ce 0x51e4408146837b 0x76e00e86830e01))) (q (q (w 0x1e24305805d0335 0x51c30286010c12 0x174110419b83b2 0x1804137860900bb) (w 0x51e0ec81470336 0x51a0cdc7f70c15 0xfc07341479102 0x185c30981db0142)) (q (w 0x78e0a385350c1e 0x78c2448535005d 0x31c0fa41e3828e 0xb0c2be86a9038e) (w 0x145c29d88cf0dfe 0x1540bb8047074e 0xa7c00c80c506ea 0x1804183817f1046))))) (q (q (q (q (w 0x13ec482401984fa 0x17fc13e80190c12 0x660a381e30c0a 0x31613e84fd1209) (w 0x51c00c826b009a 0x14d40fd860e8033 0x2fa0f1c14702ef 0x5fc411829f0192)) (q (w 0xb2a05fc27d060e 0xd3413880bf05ce 0x13dc44782bd0286 0x12c09f873b0e12) (w 0x17fc300827d016e 0x51c26f81e30c0a 0x624473404b8032 0x14d42d581cb00d2))) (q (q (w 0x49c02584fd009a 0x6d200cc1470032 0x2406d404b8f96 0x1892026c00d000a) (w 0x1f2c0eb406983f6 0x3260c384da817f 0x213a026c04d0b55 0xd4a06dc1db060e)) (q (w 0x1d5c14d82770fae 0x1e2431f413f860e 0x4fc1ff80e6828f 0x137c0ed878903de) (w 0x2fc3e5814706c2 0xd44003413f82ee 0x51e23b84fb052e 0x4fe00c8095027d)))) (q (q (q (w 0xbec29282bb0051 0xc9c44f85fd0a1a 0x1d5c31783391116 0x6f40e0402983c2) (w 0xa41ff80e7003e 0x7bc33a863f0176 0xf0c00187cb003f 0xdc20784fd0016)) (q (w 0x51a005c019027e 0x13ec23b81170e06 0x8c352402981ee 0x188c09380850c3a) (w 0x64005802903f6 0x220401b400b82ee 0x4287400b8016 0x1e2403340018a4e))) (q (q (w 0x228a011c00b0c02 0x12bc1ef84d90cbe 0x10dc3bc88f3019e 0x23c37081a30b1e) (w 0x2dc46b860b013a 0x8c2ff820d10b6 0x6420784df03c2 0x66c001800b0c02)) (q (w 0x1e2402e40238016 0x17600586010c12 0x6e2033c02304dd 0x51412180650282) (w 0x82430a40658902 0x1f040e385390a56 0x180c21e87ed0f8e 0x1824042830700ee))))))))) (q (q (q (q (q (q (q (q (w 0x17fc033860b016e 0x8c005860100ba 0xba2033c88100bb 0x3f403385ff016e) (w 0x49c27e81cb0b22 0x8c005804d00ba 0xa600c80290047 0x17fc02ec1170145)) (q (w 0x2c00c80230052 0x663a980568017 0x2c29a878900f5 0xa60ea87ac8047) (w 0x19e44081fb017d 0x8e03380230095 0x12e03481fb02f5 0x3fc02583830d51))) (q (q (w 0x1b94042861c80cf 0x26c38a8391095e 0x8e033804b0046 0x1e4400a812d0191) (w 0x8e4408022802b 0x8c00584350c45 0xf0c3b9866e8097 0x8e011804b07b6)) (q (w 0x8e011803702ee 0x18041b087850d71 0x182430087eb0556 0xde26f80230016) (w 0x16c061851d0c55 0x220401b404b8c76 0x13dc0cc8162806f 0x8c2ff800b0c16)))) (q (q (q (w 0x132445e405b806e 0x136400d80930886 0x14c044829500fa 0x182402d82230716) (w 0x2c0f0879f0c02 0x14e01b80230bfe 0x8c029826f0c15 0x7240a680aa80a7)) (q (w 0x3fc05b8045019e 0x18042ff86090016 0x1e440118053006e 0x79c0ba40458016) (w 0x242a029c2030402 0x6fc0e28053029e 0x137c30080b7008a 0xdc2ff800b0c12))) (q (q (w 0x13c2011c6d10046 0x9041eb802309f6 0x14d40118489005e 0x13640c684d4806f) (w 0xf0c3a981cc808b 0x14e01184f90016 0x6626f87eb0031 0x12c33185a50b21)) (q (w 0xabc11583ff0322 0x137c19f82630032 0x8c27d8489009a 0x66005813b006e) (w 0x181400c81990bfd 0x1804005802309f6 0x660118095006e 0x13601b80530c09))))) (q (q (q (q (w 0x2dc452814b0325 0x13ec09d804d0bfe 0x6400586050046 0x9041e5400b806e) (w 0x8c17f800a806f 0x2b405a400b8032 0x3a200cc4f106ae 0x1600680050012)) (q (w 0x120a004c4f7036d 0xb42006c09f0482 0xd402a859f020a 0x9dc01c828f053e) (w 0xd6a01ac625060e 0x243128035122e 0x188a006c7f7001a 0x240068035848a))) (q (q (w 0x206c0b986a88013 0xcfc31280ff0606 0x2425e82d909be 0x12f401a87f70016) (w 0x13f400c40098016 0x2c004800d86ba 0x2342004c00b0682 0x16dc06d40198206)) (q (w 0x21b201ac77f0d3e 0x118424a819f0052 0xd412084df09ea 0x914004840f060e) (w 0x1892004c00b097a 0x2c25e80090fee 0x2a004c00b001a 0x932004c0090682)))) (q (q (q (w 0x3cc0828065007a 0xe60028241024e 0x1b82004c5bd0011 0x5bc36f403d8ec2) (w 0xa2a029c30d009b 0x26004830701fe 0x2402dc4bd0c7d 0x12f431240098016)) (q (w 0x7643fb800b0012 0x2a2004c00b0682 0x34004406580b2 0xf5c00583410016) (w 0x361c2860c8013 0x147c26b881f03c9 0x1d41d787e5046e 0xa640694067808e))) (q (q (w 0x1712034c3e505f2 0x28406883f700ce 0x1f0c2a5406780d2 0x11c1fb8067001a) (w 0x2404c80d1009e 0x3406b860c801b 0xa94275400d8012 0x118c01a4067846a)) (q (w 0x32034c4330466 0x9c206400d81fe 0x9e22a812f014a 0x55a03ac4350019) (w 0x6ec003407b8f66 0x1f627f811101da 0x22626b8761019d 0x6b2028c26700a1)))))) (q (q (q (q (q (w 0x24e11a81a51162 0x1354192825f0ae9 0xa7a04fc3370676 0x1411c40338066) (w 0x29600287168147 0x1162054c0050909 0x1408940ab800a 0x2fe00281ae816b)) (q (w 0x82018c0050061 0x1403c4021800a 0x30e00281a080f3 0x55a002c0050395) (w 0x20d2064c13701e2 0x1a069c6010692 0x47c07740078732 0xe4c153806509de))) (q (q (w 0x1b4490406586fe 0x100c248849708d6 0x1bcc313406d824a 0x8d409540d78c1a) (w 0x143c019820081b7 0x8d4297876109ae 0x7840348307006a 0x76c03480da8067)) (q (w 0x3fc0394069806a 0xc1c0ea803280e7 0x7ca019c08f013a 0xc1c01981d500d2) (w 0x1a606e885a8067 0x130431680330c61 0x130430e403383c2 0xec01e40338066)))) (q (q (q (w 0xa940cf88b8807b 0x190418380350052 0xf4297402981b2 0x207421f866c806b) (w 0x19c3cc836b0832 0x61c10c80350172 0x216c05d81f31116 0x189c04c803583c2)) (q (w 0xa601980290c46 0xce0f082a50125 0x17fa014c02910d9 0xf6006806903f6) (w 0x3401e80d70c35 0xc940a9403d8052 0x2ac19c8301074a 0xac009801d00a2))) (q (q (w 0x1b3401a860f030e 0x189c1a485350ca2 0x78401e86230c02 0x22e2009c02906c2) (w 0x23f200ec2a50d7a 0x7543d685b70efe 0xc1c0ed801d10da 0x1d2a00ec0d90c82)) (q (w 0x6c047880d0316 0x6e0f0869b03e2 0x222c1fd84cd05f9 0xc0424984510d0a) (w 0x2040c281c705f6 0x144c29b852f125a 0x118c21981e103a6 0x74c29781f90fee))))) (q (q (q (q (w 0x118c219892d03c2 0xa40c188d88053 0x74c00dc4330036 0x74311862708c6) (w 0x1e2009c01303c2 0x2a4114822f0146 0xa64818012803b 0x2bc05981290e85)) (q (w 0x7843fd85c50cea 0x26406680990236 0x189c009802b80b2 0x83c40b40138052) (w 0x13c0584029837e 0xd604c884501a2 0xf600484bd0c31 0x3fc0098023006a))) (q (q (w 0x8fc009802300b6 0xc340b683a0806b 0x183c0f0885b016e 0xca41db40518012) (w 0x20ec1a682fb0602 0x1b840d18101053e 0x2dc46b808f018e 0x188c26f805110b6)) (q (w 0xd400980090c1e 0x9e417d87a280a3 0x19603280f880b7 0x14402d82750c4a) (w 0x188c00980090c1e 0x1be40b84051806a 0x195c0a188210652 0x2dc46b81671076)))) (q (q (q (w 0x9d4312806784fa 0x14431180090c1e 0x1b82009c0350026 0x1cfc05680cb03ee) (w 0xc3218033078a 0x1a019c30d0382 0xa4408580631252 0xd7400186370b3e)) (q (w 0xcc003c2f70616 0x31c03686748067 0xa6c0ff829f0466 0x249431780ad04ee) (w 0x190c1e284c10e7e 0x4c00381e10006 0x7a003c0130066 0x4c001860b078a))) (q (q (w 0xc30c4007800e 0x1e0098007003f 0x190a019c0030025 0x1fdc01980070056) (w 0x6e231801a800f 0xbec18082df0d19 0x6c0cb82350172 0x6e003801307b6)) (q (w 0x190a015c0030c15 0x4c00d80338006 0x434019401b8fee 0x1fdc00d80070026) (w 0x8c3fb803c800f 0x1bdc42d8007800e 0x247c321401b800e 0x1c009801b0006))))))) (q (q (q (q (q (q (w 0x216c02d80648047 0x4c01183db00ce 0xda011c099000e 0x6a019c46109fa) (w 0x1c0118013018a 0x1fdc31f40078132 0x1e00380130006 0x4e25e80d90c49)) (q (w 0x6e300800d0bfd 0x362ca800d0b25 0x28c069837301d5 0x140425d877b0c3a) (w 0x28400380730c4a 0x20400682170036 0x36009801b0ca2 0x1aa009c0170c6d))) (q (q (w 0x6e2448505039e 0x672011c007001a 0x18bc016835b0082 0x1a7c01380ad0266) (w 0x94c11880a303fe 0x1aec1e282170232 0x5c01586690ca2 0x7841ed850501ee)) (q (w 0x7c0118013022e 0xada006c00d000e 0xbc30d40138012 0x4e24480130047) (w 0x183431380750c35 0x190a009c0130016 0x4c00f8009002e 0x1862006c007001a)))) (q (q (q (w 0x32009c6430012 0x60c459400d922a 0x79404e80c10412 0x5642fc841b0272) (w 0x187437881210ff6 0x3402c89031202 0x9e00380170976 0xb601381650019)) (q (w 0x73c10b86510c15 0xcd42828669014a 0x9c30c802d07b6 0x32013c00d000e) (w 0x363fb80271232 0x2d2013c505039d 0x1d84445861d022a 0x1dec297823103fe))) (q (q (w 0x85c10f8219003a 0x26404081f10b2a 0x364312850103c2 0x74c26f840f000e) (w 0x95a00ec00d03c2 0x85c08a8253016a 0x182c01f86510c5e 0x103c00b801b0cd2)) (q (w 0x3dc28283db09be 0x5e00e800d000e 0x23ba00dc39b00f9 0x41412982311012) (w 0x171405782170a2a 0x1684023804f03c2 0x3fc00c80cb01a2 0x2400186270132))))) (q (q (q (q (w 0x4c011815101ee 0x340038489002e 0x141c07040178fee 0x1f34165401984fa) (w 0x195c38484e50652 0x2dc46b81671076 0x122448f888f04fa 0x5e0068007002e)) (q (w 0x8c004800304b5 0x1af40ba401d8912 0x4c46a80570366 0x46c3b18059003a) (w 0x5c0068007021a 0x3400b84090132 0x3600f860e800f 0x1842009c02b0c01))) (q (q (w 0xaa00bc6310012 0x9d40068535097a 0x7e005860c803b 0x158a016c06b0c1d) (w 0xa6a017c3b31056 0x21201ac2e109a2 0x1c0184037800e 0xf623181608063)) (q (w 0x6cc06481810105 0xfe02c813b0d56 0x123400a84390645 0xae41b2821d0916) (w 0x19fc324835f07d6 0x164263832f0052 0x6a444c4015800e 0x110c0c74041816e)))) (q (q (q (w 0x1c27e8004808f 0x1463f3854a800b 0xd0202bc00704dd 0x1c157405b800e) (w 0x196003834280c7 0x9c202fc00700bd 0x1c05f4067800e 0x86003802080d3)) (q (w 0x30a035c007024d 0x1c025406d800e 0x1e00380388097 0x12dc0f3804b048d) (w 0xc201cc1fd0406 0x4401f404b80d6 0x1dec010808a8023 0xe3423340218636))) (q (q (w 0x11c42c080510fce 0xe2028c139026a 0x55c0aa87990302 0x1c433f864900a2) (w 0x1414010403980b2 0x19b434a86728043 0x27a028c38d06f6 0x8d402880450136)) (q (w 0x22aa01cc0710072 0x26c1c886bf06ce 0x1adc0af4075814e 0x1f6057816880f3) (w 0x1d200ac059002a 0x1c426380290a86 0x224043402980b2 0x23403985b9012e)))))) (q (q (q (q (q (w 0xd7a039c0ff00e6 0x180203ac0f50f9e 0x1d7a039c07300b6 0x2063248673046a) (w 0x155410e80d50425 0x238c02687610a66 0x11bc401812301fa 0x1dac08e83fb007e)) (q (w 0x164038815b0276 0xfe1fd878d0502 0x70a026c1fb00e5 0x8d4126852f01f6) (w 0xc9407b835f0462 0x85c112826d0c46 0xe440ad87ff0f62 0x18943e7809b0dfa))) (q (q (w 0x1cc035804d0c3a 0x18a041c057006e 0x942994085806e 0x135425b85150806) (w 0x24bc19d822504da 0xe443ff87b106ce 0x1894263809b0dfa 0x15c01b80850c3a)) (q (w 0x392012c0730106 0x223c0a440738356 0x9ca041c13d07f6 0x96026802500b6) (w 0x13601b862f0006 0x18b4013c0270049 0x440254085806e 0x184431680850c06)))) (q (q (q (w 0xe2008c037004a 0x180c084806d00b2 0x443148505004e 0x131c316802507b6) (w 0x4601b8611009a 0x44018819500d5 0xdc3168025009a 0x19a41e2801a8023)) (q (w 0xf6c009835d001e 0x20b2007c0250a0a 0xdcc1aa81b100c2 0x74417b871d02d6) (w 0xc02580590f3a 0x94282800f04ca 0x8cc0bc400f8022 0x2f401283db06be))) (q (q (w 0x4e1fd831f098e 0x19ca00dc04b0049 0xd7c013c0730cda 0x941ed839306fe) (w 0xd3c03d40318022 0x1d8c029808d0a66 0x1ed201cc0590ab2 0xc6c0ef80210462)) (q (w 0xe407e8591009b 0x1a9c02287b10876 0xf1428281cf0062 0x6c02c8071098e) (w 0x42029c00f004a 0x3e00780531066 0xe9407e804d0b25 0x1ec421d80810072))))) (q (q (q (q (w 0xfc01886a7008a 0x131c016805900e2 0x941ed8505001a 0x142006c00f0022) (w 0x17c11a8013006a 0x182403a80f504ca 0x441ed806b00b6 0x3401280030c7e)) (q (w 0x3d43e78026801f 0x1c402d860900ea 0x441ed800f00b2 0x3401280030c7e) (w 0x143409d87f2801b 0xea007c10f02ae 0x138c100831f123a 0x8d411984b70966))) (q (q (w 0x4424f883b069a 0x19a009c00d016e 0x2440514027803a 0x17bc1d280210462) (w 0x1bdc47180970b3e 0xf6c00e80b701be 0x3400d8025067e 0x860ca800c803b)) (q (w 0xb600680830021 0xc3c06683450f45 0x157416680fd01c6 0x1554298857f02fa) (w 0x941ed82a70aa2 0x984038802d098e 0xb6006801100b2 0x6e00d80210039)))) (q (q (q (w 0x4c00082e10aa9 0x5740208437009e 0x2dc47d891f03ba 0xb4006801b0022) (w 0x340ee80b711f6 0xc317400d8036 0x1fc2334011806e 0x12cc202844102a6)) (q (w 0x26c1be838f0bca 0x16c01587570d32 0xf6c008800d0006 0x22aa008c037004a) (w 0x1a9c05d821700f2 0x4241c8809b05ea 0x180c012806b001a 0xdc00884c700b6))) (q (q (w 0x4c0ad800c8027 0x16c30140138022 0x8cc00a401b806e 0x941ed801b0052) (w 0x4e0098011001a 0x4c006815b0021 0x941ed80268023 0x2009c011067e)) (q (w 0x1042aa8437009e 0x2dc47d803d008e 0x4c008800d005e 0x40ca80128003) (w 0x16c00f40018022 0x460fd800d8002 0x3402582dd0c81 0x4431380030c86)))))))) (q (q (q (q (w 0x4601b80010c62 0x13ec067805500c9 0x8c31680b701fe 0x4e00080370012) (w 0x17439d80690b31 0x18d200ac06b09f6 0x1c484831d0032 0x1dc00a859d01fe)) (q (w 0x8c0358013016e 0x4e00080110012 0xf9c1c5805700cd 0xc1c008800901fe) (w 0x1cec30f40138026 0x24011804b012a 0x5600080110ee6 0x2dc00288e30b39))) (q (q (w 0x8c03580150c46 0x400980110012 0x200c1348048802b 0x223c3ed822d04fa) (w 0x6621e83fb1226 0x1e9c0d384b50695 0x6e000843d0d82 0x164c18580330921)) (q (w 0x5c307843d000a 0x5e01b80010012 0x2dc00288e30b2d 0x187a002c0370c3a) (w 0x238c2ca8019000e 0x5c00286d1016e 0x44004806b004e 0x18c2002c0150026)))) (q (q (q (w 0x401b805b0016 0x189c29a8062800f 0xdc002800d0002 0x3a004c05b0016) (w 0x14d435881570086 0x1c2f981d100fa 0x4002800d00b2 0x30400d400f806e)) (q (w 0x3c0378131020e 0xc8c0e882a707de 0x190c02c87cf01ea 0x2400183db0be6) (w 0x4002800d000e 0x2d800b006e 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h27 h28 h33 h36 h44 h52 h53 h60 h64 h79 h91 h96 h100 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755137 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2551,Z4115⟩,⟨(R u1 Z408 1),(R u36 Z1775 36),Z2850,(R u1 Z408 1)⟩,⟨(R u14 Z792 14),(R u36 Z2023 36),(R u96 Z3305 96),(R u14 Z792 14)⟩,⟨(R u21 Z1077 21),Z2340,Z3825,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z62 65),Z1518,(R (R Z2641 u113 113) u123 123),Z4136⟩,⟨(R u12 Z475 12),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2906,(R u12 Z475 12)⟩,⟨Z898,(R Z2060 u100 100),Z3495,Z898⟩,⟨(R u21 Z1133 21),(R Z2379 u78 78),Z3917,(R u21 Z1133 21)⟩⟩,⟨⟨Z141,(R u96 (R u79 Z1589 79) 96),Z2766,Z4164⟩,⟨(R u12 Z566 12),(R u37 Z1908 37),(R u122 (R u121 Z2980 121) 122),(R u12 Z566 12)⟩,⟨(R u27 Z956 27),Z2181,Z3610,(R u27 Z956 27)⟩,⟨Z1192,Z2413,Z4016,Z1192⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u36 Z1724 36),Z2806,(R (R Z326 u5 5) u15 15)⟩,⟨(R u14 Z683 14),(R u37 Z1969 37),Z3225,(R u14 Z683 14)⟩,⟨Z1024,(R (R (R Z2275 u76 76) u100 100) u124 124),Z3703,Z1024⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4042,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1449 21),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4120⟩,⟨(R u65 Z437 65),Z1808,Z2859,(R u65 Z437 65)⟩,⟨(R u96 (R u79 Z813 79) 96),(R u36 Z2029 36),Z3317,(R u96 (R u79 Z813 79) 96)⟩,⟨(R u21 Z1082 21),(R u14 Z2344 14),Z3899,(R u21 Z1082 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u96 Z1530 96),(R (R Z2646 u113 113) u123 123),Z4141⟩,⟨Z495,(R u101 Z1889 101),Z2910,Z495⟩,⟨Z904,(R u57 Z2076 57),Z3505,Z904⟩,⟨(R u21 Z1143 21),Z2385,Z3995,(R u21 Z1143 21)⟩⟩,⟨⟨(R u36 Z151 36),(R u96 Z1640 96),Z2771,(R u36 Z151 36)⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R Z1931 u166 166),(R u57 Z3111 57),(R (R (R u12 Z587 12) u44 44) u140 140)⟩,⟨Z989,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3639,Z989⟩,⟨(R Z1206 u32 32),(R u79 Z2417 79),Z4024,(R Z1206 u32 32)⟩⟩,⟨⟨(R u79 Z346 79),(R u36 Z1728 36),Z2814,(R u79 Z346 79)⟩,⟨(R u14 Z689 14),(R u37 Z1974 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u14 Z689 14)⟩,⟨Z1036,(R u37 Z2287 37),Z3756,Z1036⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2472,Z4048,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1461 21),Z2607,Z4125⟩,⟨(R u12 Z463 12),(R Z1815 u100 100),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u12 Z463 12)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2045,Z3322,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1106 85),(R u14 Z2348 14),Z3907,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1553,Z2686,Z4147⟩,⟨(R u12 Z516 12),(R u101 Z1895 101),(R u57 Z2925 57),(R u12 Z516 12)⟩,⟨Z923,Z2117,Z3522,Z923⟩,⟨(R u85 Z1159 85),Z2394,Z4000,(R u85 Z1159 85)⟩⟩,⟨⟨(R u36 Z157 36),(R u96 Z1655 96),(R Z2778 u53 53),(R u36 Z157 36)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u101 Z1935 101),Z3158,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z1001,Z2205,Z3661,Z1001⟩,⟨(R u96 Z1217 96),(R u79 Z2424 79),Z4029,(R u96 Z1217 96)⟩⟩,⟨⟨(R Z375 u136 136),Z1756,(R Z2829 u53 53),(R Z375 u136 136)⟩,⟨(R u79 Z762 79),(R u101 Z1987 101),(R (R Z3260 u123 123) u125 125),(R u79 Z762 79)⟩,⟨(R u21 Z1046 21),(R (R Z2325 u105 105) u125 125),Z3811,(R u21 Z1046 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2483,Z4086,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u14 Z1506 14),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4131⟩,⟨(R u14 (R u12 Z471 12) 14),(R u36 Z1831 36),Z2897,(R u14 (R u12 Z471 12) 14)⟩,⟨Z883,Z2053,Z3328,Z883⟩,⟨Z1128,Z2366,Z3911,Z1128⟩⟩,⟨⟨(R u65 Z127 65),(R u96 (R u79 Z1582 79) 96),(R u101 (R u85 Z2742 85) 101),Z4155⟩,⟨(R u27 Z528 27),(R u101 (R Z1904 u69 69) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u27 Z528 27)⟩,⟨(R u27 Z944 27),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3546,(R u27 Z944 27)⟩,⟨Z1180,(R Z2408 u15 15),Z4008,Z1180⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u101 (R u65 Z1692 65) 101),Z2794,(R u36 (R u12 Z161 12) 36)⟩,⟨(R u79 Z660 79),Z1958,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u79 Z660 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R Z2220 u105 105) u123 123),Z3670,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1225 96),(R u79 Z2428 79),Z4037,(R u96 Z1225 96)⟩⟩,⟨⟨Z403,(R u36 Z1770 36),Z2839,Z403⟩,⟨(R u79 Z775 79),(R u36 Z2016 36),Z3298,(R u79 Z775 79)⟩,⟨(R u85 Z1068 85),(R u14 Z2333 14),Z3820,(R u85 Z1068 85)⟩,⟨(R u27 Z1353 27),Z2487,Z4096,(R u27 Z1353 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2560,Z4116⟩,⟨(R u1 Z415 1),Z1782,Z2855,(R u1 Z415 1)⟩,⟨(R u12 Z795 12),Z2025,(R u96 Z3306 96),(R u12 Z795 12)⟩,⟨(R u21 Z1078 21),Z2341,Z3854,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u14 Z1519 14),(R (R Z2642 u113 113) u123 123),Z4137⟩,⟨(R u14 Z476 14),(R u37 Z1873 37),Z2907,(R u14 Z476 14)⟩,⟨Z899,(R u57 Z2067 57),Z3498,Z899⟩,⟨(R u21 Z1140 21),(R Z2380 u78 78),Z3982,(R u21 Z1140 21)⟩⟩,⟨⟨(R u36 Z148 36),(R u79 Z1599 79),Z2767,Z4167⟩,⟨(R u12 Z567 12),(R u37 Z1910 37),(R u122 (R u121 Z2981 121) 122),(R u12 Z567 12)⟩,⟨Z959,Z2183,Z3613,Z959⟩,⟨Z1194,Z2414,Z4017,Z1194⟩⟩,⟨⟨(R u79 Z331 79),(R u36 Z1725 36),Z2811,(R u79 Z331 79)⟩,⟨(R u14 Z684 14),(R u37 Z1970 37),Z3231,(R u14 Z684 14)⟩,⟨Z1029,Z2276,Z3752,Z1029⟩,⟨(R u57 Z1242 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4043,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1452 21),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4122⟩,⟨Z459,Z1811,Z2862,Z459⟩,⟨(R u96 Z823 96),(R u36 Z2030 36),Z3318,(R u96 Z823 96)⟩,⟨(R u21 Z1083 21),(R u14 Z2345 14),Z3900,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1537 96),Z2674,Z4143⟩,⟨Z505,(R u101 Z1890 101),Z2911,Z505⟩,⟨Z906,(R u57 Z2080 57),Z3517,Z906⟩,⟨(R u21 Z1144 21),Z2387,Z3996,(R u21 Z1144 21)⟩⟩,⟨⟨(R u36 Z154 36),(R u96 Z1641 96),(R Z2774 u53 53),(R u36 Z154 36)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u101 Z1932 101),(R u57 Z3112 57),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨Z990,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3641,Z990⟩,⟨(R u96 Z1213 96),(R u79 Z2418 79),Z4025,(R u96 Z1213 96)⟩⟩,⟨⟨Z353,Z1729,Z2815,Z353⟩,⟨(R (R u14 Z692 14) u142 142),(R Z1983 u167 167),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R u14 Z692 14) u142 142)⟩,⟨Z1038,(R u37 Z2290 37),Z3769,Z1038⟩,⟨Z1288,Z2475,Z4049,Z1288⟩⟩⟩,⟨⟨⟨Z35,(R Z1470 u157 157),Z2610,Z4126⟩,⟨(R u14 Z465 14),(R u36 Z1819 36),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u14 Z465 14)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2046,Z3323,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1110 85),(R u14 Z2349 14),Z3908,(R u85 Z1110 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u27 Z1566 27),(R (R Z2697 u100 100) u124 124),Z4149⟩,⟨(R u27 (R u12 Z520 12) 27),(R u101 Z1896 101),(R u57 Z2926 57),(R u27 (R u12 Z520 12) 27)⟩,⟨Z936,Z2135,Z3524,Z936⟩,⟨(R u85 Z1166 85),Z2399,Z4001,(R u85 Z1166 85)⟩⟩,⟨⟨(R u12 Z158 12),(R u96 Z1656 96),Z2790,(R u12 Z158 12)⟩,⟨Z618,(R u101 Z1938 101),Z3178,Z618⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R Z2217 u105 105) u123 123),Z3663,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1219 96),Z2425,Z4030,(R u96 Z1219 96)⟩⟩,⟨⟨Z400,(R Z1760 u100 100),(R Z2830 u53 53),Z400⟩,⟨(R u79 Z764 79),(R u101 Z1996 101),(R Z3261 u125 125),(R u79 Z764 79)⟩,⟨(R u21 Z1049 21),Z2329,Z3813,(R u21 Z1049 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2484,Z4088,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1507,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4132⟩,⟨(R u14 (R u12 Z472 12) 14),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2901,(R u14 (R u12 Z472 12) 14)⟩,⟨Z894,Z2057,Z3384,Z894⟩,⟨Z1129,Z2367,Z3913,Z1129⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1583 96),Z2753,Z4159⟩,⟨(R u27 Z532 27),Z1905,(R u122 (R u121 Z2977 121) 122),(R u27 Z532 27)⟩,⟨(R u27 Z945 27),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3547,(R u27 Z945 27)⟩,⟨Z1182,Z2409,Z4010,Z1182⟩⟩,⟨⟨Z179,(R u101 (R u65 Z1698 65) 101),Z2796,Z179⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 Z1959 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R Z669 u69 69) u78 78)⟩,⟨Z1019,(R (R Z2222 u105 105) u123 123),Z3689,Z1019⟩,⟨(R u96 Z1226 96),Z2435,Z4039,(R u96 Z1226 96)⟩⟩,⟨⟨Z404,(R u36 Z1771 36),Z2840,Z404⟩,⟨Z777,(R u36 Z2017 36),(R u96 Z3299 96),Z777⟩,⟨(R u85 Z1073 85),Z2335,Z3821,(R u85 Z1073 85)⟩,⟨(R u27 Z1358 27),(R u57 Z2490 57),Z4100,(R u27 Z1358 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u96 Z1431 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4117⟩,⟨(R Z429 u137 137),Z1785,Z2856,(R Z429 u137 137)⟩,⟨(R u96 (R u79 Z811 79) 96),Z2026,(R u96 Z3310 96),(R u96 (R u79 Z811 79) 96)⟩,⟨(R u21 Z1080 21),(R u14 Z2342 14),Z3866,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z66 65),(R u14 Z1520 14),(R Z2643 u113 113),Z4139⟩,⟨(R u14 Z478 14),(R u37 Z1875 37),Z2908,(R u14 Z478 14)⟩,⟨Z901,(R u57 Z2070 57),Z3500,Z901⟩,⟨(R u21 Z1141 21),Z2382,Z3983,(R u21 Z1141 21)⟩⟩,⟨⟨(R u12 Z149 12),(R u96 Z1634 96),Z2768,(R u12 Z149 12)⟩,⟨(R u12 Z570 12),(R u37 Z1911 37),(R u122 (R u121 Z2982 121) 122),(R u12 Z570 12)⟩,⟨Z969,Z2188,Z3632,Z969⟩,⟨Z1195,(R u79 Z2415 79),Z4021,Z1195⟩⟩,⟨⟨(R u79 Z334 79),(R u36 Z1726 36),Z2812,(R u79 Z334 79)⟩,⟨(R u14 Z685 14),(R u37 Z1971 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u14 Z685 14)⟩,⟨Z1033,(R u37 Z2278 37),Z3753,Z1033⟩,⟨(R u57 Z1245 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4045,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1456 21),(R Z2590 u113 113),Z4123⟩,⟨(R u14 (R u12 Z460 12) 14),(R Z1813 u100 100),Z2863,(R u14 (R u12 Z460 12) 14)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2031,Z3319,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1085 21),Z2346,Z3901,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1539 96),Z2677,Z4144⟩,⟨Z512,(R u101 Z1892 101),(R u57 Z2923 57),Z512⟩,⟨Z908,(R u57 Z2083 57),Z3519,Z908⟩,⟨(R Z1154 u151 151),Z2388,Z3997,(R Z1154 u151 151)⟩⟩,⟨⟨(R u12 Z155 12),(R u96 Z1653 96),(R Z2776 u53 53),(R u12 Z155 12)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u101 Z1933 101),(R u57 Z3117 57),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z992,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3644,Z992⟩,⟨Z1214,Z2420,Z4026,Z1214⟩⟩,⟨⟨Z370,Z1732,Z2823,Z370⟩,⟨(R u79 Z751 79),(R u101 Z1985 101),(R (R Z3258 u123 123) u125 125),(R u79 Z751 79)⟩,⟨Z1040,(R Z2299 u173 173),Z3773,Z1040⟩,⟨Z1305,Z2476,Z4082,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1487 85),Z2613,Z4128⟩,⟨Z469,(R u36 Z1822 36),(R (R (R Z2884 u52 52) u64 64) u184 184),Z469⟩,⟨(R u85 (R u65 Z862 65) 85),Z2051,Z3325,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1111 85),Z2356,Z3909,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u27 Z1571 27),(R (R Z2699 u100 100) u124 124),Z4150⟩,⟨(R u12 Z521 12),(R u101 Z1898 101),(R u57 Z2927 57),(R u12 Z521 12)⟩,⟨(R u27 Z941 27),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3525,(R u27 Z941 27)⟩,⟨(R u85 Z1168 85),(R Z2404 u15 15),Z4002,(R u85 Z1168 85)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u96 Z1657 96),Z2792,(R u36 (R u12 Z159 12) 36)⟩,⟨(R u14 Z628 14),(R u101 Z1940 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u14 Z628 14)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z2218 u105 105),Z3665,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1222 96),(R u79 Z2426 79),Z4032,(R u96 Z1222 96)⟩⟩,⟨⟨Z401,(R Z1761 u100 100),(R Z2832 u53 53),Z401⟩,⟨(R u79 Z772 79),(R u101 Z1997 101),(R (R Z3263 u123 123) u125 125),(R u79 Z772 79)⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),Z2330,Z3816,(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2485,Z4090,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u14 Z1510 14),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4133⟩,⟨(R u12 Z473 12),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2902,(R u12 Z473 12)⟩,⟨Z896,(R Z2058 u100 100),Z3488,Z896⟩,⟨(R u21 Z1130 21),Z2369,Z3914,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 (R u79 Z1587 79) 96),Z2764,Z4161⟩,⟨(R u79 Z551 79),(R u37 Z1906 37),(R u122 (R u121 Z2978 121) 122),(R u79 Z551 79)⟩,⟨Z946,(R Z2165 u105 105),Z3551,Z946⟩,⟨Z1188,Z2411,Z4013,Z1188⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1712,Z2797,(R (R Z189 u76 76) u100 100)⟩,⟨(R u14 Z674 14),(R u37 Z1960 37),(R Z3208 u125 125),(R u14 Z674 14)⟩,⟨Z1020,Z2250,Z3690,Z1020⟩,⟨Z1227,Z2437,Z4040,Z1227⟩⟩,⟨⟨Z405,(R u36 Z1773 36),Z2841,Z405⟩,⟨(R u14 (R u12 Z788 12) 14),Z2019,(R u96 Z3300 96),(R u14 (R u12 Z788 12) 14)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u14 Z2336 14),Z3823,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R Z2511 u33 33) u53 53),Z4102,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z1444 u76 76) u91 91) u124 124),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4119⟩,⟨(R u65 Z434 65),(R Z1791 u33 33),Z2858,(R u65 Z434 65)⟩,⟨(R u79 Z812 79),(R u36 Z2028 36),(R Z3311 u124 124),(R u79 Z812 79)⟩,⟨(R u21 Z1081 21),Z2343,Z3868,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u96 Z1527 96),(R (R Z2644 u113 113) u123 123),Z4140⟩,⟨Z479,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2909,Z479⟩,⟨Z903,(R u57 Z2074 57),Z3501,Z903⟩,⟨(R u21 Z1142 21),Z2383,Z3984,(R u21 Z1142 21)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u96 Z1637 96),Z2770,(R u36 (R u12 Z150 12) 36)⟩,⟨(R u12 Z576 12),(R u37 Z1913 37),(R u57 Z3106 57),(R u12 Z576 12)⟩,⟨(R Z983 u91 91),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3635,(R Z983 u91 91)⟩,⟨(R Z1203 u32 32),Z2416,Z4023,(R Z1203 u32 32)⟩⟩,⟨⟨(R u79 Z335 79),(R u36 Z1727 36),Z2813,(R u79 Z335 79)⟩,⟨(R u14 Z687 14),(R u37 Z1972 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u14 Z687 14)⟩,⟨Z1035,(R u37 Z2281 37),Z3755,Z1035⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4046,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1458 21),Z2594,Z4124⟩,⟨(R u12 Z462 12),(R Z1814 u100 100),Z2875,(R u12 Z462 12)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2035,Z3321,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1105 85),(R u14 Z2347 14),Z3905,(R u85 Z1105 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1541 96),Z2680,Z4146⟩,⟨(R u27 (R u12 Z515 12) 27),(R u101 Z1894 101),(R u57 Z2924 57),(R u27 (R u12 Z515 12) 27)⟩,⟨Z922,(R Z2086 u33 33),Z3521,Z922⟩,⟨(R u85 Z1156 85),Z2390,Z3998,(R u85 Z1156 85)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u96 Z1654 96),(R Z2777 u53 53),(R u36 (R u12 Z156 12) 36)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u101 Z1934 101),(R u57 Z3118 57),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨Z995,Z2201,Z3651,Z995⟩,⟨(R u96 Z1216 96),(R u79 Z2421 79),Z4027,(R u96 Z1216 96)⟩⟩,⟨⟨Z373,(R Z1737 u33 33),Z2824,Z373⟩,⟨(R u79 Z759 79),(R u101 Z1986 101),(R (R Z3259 u123 123) u125 125),(R u79 Z759 79)⟩,⟨Z1041,(R u101 Z2304 101),Z3810,Z1041⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2482,Z4084,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1500,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4129⟩,⟨(R u14 (R u12 Z470 12) 14),(R u36 Z1825 36),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2052,Z3327,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1112 85),Z2358,Z3910,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1577 u15 15) u32 32),(R u101 (R u85 Z2736 85) 101),Z4152⟩,⟨(R u27 (R u12 Z522 12) 27),(R u101 Z1901 101),(R u57 Z2928 57),(R u27 (R u12 Z522 12) 27)⟩,⟨Z943,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3545,Z943⟩,⟨(R u85 Z1170 85),(R Z2406 u15 15),Z4004,(R u85 Z1170 85)⟩⟩,⟨⟨(R u36 Z160 36),(R u96 Z1658 96),Z2793,(R u36 Z160 36)⟩,⟨(R u79 Z657 79),(R u101 Z1941 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u79 Z657 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R Z2219 u105 105) u123 123),Z3668,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1223 96),(R u79 Z2427 79),Z4033,(R u96 Z1223 96)⟩⟩,⟨⟨Z402,Z1765,Z2837,Z402⟩,⟨(R u79 Z774 79),Z2011,(R u96 Z3294 96),(R u79 Z774 79)⟩,⟨(R u85 Z1064 85),Z2332,Z3817,(R u85 Z1064 85)⟩,⟨(R Z1335 u89 89),Z2486,Z4094,(R Z1335 u89 89)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u14 Z1517 14),Z2626,Z4134⟩,⟨(R u12 Z474 12),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2903,(R u12 Z474 12)⟩,⟨Z897,(R Z2059 u100 100),Z3491,Z897⟩,⟨(R u21 Z1131 21),Z2372,Z3916,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1588 96),Z2765,Z4163⟩,⟨(R u79 Z556 79),(R u37 Z1907 37),(R u122 (R u121 Z2979 121) 122),(R u79 Z556 79)⟩,⟨(R u27 Z954 27),Z2170,Z3609,(R u27 Z954 27)⟩,⟨Z1189,(R u79 Z2412 79),Z4014,Z1189⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u36 Z1723 36),Z2802,(R (R Z298 u69 69) u78 78)⟩,⟨(R u14 Z677 14),(R u37 Z1961 37),Z3211,(R u14 Z677 14)⟩,⟨Z1022,(R (R (R Z2273 u76 76) u100 100) u124 124),Z3701,Z1022⟩,⟨(R u96 Z1228 96),Z2439,Z4041,(R u96 Z1228 96)⟩⟩,⟨⟨Z406,(R u36 Z1774 36),Z2849,Z406⟩,⟨(R u14 (R u12 Z790 12) 14),(R u36 Z2022 36),Z3304,(R u14 (R u12 Z790 12) 14)⟩,⟨Z1076,(R u14 Z2339 14),Z3824,Z1076⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2541,Z4114,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
