import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2625307 : Store4 := (node (node (node (node (node (lf 57349) (lf 17114325179) (lf 7584161893) (lf 15033172035)) (node (lf 1812127763) (lf 1053962173398220994) (lf 9445818464107210014928) (lf 1812127763)) (node (lf 88253503491431971867082756) (lf 531476438915366934) (lf 141304291885280) (lf 88253503491431971867082756)) (node (lf 7583703087) (lf 15101321435) (lf 3309947) (lf 7583703087))) (node (node (lf 2483134469) (lf 811075) (lf 893035) (lf 125358553464916)) (node (lf 152833659912198) (lf 6375989319) (lf 549504032302579762) (lf 152833659912198)) (node (lf 1384489) (lf 6241869907) (lf 3277083) (lf 1384489)) (node (lf 132503030800529) (lf 53332689952801) (lf 1597475) (lf 132503030800529))) (node (node (lf 4765048839) (lf 5839118407) (lf 110016824868412175078228012) (lf 126458870415456)) (node (lf 414364153214615564) (lf 5436465169) (lf 8523833435) (lf 414364153214615564)) (node (lf 8560118009301034123400) (lf 6510321749) (lf 3309873) (lf 8560118009301034123400)) (node (lf 12752191654) (lf 6913040483) (lf 16912449571) (lf 12752191654))) (node (node (lf 756683911430455428) (lf 57179973926980) (lf 140203907735783) (lf 16107044971)) (node (lf 1335331) (lf 5839167571) (lf 69826438225983) (lf 1335331)) (node (lf 3020201997) (lf 1008927827197329612) (lf 3211601) (lf 3020201997)) (node (lf 8389107771) (lf 130857454854342) (lf 12080144436) (lf 8389107771)))) (node (node (node (lf 1106053) (lf 4228358193) (lf 7047258153) (lf 15435874371)) (node (lf 5704425491) (lf 7315529805) (lf 9445818464106941382832) (lf 5704425491)) (node (lf 125906229469349) (lf 122060287959238) (lf 3227907) (lf 125906229469349)) (node (lf 7583703085) (lf 140202833862863) (lf 98965710602256) (lf 7583703085))) (node (node (lf 10000343173) (lf 5704884293) (lf 1941739) (lf 131955623329876)) (node (lf 118757994430600) (lf 7449731087) (lf 1876181) (lf 118757994430600)) (node (lf 468400752277372964) (lf 14967087323) (lf 3309861) (lf 468400752277372964)) (node (lf 3557187603) (lf 53332622835744) (lf 14228414548) (lf 3557187603))) (node (node (lf 11208351879) (lf 5839052807) (lf 9298240007368015970476) (lf 138553498501216)) (node (lf 122056529363086) (lf 7584096337) (lf 68727732019293) (lf 122056529363086)) (node (lf 10994736881380318609442) (lf 68725718556749) (lf 3178821) (lf 10994736881380318609442)) (node (lf 1515689) (lf 486445941139456068) (lf 11274838056) (lf 1515689))) (node (node (lf 11745239183) (lf 647245) (lf 8855513644349823500462) (lf 17046683755)) (node (lf 811043) (lf 5839151123) (lf 572024230268092478) (lf 811043)) (node (lf 15906250925) (lf 1826911) (lf 3309923) (lf 15906250925)) (node (lf 499757) (lf 1908841) (lf 123157382692916) (lf 499757)))) (node (node (node (lf 1335431) (lf 4161241120) (lf 860201) (lf 1925315)) (node (lf 5704687637) (lf 7315496973) (lf 974931) (lf 5704687637)) (node (lf 56627600613383) (lf 14899929286) (lf 3318163) (lf 56627600613383)) (node (lf 62125695639569) (lf 14967070935) (lf 123154966773776) (lf 62125695639569))) (node (node (lf 11074183301) (lf 6778560517) (lf 62129722662989) (lf 125358687682646)) (node (lf 1270064576834265106) (lf 16040730831) (lf 974951) (lf 1270064576834265106)) (node (lf 97318121824421) (lf 53332555817045) (lf 3309863) (lf 97318121824421)) (node (lf 32988906012708) (lf 141302345474257) (lf 15301640227) (lf 32988906012708))) (node (node (lf 2751537159) (lf 98531217821735768159698950) (lf 62129856897071) (lf 15772450916)) (node (lf 270353) (lf 132506252353743) (lf 68727664902236) (lf 270353)) (node (lf 1925295) (lf 123709890978005) (lf 3342663) (lf 1925295)) (node (lf 8254890043) (lf 1062977070777794724) (lf 123156577386536) (lf 8254890043))) (node (node (lf 1187857) (lf 1679555) (lf 62129856946225) (lf 1187857)) (node (lf 29140078370853) (lf 50583239802900) (lf 140754602934462) (lf 29140078370853)) (node (lf 4228243495) (lf 69825498701911) (lf 3342701) (lf 4228243495)) (node (lf 68723570810925) (lf 57731273498665) (lf 15772057652) (lf 68723570810925)))) (node (node (node (lf 873787397950718084) (lf 1597507) (lf 132506789388457) (lf 17046683715)) (node (lf 12147925125) (lf 1695823) (lf 1007667) (lf 12147925125)) (node (lf 11342766215) (lf 15101272277) (lf 3211543) (lf 11342766215)) (node (lf 132503030849681) (lf 17114587351) (lf 11274616867) (lf 132503030849681))) (node (node (lf 2617319431) (lf 125908377247941) (lf 68726792429645) (lf 131955757547606)) (node (lf 6241394709) (lf 16040714383) (lf 7986798679) (lf 6241394709)) (node (lf 128105521225897) (lf 6241869909) (lf 3244331) (lf 128105521225897)) (node (lf 846777897163456660) (lf 9445746397716005191840) (lf 1335403) (lf 846777897163456660))) (node (node (lf 11342520455) (lf 1035941177349128326) (lf 69826438291503) (lf 15435915366)) (node (lf 1319057) (lf 123709085556881) (lf 1153060608667254972) (lf 1319057)) (node (lf 3288703013) (lf 139103322218709) (lf 3260747) (lf 3288703013)) (node (lf 499771) (lf 4353927054535982596134) (lf 15771959336) (lf 499771))) (node (node (lf 7674638256168252833928) (lf 1794255) (lf 508967238281003056) (lf 7674638256168252833928)) (node (lf 55528088969221) (lf 1761367) (lf 141304359002337) (lf 55528088969221)) (node (lf 12819226767) (lf 12913288357932669026382) (lf 3342703) (lf 12819226767)) (node (lf 8523341883) (lf 860263) (lf 14227767363) (lf 8523341883))))) (node (node (node (node (lf 155653) (lf 1564847) (lf 62129454227497) (lf 15033983072)) (node (lf 3422740499) (lf 1679437) (lf 9445818464107210014896) (lf 3422740499)) (node (lf 88255274378863047984037892) (lf 531472590289027094) (lf 141304291786976) (lf 88255274378863047984037892)) (node (lf 62125695688721) (lf 123710025162959) (lf 9663963152) (lf 62125695688721))) (node (node (lf 2483200005) (lf 1614019) (lf 909419) (lf 126458065109076)) (node (lf 14563942549) (lf 7449731143) (lf 2072805) (lf 14563942549)) (node (lf 22542605918217) (lf 8255152219) (lf 3326235) (lf 22542605918217)) (node (lf 797232803100295312) (lf 53332555735073) (lf 1335363) (lf 797232803100295312))) (node (node (lf 9597689991) (lf 6912860231) (lf 139104396091621) (lf 15033262176)) (node (lf 414364152811913228) (lf 6510223437) (lf 8523833403) (lf 414364152811913228)) (node (lf 8560118009301034107016) (lf 68725987057741) (lf 3326257) (lf 8560118009301034107016)) (node (lf 1556646) (lf 106993846205060452603936802) (lf 16912769148) (lf 1556646))) (node (node (lf 9887797121270329483268) (lf 57179302821896) (lf 140203907735759) (lf 16108052592)) (node (lf 303139) (lf 6107603027) (lf 572024230805094494) (lf 303139)) (node (lf 7315234853) (lf 1135030266232520916) (lf 3211615) (lf 7315234853)) (node (lf 4094074925) (lf 130857454854310) (lf 13087703092) (lf 4094074925)))) (node (node (node (lf 1335429) (lf 4228358177) (lf 925801) (lf 15436636262)) (node (lf 46732801122323) (lf 6241755205) (lf 9445818463007429755056) (lf 46732801122323)) (node (lf 8412526040113556504708) (lf 14899937495) (lf 3252619) (lf 8412526040113556504708)) (node (lf 62125695672337) (lf 15101321423) (lf 13087408144) (lf 62125695672337))) (node (node (lf 11074084997) (lf 6778626117) (lf 1958123) (lf 138552693194836)) (node (lf 118759605141652) (lf 4058707078566841466894) (lf 1876149) (lf 118759605141652)) (node (lf 468396903785332744) (lf 14832853147) (lf 3326245) (lf 468396903785332744)) (node (lf 1482805) (lf 53332488618016) (lf 14362632278) (lf 1482805))) (node (node (lf 13356032135) (lf 6912794631) (lf 1957999) (lf 139653010145376)) (node (lf 122058542678170) (lf 6510223377) (lf 68727732019261) (lf 122058542678170)) (node (lf 1417379) (lf 6241820749) (lf 3227973) (lf 1417379)) (node (lf 12416622761) (lf 486445941139456036) (lf 13087604776) (lf 12416622761))) (node (node (lf 13892722831) (lf 745549) (lf 9372026984762365821102) (lf 17047576702)) (node (lf 1351843) (lf 1744981) (lf 572022031244836926) (lf 1351843)) (node (lf 3288719399) (lf 53332690034775) (lf 3342691) (lf 3288719399)) (node (lf 8389107757) (lf 62129454243941) (lf 125356405981236) (lf 8389107757)))) (node (node (node (lf 1597575) (lf 34088887386144) (lf 132506789404901) (lf 16107724912)) (node (lf 46732801122309) (lf 14027432133) (lf 974899) (lf 46732801122309)) (node (lf 10846892702916925472774) (lf 123709622509781) (lf 3326211) (lf 10846892702916925472774)) (node (lf 7583703057) (lf 17114587355) (lf 15771762704) (lf 7583703057))) (node (node (lf 13221666949) (lf 55531042086981) (lf 62129722662957) (lf 126458199326806)) (node (lf 119859250946194) (lf 14027448463) (lf 974935) (lf 119859250946194)) (node (lf 101716705222823) (lf 68725987057755) (lf 3326247) (lf 101716705222823)) (node (lf 32988906012692) (lf 123709890896033) (lf 15302156388) (lf 32988906012692))) (node (node (lf 2751537157) (lf 127008023109831) (lf 69826572574799) (lf 131956697071716)) (node (lf 6509830161) (lf 123709085573265) (lf 68727664902204) (lf 6509830161)) (node (lf 1925307) (lf 139103322218715) (lf 3162443) (lf 1925307)) (node (lf 12819325083) (lf 1892455) (lf 125355600674856) (lf 12819325083))) (node (node (lf 114908697059465) (lf 1794253) (lf 62129722695729) (lf 114908697059465)) (node (lf 55528357437477) (lf 46734747664404) (lf 1153061708313116862) (lf 55528357437477)) (node (lf 7449468967) (lf 69825498701903) (lf 3211631) (lf 7449468967)) (node (lf 8389107765) (lf 7584161895) (lf 131953475846196) (lf 8389107765)))) (node (node (node (lf 1409359877) (lf 565315) (lf 128108541542568) (lf 17047249022)) (node (lf 14295408773) (lf 5436465223) (lf 811091) (lf 14295408773)) (node (lf 15503532199) (lf 123159866687700) (lf 3227927) (lf 15503532199)) (node (lf 97318390276241) (lf 1843297) (lf 11275624488) (lf 97318390276241))) (node (node (lf 4764803079) (lf 954875284410613892) (lf 68726792429613) (lf 138552827412566)) (node (lf 6241624097) (lf 1712209) (lf 8523849851) (lf 6241624097)) (node (lf 6789194545579406164104) (lf 8389369947) (lf 3260715) (lf 6789194545579406164104)) (node (lf 12819308711) (lf 9445746397716005126304) (lf 1925283) (lf 12819308711))) (node (node (lf 9731907717) (lf 5436399685) (lf 69826438094895) (lf 15772467302)) (node (lf 1843361) (lf 132506252353681) (lf 2089087) (lf 1843361)) (node (lf 4094042157) (lf 139103322218701) (lf 3293515) (lf 4094042157)) (node (lf 8389107771) (lf 4353900032388126785574) (lf 131952670539816) (lf 8389107771))) (node (node (lf 1204243) (lf 1925327) (lf 508967238012370992) (lf 1204243)) (node (lf 29140078338053) (lf 52232641372183) (lf 141304358904033) (lf 29140078338053)) (node (lf 16040452239) (lf 12913288357382577635406) (lf 3252619) (lf 16040452239)) (node (lf 8523341871) (lf 7047274537) (lf 14228676692) (lf 8523341871))))) (node (node (node (node (lf 155655) (lf 17114325167) (lf 860261) (lf 15301640259)) (node (lf 1220629) (lf 5436448837) (lf 8892402629997261095088) (lf 1220629)) (node (lf 88255274414894044026257412) (lf 531476438915268630) (lf 141304157569248) (lf 88255274414894044026257412)) (node (lf 3288703017) (lf 140202833862871) (lf 10939924496) (lf 3288703017))) (node (node (lf 4630683653) (lf 1630403) (lf 876643) (lf 14227955796)) (node (lf 14563844233) (lf 5302181903) (lf 2072789) (lf 14563844233)) (node (lf 26940786663433) (lf 6376087635) (lf 3195173) (lf 26940786663433)) (node (lf 1080961229026328744) (lf 53332622934096) (lf 1597603) (lf 1080961229026328744))) (node (node (lf 11208302727) (lf 5302181895) (lf 132507057823917) (lf 15772418144)) (node (lf 414364153214566412) (lf 7583965261) (lf 114248139091603012690067514) (lf 414364153214566412)) (node (lf 385069) (lf 6510321741) (lf 3277119) (lf 385069)) (node (lf 12416622761) (lf 1876069) (lf 17046986878) (lf 12416622761))) (node (node (lf 112161729912964) (lf 57179973926920) (lf 140203907735727) (lf 16912449643)) (node (lf 319523) (lf 5704933395) (lf 572024230805094462) (lf 319523)) (node (lf 7315365933) (lf 1135030266232520908) (lf 3318163) (lf 7315365933)) (node (lf 499765) (lf 127558852591782) (lf 116560312827956) (lf 499765)))) (node (node (node (lf 1597573) (lf 4228259873) (lf 7584161833) (lf 1925187)) (node (lf 3556941829) (lf 7315497029) (lf 1007735) (lf 3556941829)) (node (lf 1368103) (lf 14497276102) (lf 3260675) (lf 1368103)) (node (lf 3288670225) (lf 17114603743) (lf 116557896908816) (lf 3288670225))) (node (node (lf 13221568645) (lf 6778691653) (lf 1941613) (lf 139652204838996)) (node (lf 118759605141640) (lf 14027448519) (lf 1745077) (lf 118759605141640)) (node (lf 468400752277372936) (lf 122060556427418) (lf 3211559) (lf 468400752277372936)) (node (lf 33538661834773) (lf 141302345490649) (lf 15033172003) (lf 33538661834773))) (node (node (lf 891803995215036551) (lf 56630687948871) (lf 69826572574823) (lf 126459138850916)) (node (lf 122058542678158) (lf 7583965201) (lf 68727731888189) (lf 122058542678158)) (node (lf 1925293) (lf 8389369941) (lf 3342661) (lf 1925293)) (node (lf 1531963) (lf 468429893160960036) (lf 116559507521576) (lf 1531963))) (node (node (lf 13892706439) (lf 12175328519692063703106) (lf 9372022478413690945710) (lf 138554572243056)) (node (lf 1368227) (lf 51132995510293) (lf 140754603065566) (lf 1368227)) (node (lf 4228259887) (lf 69825498701915) (lf 3178861) (lf 4228259887)) (node (lf 1024061) (lf 7047274597) (lf 126455917625396) (lf 1024061)))) (node (node (node (lf 1335443) (lf 4161142816) (lf 128108608659625) (lf 16912449603)) (node (lf 12147925139) (lf 14832771277) (lf 1007715) (lf 12147925139)) (node (lf 10847144907794593103878) (lf 14564384981) (lf 3350935) (lf 10847144907794593103878)) (node (lf 91882494582086001678942224) (lf 140202699579599) (lf 138548129792016) (lf 91882494582086001678942224))) (node (node (lf 1105927) (lf 55531042021381) (lf 68727060930637) (lf 14362173526)) (node (lf 4093911067) (lf 14966972615) (lf 8523800679) (lf 4093911067)) (node (lf 97318121824393) (lf 6510321755) (lf 3162411) (lf 97318121824393)) (node (lf 29140413874196) (lf 9445746397716005191888) (lf 15435874339) (lf 29140413874196))) (node (node (lf 2751602697) (lf 1035945575865442498) (lf 69826572574767) (lf 138553766936676)) (node (lf 794657) (lf 132505178595473) (lf 68727664771132) (lf 794657)) (node (lf 1053944579064430754) (lf 139103053766869) (lf 3195211) (lf 1053944579064430754)) (node (lf 1548349) (lf 61029808136231) (lf 126455112319016) (lf 1548349))) (node (node (lf 7674566190327676371080) (lf 1925325) (lf 62129722499121) (lf 7674566190327676371080)) (node (lf 29139809902597) (lf 50583239688212) (lf 140203706269886) (lf 29139809902597)) (node (lf 7449600047) (lf 69825364451415) (lf 3244399) (lf 7449600047)) (node (lf 8389107757) (lf 7584161895) (lf 138550545711156) (lf 8389107757)))) (node (node (node (lf 2483101701) (lf 581699) (lf 131957033566376) (lf 117661971955796)) (node (lf 14295670933) (lf 6376005711) (lf 811059) (lf 14295670933)) (node (lf 15503515783) (lf 1794139) (lf 3277079) (lf 15503515783)) (node (lf 132503030833321) (lf 53332690051153) (lf 12080021539) (lf 132503030833321))) (node (node (lf 2617434119) (lf 1026932878448541828) (lf 110016382146554406048989228) (lf 139652339056726)) (node (lf 6241624085) (lf 6510223439) (lf 8389615707) (lf 6241624085)) (node (lf 8560118009301034123428) (lf 53332555767885) (lf 3309867) (lf 8560118009301034123428)) (node (lf 1556664) (lf 9445746397715736690848) (lf 16107044899) (lf 1556664))) (node (node (lf 11342520453) (lf 4765294601) (lf 110620845065368920025317422) (lf 138553901154406)) (node (lf 15100813457) (lf 1080987069898670284) (lf 69827243663455) (lf 15100813457)) (node (lf 3288702989) (lf 139103053717709) (lf 3342667) (lf 3288702989)) (node (lf 4094124085) (lf 4353927054535982366758) (lf 138549740404776) (lf 4094124085))) (node (node (lf 1543675923) (lf 1794243) (lf 508966138500743216) (lf 1543675923)) (node (lf 55528894341157) (lf 531476438915366982) (lf 141304224686305) (lf 55528894341157)) (node (lf 1450033) (lf 123710025195735) (lf 3187075) (lf 1450033)) (node (lf 1432213954964701230) (lf 7047274537) (lf 14362001475) (lf 1432213954964701230))))) (node (node (node (node (lf 9518817198302440767492) (lf 2089151) (lf 7047258153) (lf 15302418532)) (node (lf 3556941843) (lf 6241787981) (lf 9445818464107209818288) (lf 3556941843)) (node (lf 125905692598437) (lf 122610110881991) (lf 3195139) (lf 125905692598437)) (node (lf 3288702993) (lf 15101321431) (lf 92368640737296) (lf 3288702993))) (node (node (lf 4630814725) (lf 1613893) (lf 1007723) (lf 15772319828)) (node (lf 101165808386184) (lf 7449862223) (lf 2072757) (lf 101165808386184)) (node (lf 26940786647049) (lf 4501428942933745877018) (lf 3227941) (lf 26940786647049)) (node (lf 3959857203) (lf 53332622934048) (lf 14227767331) (lf 3959857203))) (node (node (lf 13355786375) (lf 6912925767) (lf 139104396091597) (lf 131956428636256)) (node (lf 14966841505) (lf 5436448785) (lf 2072701) (lf 14966841505)) (node (lf 483373) (lf 8389402717) (lf 3350935) (lf 483373)) (node (lf 1515701) (lf 59930162274341) (lf 98967321215016) (lf 1515701))) (node (node (lf 9731956871) (lf 57179973910536) (lf 140203773452495) (lf 16913358972)) (node (lf 417827) (lf 6107619411) (lf 572024230804963390) (lf 417827)) (node (lf 7315234829) (lf 1135030266232471756) (lf 3342687) (lf 7315234829)) (node (lf 8389107765) (lf 130857387475110) (lf 117659824472116) (lf 8389107765)))) (node (node (node (lf 1204359) (lf 4161241136) (lf 7584161833) (lf 1597547)) (node (lf 5704425477) (lf 7315628109) (lf 974947) (lf 5704425477)) (node (lf 56628003282983) (lf 122060287959238) (lf 3293443) (lf 56628003282983)) (node (lf 7583703081) (lf 140202699612375) (lf 117657408552976) (lf 7583703081))) (node (node (lf 10000375941) (lf 5704818693) (lf 68727060930661) (lf 123159664394326)) (node (lf 972878685320413320) (lf 14966989007) (lf 1040503) (lf 972878685320413320)) (node (lf 468400752277356552) (lf 1810525) (lf 3227943) (lf 468400752277356552)) (node (lf 29140480991253) (lf 123709890961617) (lf 15033720928) (lf 29140480991253))) (node (node (lf 1122313) (lf 56630687883271) (lf 62129856897103) (lf 15301697636)) (node (lf 1318945) (lf 101553901350691461298487312) (lf 68726792364093) (lf 1318945)) (node (lf 1433763) (lf 8389369933) (lf 3211591) (lf 1433763)) (node (lf 4228358203) (lf 486445941139210276) (lf 117659019165736) (lf 4228358203))) (node (node (lf 927837190414786694) (lf 1695949) (lf 1974385) (lf 139654889193596)) (node (lf 1351717) (lf 50583239802948) (lf 140754603065534) (lf 1351717)) (node (lf 7449485359) (lf 53332690001999) (lf 3309933) (lf 7449485359)) (node (lf 4094074925) (lf 7047274597) (lf 12080472116) (lf 4094074925)))) (node (node (node (lf 1597587) (lf 4026925088) (lf 132506789404841) (lf 16913031292)) (node (lf 14295408787) (lf 15906480325) (lf 1007699) (lf 14295408787)) (node (lf 11745435815) (lf 15101272279) (lf 3326221) (lf 11745435815)) (node (lf 132503030849705) (lf 14967038159) (lf 139647641436176) (lf 132503030849705))) (node (node (lf 1543577607) (lf 97926681115943859833552900) (lf 68727060930605) (lf 15772336214)) (node (lf 4093911061) (lf 16040714439) (lf 8523800663) (lf 4093911061)) (node (lf 128104984289447) (lf 68725718605909) (lf 3195179) (lf 128104984289447)) (node (lf 32988905898004) (lf 8302034753247350751392) (lf 15436374118) (lf 32988905898004))) (node (node (lf 9731907719) (lf 963883583311200390) (lf 69826438291535) (lf 139653278580836)) (node (lf 6509830161) (lf 132506252353741) (lf 68726725247036) (lf 6509830161)) (node (lf 1417261) (lf 123709890928845) (lf 3244363) (lf 1417261)) (node (lf 4094124085) (lf 4353927054535982596166) (lf 11275165736) (lf 4094124085))) (node (node (lf 7674638256168252850312) (lf 1695939) (lf 508967238281003088) (lf 7674638256168252850312)) (node (lf 55528894308389) (lf 990910679573102740) (lf 141304359002353) (lf 55528894308389)) (node (lf 11745419407) (lf 69825364418639) (lf 3285391) (lf 11745419407)) (node (lf 1564735) (lf 62129454243881) (lf 139650057355316) (lf 1564735)))) (node (node (node (lf 4630585349) (lf 680003) (lf 1925227) (lf 123159530176596)) (node (lf 954862087049461892) (lf 7449747535) (lf 679987) (lf 954862087049461892)) (node (lf 8486285992611741450374) (lf 6376104027) (lf 3293463) (lf 8486285992611741450374)) (node (lf 132503030833297) (lf 53332690051105) (lf 12080930868) (lf 132503030833297))) (node (node (lf 4764917767) (lf 1630279) (lf 110016824881924623630434348) (lf 125359358771296)) (node (lf 270233571573268492) (lf 7583965263) (lf 8389615675) (lf 270233571573268492)) (node (lf 8560081976655523119240) (lf 68725987057749) (lf 3326251) (lf 8560081976655523119240)) (node (lf 1507494) (lf 9445746396616225063072) (lf 16107462768) (lf 1507494))) (node (node (lf 11342585993) (lf 5436399625) (lf 110621361578709332567638062) (lf 139653412798566)) (node (lf 15100813457) (lf 1008921229322190992) (lf 69827243663423) (lf 15100813457)) (node (lf 7315267629) (lf 9298167940976811344076) (lf 3178833) (lf 7315267629)) (node (lf 68723570860085) (lf 131407277777095) (lf 139649252048936) (lf 68723570860085))) (node (node (lf 1812111379) (lf 1925339) (lf 141303419314353) (lf 1812111379)) (node (lf 55528894275589) (lf 423386199232135190) (lf 141304291885296) (lf 55528894275589)) (node (lf 3288719401) (lf 140202833862875) (lf 3219847) (lf 3288719401)) (node (lf 1564859) (lf 7584161893) (lf 14362894422) (lf 1564859))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbf2262c4270989 0x12ec2734671848e 0x19d617083008ce7 0x19de248849709cd) (w 0xbfe182849105fd 0xbfa182c3950611 0x11342724491848e 0x124c24f83008cf3)) (q (w 0x19f617082f08cf7 0x2b233fc4bb09a9 0xf041eb468181b6 0x1a162bf85548d07) (w 0x1a1e2e683190ba1 0xf32344c2070381 0x81c0de468b8936 0x1a3e25d84e28d1b))) (q (q (w 0x138a348c3870615 0x1a5617e8693892e 0x28234bc4af09c9 0x7dc10a45198a32) (w 0x1446288851e8d33 0x147e25384a50bc9 0x156a34dc4af09cd 0x524136853d0aca)) (q (w 0xa9415486948d3b 0xaa60fb81bc854b 0x14fe0a485150a7d 0x13234ac2e105e5) (w 0x12741e6469f8232 0x1a8e1cc830a8d43 0x171a28dc57b0a35 0x175a352c1c70392)))) (q (q (q (w 0x8040aa46a78392 0x1aa61e083cc8403 0x139a355c387061d 0x72434046ad8982) (w 0x1ac624f82f28d5f 0xef229ec53d0291 0x11b2359c0db071a 0x11341eb46b5856e)) (q (w 0x3b40df46b78782 0xd1c0f984d48d73 0x1af607b81b68d77 0x6ca35fc1f30361) (w 0x1a142b946c1893e 0x1b1622e86c384da 0x14e4363c57b0a11 0x1b1c2ab46c9800e))) (q (q (w 0x1352363c26d000e 0x12541e546cb83da 0x12dc1b882fc8d9b 0x144e28a85128d9f) (w 0xbbc28ac49b0791 0x1b4e07b81288da3 0x12ec26846d58806 0x1b6604882f08daf)) (q (w 0x10241e646db8682 0xb241d546dd81ee 0x12240b484808dbf 0x1b860f3821682d3) (w 0xbba371c43709a5 0x142400346e5845a 0x127c17845098a16 0x8b42f5450b836a))))) (q (q (q (q (w 0x1ba629f85788dcf 0x1392375c28d09a1 0x1b240a446ed83ee 0x1bbe16583aa8d93) (w 0xf2229cc5390291 0x155c13646f1892a 0x1bce24b84d48aaf 0x100413046f585de)) (q (w 0x126427346f7845a 0x1bee1a082f08df3 0x13d237ec341074d 0x7e437443938726) (w 0x138c273817508ba 0x1bfe21784d08dd3 0x4aa380c20709e9 0x1352381c0f70812))) (q (q (w 0x1c1e0d987058932 0x1c2621b81f109a5 0xdec13686850ac5 0x1a1611382f686f7) (w 0x7cc385c34d09a9 0x6d424e83ca8e1b 0x1c461a6867c8e1f 0x1a403b47138122)) (q (w 0x1c5622684e280d3 0x11ea38bc34d05e1 0xe342784719889a 0x1c761e083d88e37) (w 0x6fa385c4bb0e15 0xadc235471f8096 0x115c22c869c88d7 0x1c8e24d83da8e43)))) (q (q (q (w 0x2b2392c32f0769 0x12541eb4727808a 0x1cae16883bc8e53 0xe0e16883830779) (w 0x134a396c1f30e15 0x10bc1e7472f885e 0x2b401480aa8e63 0x15416682668e67)) (q (w 0xf0412383da8e6b 0x91c39183028e6f 0x1cee25786728e73 0x6e239ec3130615) (w 0xbf2014c0290056 0x1cfe123802b8e46 0x1d06314844d0c45 0x19d23a1c2470605))) (q (q (w 0x113434746758966 0x144e28980068e8b 0x6fa3a3c41307c9 0x91c1ee4749823a) (w 0x80610282008e97 0x1c2a102c2cd0e31 0xe14185470b83aa 0x1d360fb81c08e33)) (q (w 0x113423c474f821a 0x1d4e22584f48ea3 0x3323aac1ed0cfd 0x5de10181c102ee) (w 0x1cda3abc3c107b5 0x24438b47378972 0x1d6611686548e2f 0x11a2236c42b08d9)))))) (q (q (q (q (q (w 0x89412a44698856 0x966112825884ab 0x8ea12bc22504ad 0x88c11e423b8446) (w 0x47e076811e847b 0x42a224c4290891 0x10ac35a410b81d6 0x1d6e0e3868c8d6b)) (q (w 0x1102235c42b08d5 0x108421f44418842 0x10f6210843c887f 0x452089c0e50225) (w 0x86c11b411581ca 0x94610e8250846f 0x117a080c0e30201 0x108c22e445f8846))) (q (q (w 0xf0e21283c288bb 0x412081c0e30205 0xfbc39b410581c6 0x1d7625c86708e6f) (w 0xa923afc4b50cf1 0x108c39042a586ee 0x8161fa82048e43 0x1a3a1c4b90e85)) (q (w 0x141c003450f8a1e 0x1e28680068a0f 0x522286c5350291 0x14ec0a445358a6e) (w 0x14de2a9826c8293 0x9b229dc55504d9 0x156c13645538ab2 0x9b62ae826c8aab)))) (q (q (q (w 0xf0a2acc56b0785 0x160426243c38ad2 0x14362be850c898b 0x149229bc57d0a6d) (w 0x15fc28345258afe 0x14d62bf85348a0f 0x149a29dc57f0a75 0x15ec29745278af6)) (q (w 0x152e2bd854a8a5f 0x522003c577000d 0x15dc2a941498aee 0x143e2b2850e8aa7) (w 0x14aa2aac5650aa9 0x151c291452b8a8e 0x14ce2a385328a47 0x150a28bc5470a2d))) (q (q (w 0x184400c45438a8e 0x9de13b80188a8f 0x62111c2230031 0x183c00c455b8b42) (w 0x86610c80188abb 0x62112c2250031 0x9f400c427184e2 0x15962e5801884fb)) (q (w 0x622b4c6070031 0x185c00c456b8bf6 0x15ee30d80188aef 0x622bec6130031) (w 0x182c00c457f8bfe 0x168630180188b03 0x622e5c5e30031 0x5c14040198b16))))) (q (q (q (q (w 0x162e2d28280802f 0xa02006c00d0501 0x16ec2c540138026 0x151e2dd85468503) (w 0x1572070c0e10ab5 0x168c10c455b8b72 0x156607485588433 0x15921e1c0e90785)) (q (w 0x16cc2b4455d8b36 0x15a62d4856a8acb 0x15ea2b5c5c30aed 0x16fc2be45778b8a) (w 0x15f62d5857e8af7 0x16822bfc5b70b01 0x167c2e545818b5e 0x662c280188b17))) (q (q (w 0x1cd2152c4b70549 0x3dc3874585881e 0x3dc35081b08b43 0x6a40d386c88b4b) (w 0x6dc0d980f50b77 0x178e0f282168b97 0x4a2fdc11b07c9 0x6f22ffc37f0712)) (q (w 0x24417946038402 0x182e12385ec8c0f 0xbfc17482490a11 0x11342f6460f8602) (w 0x101432b46118be6 0x185e20285ea8c27 0xf8a30dc4050ca9 0x1064230870f8236)))) (q (q (q (w 0x1d8607b81b08e6b 0x1b1a3b1c72f0932 0x99a363c2e505c6 0x3bc1e647658592) (w 0xbbc042849b0372 0x1ac40d9476785ea 0x43c08886c88d63 0x1ab61b686ac821f)) (q (w 0x11e2364c18f042d 0x4a23b4c4210846 0xeaa3b5c0e501c6 0x15bc220476d8682) (w 0xcc417744418aaa 0x1dc61b683a68edf 0xe6427a47738662 0x1dc619a87708eeb))) (q (q (w 0x15da3bbc1e9042d 0x1de6335800d0026 0x108421384d30cc9 0x1df621384d08ef7) (w 0x7843bfc4bf09a9 0x5b40b784e48f03 0x87c10d82ee8f07 0x5b40b784ea8f0b)) (q (w 0x14dc2b6843e8f0f 0x10840af82890f13 0x1e2621087888f17 0x13b23c6c5370abd) (w 0x81c278478f89ee 0x1e4e21283ca8f23 0x1df23cac4f709e1 0x56c26b477d8842))))))) (q (q (q (q (q (q (w 0x10e411986d08f2f 0xa1437884d08f33 0xfc1ed479b8872 0x1e7e1e083ca8f3b) (w 0x1e8615082a707ad 0x12223cec03d0f39 0xf041e4448988c2 0xa2c14783ce8f47)) (q (w 0x109c21184e2879f 0x7e4261869a8f4b 0x1ea6256862a8f4f 0x1eae25883c10f39) (w 0x8423abc4b10ead 0xa7c27141d983b2 0x1e4a3d6c3730752 0x56c26947938842))) (q (q (w 0x7e410847af8876 0x1bc637884d28f63 0x1ebe21d86cd0f5d 0x3400b80130ac9) (w 0x1e5e0af87968f67 0x4b23d4c4a70f51 0x70a3dac1c3021a 0x7b410b47b7823a)) (q (w 0xa1414486d08f73 0x15d62ba845c8f77 0x1ef621084250791 0x3023dfc4c309c9) (w 0x4340e147c18162 0x15542b7843c8f87 0x1f1e216848a8f8b 0xf8a3e4c4bd09a9)))) (q (q (q (w 0x76c3d847cb88c2 0x5fc0c2853c8f63 0x1f3e0fd82148f9b 0x5c00680130af9) (w 0x12d422e47d18c6e 0x7f23e9c4e709d2 0x80427841fd8a8a 0x7e426187d28a8b)) (q (w 0x1f4e29d869d0ae6 0x13a23eac2e305dd 0xd92274c4eb091a 0xd1c1d3436584f2) (w 0x1b2e1a386ca89d7 0x1f5e1b9836d0aa9 0x1f661b9836d0aad 0x1de23b7c2e30edd))) (q (q (w 0x18b23bcc66b002e 0x75437a47db8732 0x10bc36847dd8ece 0x14ac08047df867e) (w 0x8ac21c83c88203 0x1f8e3c285f88fc3 0xf5a3f2c04f027d 0x117a3f3c29f0536)) (q (w 0x92c08945738ae6 0xe3e1c783088fd3 0x125427a844b07b1 0x134a3f5c4b109aa) (w 0xadc12c47ed83ce 0x9cc1b143df87be 0x1474050427386ce 0x35437e4363800e))))) (q (q (q (q (w 0x3240bc806e86cf 0x12d43a2406f8196 0x5e627e84808197 0x1bc23a2c22d0fb9) (w 0x8b413146f1885e 0x1a4618b86908fbb 0x1bc23f7c42d07a1 0xb241d446f183ce)) (q (w 0xc2c15a82588fe3 0x90c1eb47f3861a 0xfe42ea47f5889e 0x704086802a8fef) (w 0xfe4259873b03ee 0x8b43b3402b848e 0x1fee20585da8ff3 0x19ca3fec4050e89))) (q (q (w 0xaec24347ff896e 0x1e22401c42d1003 0xa94155480582c6 0xaae2298241054b) (w 0xf3238ac4b50e29 0x14541794807845a 0x202611682f48a2b 0x202e1e083eb0795)) (q (w 0x85a406c36b074d 0x1a5a3cbc1eb0f2e 0xc9417846978976 0xd34177480f863e) (w 0x185410d821f1023 0x1d8e0f387629027 0xd9a40ac0db0771 0x87c179481786e2)))) (q (q (q (w 0x1a5240cc0910436 0xd043f1481b8122 0x20760f281b28fc7 0x13f440fc2db0775) (w 0x208e23084ec9043 0x842412c0d50421 0xc54351482783da 0xbdc01680a89053)) (q (w 0x118c1c484f29057 0x1ace27d86b2905b 0x332417c0911039 0x86c36e48318566) (w 0xe3427946dd8442 0xc2c15a830c89e7 0x36402f80a69067 0x20de0e984f0906b))) (q (q (w 0x6ca41cc35705ed 0x64c3dc483b810a 0x113434b47b981a2 0x20fe0688216907b) (w 0x13c10d821d04c5 0xacc039806e9083 0x10e06480a90086 0x11ea037c1eb0dc5)) (q (w 0x862039c193059a 0x63c23d42b3812e 0xace04d82b28dc7 0x106a421c0d50bc5) (w 0x7dc0e148458242 0x46c0e481be908f 0x104430485c91093 0xda4185460987f2)))))) (q (q (q (q (q (w 0x213608d81be9097 0x1862427c1e509ad 0x87c10e86cf0d1a 0x214e0f2820e90a3) (w 0x204c2fc4855831e 0x70a42bc4a30952 0x7dc1074859840e 0x21760b9845e90b7)) (q (w 0x128242fc10d0d11 0x1b742e441af835e 0x21860e381c90bc2 0x214642b860510a2) (w 0x129406784eb0c29 0xc2c1b488610156 0x181442885fd062a 0x1c7c159486390ae))) (q (q (w 0x218418a830d10c6 0x215c30288510bfa 0xacc3f185f88567 0x17f630488408567) (w 0x17f436e86af0b91 0x215c30282b30c02 0xc6440c85f88bfb 0xace15986010bfa)) (q (w 0x12b42fc84a71025 0xc32159c2b30bc2 0x6342f145fd808e 0x33c15482108c13) (w 0x1b7625982fc8d5f 0x21623f1c38509d9 0x15a2409c3db021a 0x189c009800d002e)))) (q (q (q (w 0x25404c85689083 0xa3c18f826c90a3 0xf6c0b9811290af 0xfd43fa417387ae) (w 0x22c04985128feb 0x218e19f86f490c3 0x6ca432c1d30165 0x219406445bb8b76)) (q (w 0x1aee25d86ba90cb 0xd8a18dc31b0155 0x6cc0db81a9004e 0xc5c187436385da) (w 0x21a620a85fa90cf 0x11a2435c16309ad 0x6c20bdc17b0572 0x1d5215cc1f110d6))) (q (q (w 0xdc40154469868e 0x21ae06a84ea8057 0x6f2436c38510cd 0x129c2e046998d32) (w 0x17041a6874490df 0xfb425685a7094e 0x16c40df811b0b6a 0x3822d8c1c50956)) (q (w 0x702070c0950132 0x166208bc1170406 0x1da2e0c5b10822 0xbd203bc2db01be) (w 0x1dc2d6834104ba 0x63c0c685bd0b06 0x169c2da84b107b6 0x38404e811d0092))))) (q (q (q (q (w 0x1dac0be80e9010a 0x38c072812b009e 0x6fc2d885990b82 0x7b443740e1838e) (w 0x38405380cf0422 0x4ac02781bd03ee 0x16642e080e301ca 0xc02070c1c70b62)) (q (w 0x118427740e58d26 0x160e146826081d3 0x166625d837109c5 0xade1f182b704ad) (w 0x17ea2d3c059014d 0x21434245ad856e 0x3840f2859c8b63 0x3842ce80e30362))) (q (q (w 0x125c36740e181ce 0x1d5a071c7ad0536 0xb6c1de40e787da 0x10b4240429b81be) (w 0x8841e1459d8896 0x88611085588787 0x2142074c4f701d1 0xfb43d54559813a)) (q (w 0x16f621088568b6b 0x1ada2e0c1c90b4d 0xfb43cf45fb87d6 0x1a4e23a878a8d0b) (w 0x1eba220c4210881 0x9bc1b246b782b2 0xaae1bb82aa86cb 0x17ea072c4b701c9)))) (q (q (q (w 0x12dc2cc45fb896a 0x1d161a487988b33 0x1e6a3abc2870f75 0xafc155476b850e) (w 0xcc419e826c8557 0xf0407b83cc8663 0x1e6620887f68f17 0x1b1c26081af05e5)) (q (w 0x58c00e80390f12 0x39c13082630512 0xf041e483cd0bf6 0x7607084b107da) (w 0x13b20d7c0ff0369 0x13ec40f479b89f2 0x1ebe15d82648f57 0xf041ebc24707ad))) (q (q (w 0x1ece32887b28f77 0x1134181803d07b9 0x155428983c30492 0x126c24782ab04da) (w 0xe4089448f81c2 0x17d43ad866e8fef 0x72435c8602903f 0x3c004809e90a3)) (q (w 0x14ec2b18378813f 0xd2437582ee90af 0x21be0ac81048dd7 0xb2c069c0d30755) (w 0x194a439c34710e3 0x10fa43ac40b080a 0x126c1e683c902c6 0xc8419283a490ef)))))))) (q (q (q (q (q (q (q (w 0x11ec0af84408643 0x7ac26a432588ee 0x21ee023830e90f3 0x21f6260837509c5) (w 0x3841ba83770d39 0x2206202826090ff 0xe9a441c4f90f21 0x1ba2442c3a9050e)) (q (w 0x38439046e981c2 0x172e07085ca8e43 0x1a087c0e1021d 0x384283400781c2) (w 0x1b1e07086c68a0f 0x1422289c0e10a25 0x384287450981c2 0x14f6070853c8a1f))) (q (q (w 0x14e229fc0e10a7d 0x384286453981c2 0x14d607085348a1b 0x183a0a4c0e10291) (w 0x3843e9460f81c2 0x1a76070869c8fa7 0xd8a3e6c0e10f99 0x3842dd436381c2)) (q (w 0x38607088608b77 0x14f2249c4930df1 0x92c1ed46f98a1e 0x46c20a83e28497) (w 0x221e165859490c3 0x44a236c46d0909 0x11ea089c5390a5e 0x4c2c0452f8592)))) (q (q (q (w 0x22263228017001a 0x982445c51304d9 0x197a446c2bd0482 0x2a2447c4af0962) (w 0xa7423b489190f6 0xbf2449c45309c6 0x225625783770482 0x7f228cc5070a31)) (q (w 0xdac2ab41498292 0x5bc22e41fd86de 0xd340488706912f 0x226e114888a9133) (w 0x199a44ec11b07cd 0x10a4197833f09b2 0x22861e88650913f 0x4ba451c41307c5))) (q (q (w 0x12c1f048a581ee 0xf9a453c42b07c6 0x1c7e215811d0e3e 0x199a454c25707cd) (w 0xb8436c48ab894a 0x19e625d8678915b 0x1a72457c67f0cd5 0x19403a48b1886e)) (q (w 0x1d6019823a80cb 0x2292459c0f70be1 0xfa420987b300aa 0x229613f827b04ea) (w 0x128245ac08b0c4d 0x2642a348b785d2 0xe1c12b48b9812a 0x37c26a832f076e))))) (q (q (q (q (w 0xb6c13d85f103ce 0x5440a681a50346 0x12b431348bb8976 0xbf445fc2e1117b) (w 0xedc1b483870c6e 0x85c26a80cf065e 0x7b425784bb02fa 0x199c27d866b047e)) (q (w 0x10a416d848109fa 0x5340d181a50856 0x13f433388bb02a2 0xb6c24084fb0cd6) (w 0x5340d181a50852 0x22ee2158151114e 0x95a460c42b07c1 0x18da461c27b05f2))) (q (q (w 0x22ec45388c3062e 0x8b445048bb9182 0x17c2450c429044e 0x144c179808b094e) (w 0x1dbc15e826d0d8e 0x189c45082610586 0x14402980ef062a 0x107c208812d0252)) (q (w 0x95a461c23f0c1a 0x3bc45048c584f6 0xc5409482610c4e 0x140420884810576) (w 0x5f421488c51186 0x69445d86450bb2 0x229c086823f029a 0x22ee21583e302a2)))) (q (q (q (w 0x10ac12b83070e01 0xda4380430784f6 0x22ea462c42b1187 0x1d2183c8a7060e) (w 0x3dc32883d10952 0x2b405481c70be2 0x4a402780ef01b2 0x10a413a8411025a)) (q (w 0x5340d185d902fa 0x434460830702a2 0x199a03ac42b07c6 0x129c333430783da) (w 0x178c0f685f11177 0xa6a460c17d042e 0x230406a8645070e 0x69403a847f0346))) (q (q (w 0xbca460c151029a 0x9b436385130112 0x14402982c3057a 0x8b413182610ede) (w 0xc5c32283150c4e 0x183420f823f1182 0x104c32883e90bb2 0x5440a681a500ea)) (q (w 0x75444f87669183 0x7dc313820f045a 0x17c40e381bd095a 0x19440be812901ee) (w 0x219e1c388668ecf 0xf9c08687670c8a 0x11fc209842b1182 0xfa40a8814d034a)))))) (q (q (q (q (q (w 0x17c23b3c5d900ea 0x98c07b822d117a 0x227e32885d9025e 0xc0a455c1e71155) (w 0x127c0d488bd8a32 0x12b42f888ab0362 0xa7444548ab8c1a 0x98403e8287063e)) (q (w 0xbcc17782fd0606 0x183420f82e1045a 0x12b445988aa9183 0x227c02988c10c4e) (w 0x9ec11f8257006a 0x18dc32885d902fa 0x129c1a68666913f 0x12b4313822d05de))) (q (q (w 0x4a407b85f1117e 0x12cc44f83e7021a 0x5f421587670c6e 0x104c32883e90bb2) (w 0x5440a681a500ea 0xce41a5855680eb 0x3543f847678a12 0x1c3e215870e913f)) (q (w 0x1ac2455c1e50be1 0x231e11688c183ca 0x1d409c884d00e9 0x227203ac0750e1e) (w 0x7240e041398856 0x23263ba866a913b 0x232e215838509e9 0x85a466c38d09e9)))) (q (q (q (w 0x12ac32848cf81aa 0x1f8e21587e291a3 0x234e0d381a9021d 0x189c32884ad1165) (w 0x3bc11388a107a2 0x22ce214812f04c6 0x48c1e880e70ca1 0x6da46ac42901de)) (q (w 0x235e0e385f103ce 0xcc32884a90475 0x235c09188d501ce 0x13c05680a9010a) (w 0xfec0be82751166 0x1aaa019c0750cb6 0xce06f8033047e 0x1d52091c0f50361))) (q (q (w 0x8b43c548b3865e 0x235607b86508f17 0x83c0df81c71155 0x13ba455c17d108e) (w 0x236610388d78856 0x1c6a46dc1d5119d 0x128c183471b840e 0x13ca183c17d041e)) (q (w 0xbf2279c42b03ee 0x12a431348dd893e 0x13b41b482fd05c2 0x18dc12384b90856) (w 0x1f8e03a865b0fc6 0x146246fc1c7037d 0x4d408f48e18116 0x12c1864135808a))))) (q (q (q (q (w 0xc42472c11f11c7 0x238c12c88e78732 0xc5403a88ab04f6 0x434462873e91c7) (w 0x196c1fc84b11156 0x238e471863700ea 0x43439b84a90ca1 0x23a603a865b1156)) (q (w 0x9ec08c82590d55 0x1d4455831311ca 0x466474863702a2 0xb7c24084a50a01) (w 0x1c7422686630342 0x10ac09b84a90ca2 0x434214827b04ea 0xfe408c84b11156))) (q (q (w 0x238c33580750cb6 0x46418a88e48233 0x1d40a888e90c6e 0x37403241199156) (w 0x68629f857880cb 0xf42240c04b04b1 0x199a355c1370262 0x234425185f10e5a)) (q (w 0x238e08c86270ca2 0x22ac09a81330d01 0x199a472c15100ea 0x106c01982db02f2) (w 0x18dc47285d90346 0x53447183c50e6e 0x196c21481510856 0xce455810d00ea)))) (q (q (q (w 0xda427f872505dd 0x1aac38a84a3044e 0x194424a849b0576 0x113438e83d908f6) (w 0x5340198663034a 0x4340be842902a2 0x1d432d84b11156 0xfe426d81190c4e)) (q (w 0x83a019c0750cb6 0x128c33381e70552 0x5f432888d10be2 0x18da0bcc8ab0266) (w 0x39c27fc317048e 0x22ac08681790066 0x192019c0750cb6 0x68c09a81a505b6))) (q (q (w 0x240a682750092 0x22ac0a88033023e 0x13ec3f1403380ea 0x5440a68121034a) (w 0x13d2032c0330cd6 0x7dc27980af075a 0x85c1078085019e 0x10ac17081e505e6)) (q (w 0x19ac0a8813502fa 0x46431380750066 0x176435582270266 0x19621488ab00ca) (w 0x18dc10781f71195 0x128c333806503ce 0x19ac0be88d10be2 0x18da032c6510066))))))) (q (q (q (q (q (q (w 0x39c11f824710da 0x196c455810d00ca 0x1914019866b00ea 0xcfc0f388ae8067) (w 0x7dc2f8866711ae 0x11fc18384ab0946 0x5440a68137034a 0x46431380331156)) (q (w 0x228407781b080cb 0x79c26a88630932 0x128c2f88667067e 0x46431380650956) (w 0x114434e40658066 0xcc0be8842815f 0x202419f88ba826b 0x46431381b9010a))) (q (q (w 0x17c401980650ca2 0x22ac0988133026a 0x4c6019817d11b6 0xcc422f84e1074d) (w 0x5d40e7853f0af2 0x3cc06a8217042a 0x17640d2812908de 0x107c0a8814d0262)) (q (w 0x464313817d0c1a 0x39c258871d0546 0x194328803307da 0x22ac08680750cb6) (w 0x19625d84d28067 0x1d621984310d39 0xe74199872109c5 0x69c0d841198976)))) (q (q (q (w 0x8b419b87d48263 0x4d6286856c8267 0xa3c0af843d0f06 0x107c33f84d3042e) (w 0x4de25787b10976 0x4ba0bcc50f0f99 0xb3a0d1c0f3030a 0xa7427141a58f1a)) (q (w 0x7e40ec4275853e 0x1dcc252862683b3 0xcc60fc87be860f 0x1dac34e831f0e75) (w 0x13440ed820b08aa 0x1cbc23c847d1126 0x12bc306841f085e 0x83a105c4bb00de))) (q (q (w 0x81c46643ad831e 0x12f418f84d088a3 0x12fc0ef84d288bf 0x13ce1a1869c88ff) (w 0x1c9632d823f0271 0x1dce19781d509b1 0x702228c42b08a1 0x57c23b478d8236)) (q (w 0x236433547bf88f6 0x1f8e0c0887e8fab 0x22861b888c50cd5 0x1a72455c33d0755) (w 0xd141d548af8302 0x13441438476918b 0xa8413048cb886a 0x7e429e48cd853a))))) (q (q (q (q (w 0x71c15448d783f6 0x1134394875e91b3 0x236e0e381bc8e53 0x19440c7820b0429) (w 0x196c42484ab0bb2 0x22ec46d81f70cf2 0x1b0c44b420b895e 0x13c313812d0dd6)) (q (w 0x43405580a70632 0x1c7c45f81bf1172 0x71c306841f07a6 0x12405980c88cf3) (w 0x54c0a8811f001e 0x176433c81bf04fe 0x2342024c0db038e 0x91c0df810d01ce))) (q (q (w 0x71c024884d0cb6 0xda425d84e50416 0x236439d837506ee 0x18da024c8bb095e) (w 0x12602480b38d22 0x196a08fc2e10dd5 0x1b543c5810d07c6 0x10ac0a8c651083a)) (q (w 0x189c251846f0bb2 0x54e0e485f10632 0x128c0f286bd0ca1 0x128c46a420b810a) (w 0x82c054804f025e 0x17642f8818f02a6 0x91c32d41538392 0x63402a88a504ca)))) (q (q (q (w 0x121c15d82db0b26 0x10a421584fd0906 0x128c0a8420b8066 0x176421583190c4e) (w 0x54c33141518cc6 0x1242f886670416 0x54e0e485d90c8a 0x17c4090818f02a1)) (q (w 0x1d343af415188de 0xf5c1ee8495021a 0x9fe257844d09fe 0x196c09c81510bb1) (w 0x12413d825704fe 0x1f8c249413985f2 0x19440fb80fd041e 0x69c251834b037a))) (q (q (w 0x794417867d036e 0x151c04280970c4e 0x107c09c87330156 0x4e602485f10c1a) (w 0xf5c39b83d50039 0x196c1e08895045a 0x189c20b865105c2 0x120c25285d90832)) (q (w 0x107c21584fd0416 0x17c4019860d0852 0x7633384af0092 0x105402c810b0275) (w 0x196c2ec811d114e 0xcc0a6827f02a2 0x196a004c0090092 0x17640c6820507ce)))))) (q (q (q (q (q (w 0x11c02b80590b26 0x4e400480ad0e4e 0x198c33381530856 0x191406d8645003a) (w 0x9b2004c6450166 0x14fc27184530676 0x83c0fd81f910fe 0x12ec257860d083e)) (q (w 0x13940fc887e803b 0x740c0847109c6 0x12bc306841f00de 0x12ec269867f051e) (w 0xc643898626803b 0x42e02485f1008f 0x4e604b88990c4d 0x53610781f70f69))) (q (q (w 0x106c0a8c10d07cd 0x83409b83c50e06 0x12141db83690e76 0x6342c982db04ae) (w 0x4e4054804f029a 0x10a413d842b0a8e 0x79c33f832f0066 0x1242f880db05f2)) (q (w 0x172a09bc5d90cc6 0x107c0a9c1b701e2 0x7ec05c82058c1a 0x82e01a8217041e) (w 0x164c04280570151 0x6143c1818d0b96 0x107c09b80350416 0x79c33f84bb0c1a)))) (q (q (q (w 0x12bc02485f101b6 0x9fe0e485d90216 0x2264313809b1055 0x19fc197810b04fe) (w 0x1242f880db03ce 0x17c402380088217 0x812023c6450092 0x21401a820b0f06)) (q (w 0x11c39980ab026e 0x36c33f84bb0bb2 0x12bc0f3801d0216 0x191400480490be2) (w 0x16409c8546826f 0x11c05687330156 0x36c00e810b026e 0x12400485f103ce))) (q (q (w 0x2632280b30c8a 0x9b200ec0b90421 0x79c44c40478546 0x19ac22886448093) (w 0x2ce20880098012 0x196a085c3f90011 0x2cc2ec810b0e1e 0x1762004c00907d2)) (q (w 0x236410a40b38e1e 0x42e004818f01aa 0x241cd84a70a01 0xaec06a83a8826f) (w 0x10a42158137090e 0x2433583710066 0x42e2ec810b0cc6 0x7dc09bc6770eb9))))) (q (q (q (q (w 0x72c426865b11b6 0x2433583710216 0xe9c3b982168217 0x2406a80090852) (w 0x1c2422984f28273 0x79c2cc867f0666 0x7ec09c86670976 0x11bc0c7850310a6)) (q (w 0x17c41cd860d083e 0x19ac1b887a70216 0x2209cc5d90012 0x1d74374420581aa) (w 0x61434e84c105ce 0x221415e81e5042e 0x107c0fd82050752 0xdc43d384b30c1a))) (q (q (w 0x17c42ec81390012 0xf32105c66b0216 0x194438180f704ba 0xf841f38413021a) (w 0x1d7424a823f0cb6 0x10ac33b869b0d9e 0x19ac105800906e2 0x198c2ec810b0be2)) (q (w 0x18242c9410b8272 0xf6209cc0cf01b2 0x1cfc32d420b892a 0x12cc44e878d021a) (w 0x1d74392427f8392 0x9fc0fb86770d9e 0x19ac085800906e2 0x9fe02a82648217)))) (q (q (q (w 0x17640c788430011 0xf56085875b0be2 0x237433d82490a31 0x16940d882310352) (w 0x2284259860d01ee 0x48c28c441b8012 0x1cfc088849f05d2 0x12cc306875d0922)) (q (w 0x95a091c0091142 0x196c20983e1114e 0x79c20d86510246 0xf5433184f70cce) (w 0x17c426d87d50bb2 0xbe413d842b0eb6 0x72434641238216 0x42e085812304f7))) (q (q (w 0xcbc091c0d50755 0x209400443d58576 0x71c0de81f70837 0x1284190826c883b) (w 0x114c26f828f0442 0x14bc1d2847d089a 0x107c0d880f70592 0xc8625780090c1a)) (q (w 0x4a407a80510a11 0x6a40e1814d021a 0x107c29f85390642 0x1e9c0c781f70c1a) (w 0x5360fd841d0be2 0x2322190c7c30251 0x63c19080f1029a 0x7dc08586370856))))))))) (q (q (q (q (q (q (q (q (w 0x6f20a6c41d0be2 0x5342ec84518392 0x14020a6c66303ee 0x10a421584830946) (w 0xce004839b0066 0x2a428483151169 0x214306804f00a2 0xaf419a826c8853)) (q (w 0x8341d383a9110a 0x18343e18429025a 0x4e40fb810b0c6e 0x243d385390a7e) (w 0x107c0fd841d0be2 0x446088824a8273 0x4e40d985cb093a 0x194401984130cb6))) (q (q (w 0x107c07a80f701e2 0x10742f8814d0c1a 0x19ac0fd84af0bb2 0x9b418386668067) (w 0x221429f86e90232 0x6143d683a70752 0x6c41908499041a 0x12bc3d381fb0066)) (q (w 0x7dc306841f0cd6 0x17c4004814d08de 0x10ac3ba85d9083a 0x11440fb810b0c6e) (w 0x1bf2019c41b03ee 0x242568627040a 0x79401941198be2 0xd041d240338232)))) (q (q (q (w 0x194419f87f88233 0x75425384ab0cce 0x6f40fb82050422 0x1a2a09cc009038e) (w 0x4e42f8414d845a 0x20bc24f86da8273 0x260048139040b 0x42c31b83151095)) (q (w 0x2600486270066 0x1422019c3150615 0x1044004410b8126 0xfa41fc865b0166) (w 0x3cc29e40098012 0x2ec10740b38aaa 0xa7423d40f3842a 0x7a446b4139854e))) (q (q (w 0x10cc43f41e9842e 0x138423d84790eae 0x8363b481f903f6 0x1a3a125c38d1105) (w 0xc1e1bb82fd0546 0xb84190c22d05e5 0x107610380e88837 0x134a20fc3370f91)) (q (w 0x8cc17744298876 0x4bc0b581148467 0x1c44332442b8256 0x1146020812a8867) (w 0x19ba23dc4b310f9 0x12fc269448390b2 0x4b40a28114890b 0x416215886f020a))))) (q (q (q (q (w 0xeaa08ac4770cc1 0x13142504145850a 0x14b429481048983 0x9b2262c5070a1e) (w 0x21bc09644df8452 0x7a410a44f38256 0x17a412585f683d3 0x7940db44ff8bea)) (q (w 0x11a2a3c0f70a07 0x235c34d84e90646 0x7ac21440478a1e 0x14ac29981048647) (w 0x974123833904da 0xacc01f828b0482 0xb8425982fd0cea 0x128c2f54105845e))) (q (q (w 0x2822c9c5f50853 0x28228dc5570a36 0x76c24245118a22 0x8bc120888a8b33) (w 0xbc408282f28b97 0x1da2082c41b05c2 0x128c21945d9831e 0x41620d81050c9e)) (q (w 0x1282023c513008d 0x23c3b341d183a2 0xacc04785188837 0x12cc17e803f00fa) (w 0x4ba219c67505c2 0x1f322f8c01b0046 0xfc03e85f10a22 0x69413345118a32)))) (q (q (q (w 0x1094250460d8482 0x10cc0824627884e 0x10ae296842a8c6f 0x6da31bc1ab0c6d) (w 0x124a322c0f103c6 0x6d40db812f0412 0x20ba104c01f004e 0x191410480470352)) (q (w 0x2382023c2f30516 0x1442104c2b30126 0x1e9c03e803f0566 0xbf431b81050bde) (w 0x124e33a82e10966 0x11a288c2b30a31 0x19d417e803f0566 0xb8417884b30f4a))) (q (q (w 0x11c0488492808f 0x8b426240478926 0x19c0264493804a 0x130c0e784e6809b) (w 0x18de23083e0898b 0x92c32b46518826 0xce42e5465b8c7e 0xbc4179828b0566)) (q (w 0xb8425982fd007e 0x15541e146638cea 0x19ae12082470ccf 0x90433585550981) (w 0xf0e1e184a08983 0x1c5c19c81dd0981 0x6a40da81b301ee 0xbcc14582b30cc6)))))) (q (q (q (q (q (w 0xb8425982fd05e2 0x1dec0f3866483bb 0x168432784a30cc7 0x11c08281dd0842) (w 0x4160ef8130808f 0x4c6123825d0925 0x14420eec1850eed 0xbf401f825d80fa)) (q (w 0x11e21980468927 0x6ca26fc4df05dd 0x172c0d484c103a2 0x17d20e8c2e10cd6) (w 0x128c32d44c18946 0x165415d827e8cb7 0x36c27d87ab0776 0xbec32d86490cda))) (q (q (w 0x1f3213fc32f06d2 0x9240e8466b834e 0x9fc181865b0cca 0xa2c40782b30966) (w 0x74617082f305e2 0x74213fc4f70f21 0x9920e8c2e10db6 0x128c32b465b806e)) (q (w 0x172a0e8c1d10cde 0x74233cc2290492 0x11420e8c0470122 0xdc09544518076) (w 0x4ae2288303007a 0x7460e880910a8d 0x794417866b041d 0x1992228c55511ae)))) (q (q (q (w 0x1144327866b8946 0xbc417986450516 0xdd415982e10122 0x1a2e0e8804706ee) (w 0x144c13683cf0465 0x1e4c09580930116 0xddc34580f70a8e 0xb8425981d106ea)) (q (w 0xde20e8c0470566 0x11f42b1839d08a2 0x191414584410a76 0x176417882f3101e) (w 0xb84048818f0272 0x7460e880470566 0x8d42de81a90a25 0xbc417985a1036a))) (q (q (w 0xa8445e423381ee 0x6d411982350352 0x3dc15982e105e6 0x74407b812b0122) (w 0x74602382e10966 0xc0a119c4611145 0x9b428e82a10142 0xacc17080e1000e)) (q (w 0x98a003c08b0126 0x742050c24900a2 0x10a20e8c2e10e2e 0x13f42f94235894e) (w 0x3440f443cf8bd2 0x74411a41e9831a 0x137422683c2846b 0x17d425586548787))))) (q (q (q (q (w 0x8d60e882350853 0xa8414e865b0605 0x13cc01e830288a3 0x1554294824900a2) (w 0xc0a26ec00108a2 0xacc17085190262 0x12ac3274131804a 0x1476044841a89e7)) (q (w 0x19a432c82330cc1 0x63c23e45a18c9e 0x7605e801c8d17 0x80205ec00902a9) (w 0x2430141558012 0x36004800c8403 0x5a009c0090025 0x242ff40178012))) (q (q (w 0x151600485448bff 0x9b2004c00910a1 0xacc28980d5028a 0x1df43324145804a) (w 0x13ce27985ee8c07 0x17142df82330b6d 0x137a35ec0ed0b66 0x192a20dc41b0a26)) (q (w 0x162a26fc5e90eb6 0x47c34e46cf801a 0x4c236ac78110f2 0x107c26b828d09ba) (w 0xd340f684f305de 0x11c25982e10112 0x18fa098c2b303a2 0xa8442b44dd8956)))) (q (q (q (w 0x4c438844f38606 0xb843728131846a 0x135a36dc34d046b 0xb8437246eb869a) (w 0x1c5e1a082348e1f 0x98238fc51d05e5 0x215c150829d045a 0x1c9618f834b0566)) (q (w 0x4c2393c0ed11bd 0x11c38b82350e4a 0x1d64050871e8e4b 0x4c41e282b305c2) (w 0x11c1bb82350db6 0x83407946db8e4a 0x4c41598047031e 0x83625386da81e7))) (q (q (w 0x17cc0f488210b11 0x36c1a580f30aaa 0xddc36d820d0bd2 0x8d4197831f0e4a) (w 0x11c1b482b303a2 0x8b43de40478e2e 0x1422023c131008e 0xc0c0478089049e)) (q (w 0xb843a282f10aae 0x4c36740f38966 0x12ac2d94131802e 0x41c22283d083a3) (w 0x1740a141e98832 0x9ac1bc420d8476 0x5c2ae423584d2 0x2194066424f801a))))))) (q (q (q (q (q (q (w 0x1e5c29e406d80da 0x1e740b942698f02 0x149c1e381028db7 0x12640fe81b10572) (w 0x79c26b84d5051a 0x84215cc5dd0b8e 0x79c134821702da 0x46c3f585ec84d3)) (q (w 0x81c34481ed021a 0xda410285278bea 0x1e1433e80250572 0x1c5e02382e105de) (w 0x1c5a392c4990361 0x16d40a247178eb6 0x213432f808901e6 0x1c5c2ef84ab0cae))) (q (q (w 0x11c0d581c7103e 0x1e1417082ef0cfa 0x165a079c36f06d6 0x17dc134883501ae) (w 0xae404287170cde 0x1e1433e802501e6 0x35e02382e105de 0x17dc2aa828d109d)) (q (w 0x72438b80d70cde 0x1e1401280f30572 0xdbc1b5867d05de 0x195a06bc04705c2) (w 0x3ce255870f0eb6 0x13520a2c5670469 0x114442b42698e4a 0x79c146841f000e)))) (q (q (q (w 0x1e142e38007909e 0x12cc17082ef01e6 0xae602380d70cfa 0x3cc1b485270bed) (w 0x1e1400382b90392 0x12cc170867d05de 0x1b642fa400781ae 0x1e170800701e6)) (q (w 0xf4206bc0d50dbd 0x1a079c4190886 0x36c2f44007894e 0x22b4352868c8573) (w 0x1b642fb4443808e 0x1e17080070886 0x76c10844438682 0x149e25385dc88a3))) (q (q (w 0x1cdc32e4597808e 0x215a2dac10d0236 0x21a430546d9863e 0x67405e46df847e) (w 0x9ec2e8470f832e 0x177238bc443008e 0xd3413d80470496 0x2f213dc717000e)) (q (w 0x5ca101c20303fe 0x186436c41738782 0x9ec003834b0886 0x1a0c25586568697) (w 0x197c25982a1054e 0x11c2ef81c9109a 0x197a221c27b0696 0xd8c24e879d109a))))) (q (q (q (q (w 0xc0c0f28607105e 0x110c2fb834b0542 0x1c25982e10392 0x9ec30c80470bbe) (w 0x9ee067831a800f 0x82617e803f0411 0x17a218dc00706cd 0x12f42e5434b89ba)) (q (w 0x7b426b84d5051a 0xacc17882ef00fa 0xb8425982fd007e 0x1d62221c34d0cea) (w 0x120a26ec4a70956 0x165c25384290b6a 0x1c7a214c0070886 0xce417082410cf2))) (q (q (w 0x110c21484fe8907 0x24418dc0070636 0xacc0f283628853 0xbcc1788363807e) (w 0x4c127444385c2 0x12cc22182fc849f 0xb8421480070cea 0x22420d40078636)) (q (w 0x1cc43064089811e 0x174c030822d00e2 0xdd40df84ab023a 0x6e407784bb023e) (w 0x29c014804f0baa 0x172417087430606 0xdc42e880db0966 0x174a014c047000e)))) (q (q (q (w 0x13c131822d0956 0x36c01482fb014e 0x11c00383710ba2 0x11c29380070e16) (w 0x19f41a685268053 0xa60238029010a 0xa2030c22f1135 0x1cea014c0470d4a)) (q (w 0xa435285270552 0x85a014c007008e 0x86c030407182b2 0x6e622a84e4811f) (w 0x1b5c11688d7087a 0x12cc17688790daa 0x12ec08f85550ade 0xdd417088110553))) (q (q (w 0x1c4400382b306ee 0xc0c01b826285f7 0xbb428e82498492 0x1c1bb84b305c2) (w 0xbec26e431b8566 0xc6e170831b05de 0xbca20dc2031139 0xbec18d842989ba)) (q (w 0x12543af42fb85c2 0xb8404284288637 0x10ca214c0850e22 0x12ac2b2443385f6) (w 0x72c05385a700ba 0xd2c28c807b01b6 0xea2221c03f043a 0x96c221839b04f6)))))) (q (q (q (q (q (w 0x10cc179822f045a 0xb8417e82f905d6 0x72c17d86750966 0x222014c4290052) (w 0xddc1ba85e10492 0x12cc00382f30052 0xaa4260408985c2 0x1b9c1bb83750bc2)) (q (w 0x9260448029000e 0xaec16683cf0775 0x162c03d867904ca 0x17042c4804f00ba) (w 0x36c2f08835014e 0x11ac430425b8bd2 0x123c3ce85ed10d2 0xaec1dd83cf09fa))) (q (q (w 0x136c030803704ca 0x17a402385c70bc2 0x8b4114822f0052 0xb8425980070606) (w 0x106c21686aa84f7 0x1e40be819b08f2 0xc9403982bb0b12 0xc407985f30786)) (q (w 0x20c2c5805d005e 0x1b7c181827b00f6 0xd342fa825b013e 0x1554124867d065e) (w 0x5dc3738229045a 0xb8417586a501b6 0x11c2e385e10966 0xddc1ba83690b3e)))) (q (q (q (w 0xa400383710bd2 0x120a017c089044e 0xbf401f80290bc2 0xb84179807d05de) (w 0xc601786750966 0xb8417e86df0dcd 0xa402385c70966 0x206c014c02f0062)) (q (w 0xc60b181b0805f 0xfe2728897041d 0x13841328479059d 0x2fc107803701a2) (w 0x58c0ac81610606 0x40c03086790162 0x20bc0db81a9034e 0x11c25982e103ca))) (q (q (w 0x158417683710052 0x14ac2a985210a76 0xddc1ba828b04da 0x8b4117821b000e) (w 0x1e0c1074007805e 0x1c4568028806f 0x18622a8478800f 0xb84259836305f9)) (q (w 0xbc01480070cea 0x1c1048674805f 0xbc17082f10966 0xa1c13040078052) (w 0x46c1ec86588053 0xbe2128423021a 0x3bc08487930c9d 0x175c01781be80f3))))) (q (q (q (q (w 0x1a9c2598007008e 0x2aa003c007008e 0xadc1f2402f81b6 0x1ee02c8680808f) (w 0x1f602e80590ad5 0x182044c3410dc9 0x10d445840618f06 0xd4c1ad8130817f)) (q (w 0xde0fd803681e7 0x1fba084c2470bf5 0x5ec27a4161844e 0x9c3584177819a) (w 0x66e09a843c82f7 0x19c2104c2d7077d 0xcf4178422f896e 0x96e25c83d68493))) (q (q (w 0x101c13dc4a30b65 0x101c2e342878b36 0x101400342a98bd6 0xb362088006856f) (w 0x1e7a034c19900d1 0x7e4390419987e2 0x235a179c4e709c6 0xa2422042fb8aaa)) (q (w 0xd8e0d3869c864b 0x2ba192c3250dc5 0x81c0bb40af889e 0xeee07881b082ef) (w 0x21321e1c0510259 0x12bc34743d7838a 0xfc620685d887b3 0x1eea20dc21f0d8d)))) (q (q (q (w 0x10243c544258972 0x10ce25c873e8853 0x2fa036c00f00d9 0x108403a40bf8842) (w 0x2be21180ae80eb 0xbca221c7a50dd1 0xfbc21242f3896a 0x1b613c806c884b)) (q (w 0xdfc2ff80170d9d 0x10142e944838712 0x1306003848f8822 0x8ea26ec4110ff5) (w 0x128c26044ff8526 0x17ac1f685ec8983 0x14661fc864c87db 0x1462260c8490981))) (q (q (w 0x128c00384c1056e 0x14761fc85ec8983 0x171228cc4050a31 0x17b2293c0ed0f96) (w 0x17ca295c5f307e6 0xb4c1db45618816 0x169e0bf87ce8b2f 0x3320dcc1fb0371)) (q (w 0x21022dac38b00d6 0x16b21adc35306b6 0x8c435045ad8236 0x6ca07fc0ff035e) (w 0x1c40db41af834e 0x102c23b407183c6 0x172e06e88208b83 0x15d22eac18d025d)))))))) (q (q (q (q (q (q (q (w 0xbfc072860f0546 0x141c2154575896e 0xa1614282628857 0x39418081750ced) (w 0x4c2072c4b70aea 0x3921aac35506ba 0xacc1ba82e70926 0xd1434e40e5896e)) (q (w 0x54c043850e86bb 0x4b4078805111ae 0x3c60fd81e50252 0x39444a812b1115) (w 0x127c0d480250456 0x3dc3b085a5036e 0x6da072c4110566 0x124e07b85a50b62))) (q (q (w 0x1f0c09480f501e1 0x63c2f286250566 0x18b4314840d03ee 0x63c10784c1094a) (w 0x18a40f288490b9a 0x3c626084a50bca 0x1882072c4b701c9 0x17340f280e50946)) (q (w 0xf4c078846f1092 0x129431685e50c4a 0xdfc41140e58982 0x3e411883cc81e3) (w 0x126c12d40f98812 0x143a094c44b0eba 0xb0c462450f8256 0x16c602a85d48aeb)))) (q (q (q (w 0xbf2071c4b301c5 0x8ba10ec21d043e 0x17ca10fc715092e 0x5d40a4422f8eb6) (w 0x2ec05c81b68bab 0x14c11887648177 0x113c12686828bb3 0x38e07183a8889f)) (q (w 0x38a1f8c3f10cc1 0x5d422e40e386e2 0x1b6c17f445d89c6 0x138e3ae82470936) (w 0x17fe1b58335074d 0x11ea07fc08d01fd 0x3a432c4607889a 0x108c08a40e98cd2))) (q (q (w 0x7c11b41158842 0x198200fc26504c2 0xfe432f460d84fe 0x193642f87368c33) (w 0xc6e226831b04b5 0xf841f1804b04ad 0x19c60fd820e8cbf 0x1d9434583c7025d)) (q (w 0x4ba33ac2c9031e 0x8b43ef412f80a6 0x102c33044018802 0x19940f6877a8cef) (w 0x10442eb40e981d2 0x4f233bc6770e6a 0x19aa03cc079038a 0x105403c85ef0fda))))) (q (q (q (q (w 0x1e608d84270842 0x3a61f8820701d1 0x19a432c83d70bae 0x3a60748668827b) (w 0x45633082c90229 0x16843b4817d00f1 0x19dc07485d70236 0x1e633486590c9e)) (q (w 0x1994252822d0c49 0x1ef421384210fda 0x101403c40e980f2 0x3a409e85ee80f3) (w 0x12040e0407980f2 0x4f619f84d481d3 0x4520e0c3130611 0x183208ac66107e6))) (q (q (w 0x19a41cc811508de 0x71618b8718822b 0x45633481150c86 0xc54312833f0c05) (w 0x19940e286430d46 0x18d43348079022a 0x109c37681bc80f3 0x190a08ac4af0846)) (q (w 0xcc3128691040a 0x71c2f787a506d2 0x18d403c84af022a 0x45636082f080f3) (w 0xeda184c18f119d 0x165a1f8c38106a2 0x20c41db44278716 0x103c29744818716)))) (q (q (q (w 0xa461488062881f 0x1dc0e9819f0179 0x1a42da806b0192 0x962034c0df05a2) (w 0x11e2035c30d072e 0x205203bc42f0806 0x244460419f86a6 0xd4e068860883a7)) (q (w 0x145637385150bd5 0x179a2c2c22d0b09 0x15a22cbc5e50982 0x1e8a2d0c4a50982) (w 0x12bc31e4603845a 0x7be0f781028c13 0x18363e884c11081 0x193e156801304b1))) (q (q (w 0xc3a32cc37d033d 0x114c2744661855a 0x76c43f466986e6 0x1e0429c41eb83d6) (w 0x12c119466b8f2e 0x7c41dd404b8ca2 0x4943d783b68467 0xeee26a820f065e)) (q (w 0x112c23084e50aed 0x12fc25e80be8cef 0x19f63f0869c8cf3 0x1a8617383750eb9) (w 0x9be137829308d9 0xa4e26084a50c3d 0x15a2236c4a50b2d 0x12541b488070066)))))) (q (q (q (q (q (w 0x149c257867709d2 0x70c0fb83e30896 0x3b41f3459781da 0x1a9e0f3820e8cef) (w 0x2c00a80f70b2d 0x1c9c2cf45978022 0x157414385970d57 0x53c23584a30aca)) (q (w 0x16842be83e307ca 0x44005801501da 0x165e0e486b8850f 0x22143c5c3050e) (w 0xc5c1de40098296 0x33c2d7838509f2 0x1b8c10a840f0576 0x15f4004855d031e))) (q (q (w 0x4400a800b0b42 0x11842df88470816 0x170c1f1844b050e 0x3b4423400981da) (w 0x167c37281d0850f 0xcbc0f680490de6 0x11241e885b283a3 0xaec16c84ff0dee)) (q (w 0xc5c06f81d1076e 0x131c075814b070a 0xf940a7846b047e 0x16fc2d480730032) (w 0x5407683e30896 0x16ca0a7c0110016 0x100423b826102c2 0x53c2d780eb0592)))) (q (q (q (w 0x149c2df83e5047e 0x112c2d482870d2e 0x16fc20580ed07c6 0xf8c22586970a4e) (w 0x1af20a7c28701da 0x112c202840b0d2e 0x7461c2873c82c3 0x9940be87e50b35)) (q (w 0x3ac164852f0dc6 0x7442d740eb81da 0x15dc29385bf01d6 0xa1c0a781610d2e) (w 0xf941f1823f0896 0x54008800b01da 0x11a004c5b70012 0x16dc00480ed0022))) (q (q (w 0xab445983b68013 0x16bc06d831907ce 0x3b439d836906e2 0x170c1f480070ad2) (w 0x4400580150b42 0x543808576808f 0x1b72075c00b0022 0xa20a7c2e7063e)) (q (w 0x1adc45740298516 0x105420b85650b7e 0x2c00a87cd0b36 0x168c2aa83e90022) (w 0x11d400f41618b72 0x3b442c41d1885e 0xf9c15a80ea87a3 0x11a075c5b701da))))) (q (q (q (q (w 0x16dc07680eb108e 0x3b42d588a90012 0x1cea023c0110b6e 0x2c2b483151096) (w 0x170a075c011002a 0x2c2b480eb094a 0x15da075c011002a 0x2c2b480eb1052)) (q (w 0x3b44238011002a 0x14415e841a81d7 0x1f74372826100a6 0x1af42ae822d0e8a) (w 0x13b4282846f082e 0x8fc2dc839b067e 0x16dc33b80eb0aee 0x54008800b008e))) (q (q (w 0xad6263800907d2 0xad41f1c6910b5d 0x2c02385770732 0x9ea15ac0150022) (w 0x16bc2df82c90dee 0x170c276879b09ee 0x8fc2bb8399056a 0x442db867701d6)) (q (w 0x9ee023800b002a 0x8542d3815b0fa5 0x1b941d1839d0422 0x105c2b7855d10ee) (w 0xaf43ab857b0aaa 0x159411682610592 0x2c00a86ad0946 0xfa42dc85a30022)))) (q (q (q (w 0xf8c0adc5c3095e 0x1b2c1f142b5847e 0x3ac13d82b50976 0x2402385b70cee) (w 0x211c34b4047850e 0x16ca13dc0ed01d7 0x11dc2cd842f082a 0x16bc16482b58dc6)) (q (w 0x15dc230886d0b7e 0x44005801504f6 0x92213dc44b07d2 0x153c2a8853b01c2) (w 0x9262dc85a304a2 0x63c2d987470af5 0xec020812d0e06 0x71c2ae858b0492))) (q (q (w 0x16a40ad86b90b2e 0x1ab4252849706e6 0xbe407684e509d2 0xfa443385af095e) (w 0x16dc13d85c30b8a 0x11c225800907be 0xa1c008800b002a 0xee414a82808083)) (q (w 0xc5c06f8659077a 0x23341bd415b89f2 0xbe42dc85a3113e 0x10542b2843109b6) (w 0x1b8c2cd84770b6e 0x2c00883e90592 0x1594116876f002a 0xb24371859b082a))))))) (q (q (q (q (q (q (w 0x641cc815b0b5e 0x12942df85a900e6 0x170c020846108ce 0xfa400a800b04f6) (w 0x11c00883df0896 0xad2020c5b70012 0x12f40b0415b87d2 0x10bc3978479090a)) (q (w 0xb1415f84a90aca 0x5423085bf02b6 0x112c1f480110016 0x56c07585c482b7) (w 0x1c2e1856903da 0x112c02085ab0b42 0x3b400483e9008e 0x16dc008800b002a))) (q (q (w 0x3441dd81948013 0x16bc10780cf0632 0xdc427084510a82 0x1f4c390855506d2) (w 0x1cdc21d845908ae 0x12a42b284250212 0x19fc269814f051e 0x91c2dc85a30976)) (q (w 0xfe4003856903da 0x5400885a10b86 0xf442bb40418016 0x2c00a80110082) (w 0x1ac01940418012 0x90c1304047862a 0x11c2b4406b8fce 0xf4c00a800b0afa)))) (q (q (q (w 0x1ff2075c0090022 0x128c2e140ed869a 0x157421485b30092 0x2c00a80090b2e) (w 0x10435580eb0022 0x2e045810a8013 0x162a008c2ad04b1 0xd441dc401583e6)) (q (w 0x22e11288668083 0x35444440eb8012 0x9c413b827d01d6 0x1fc4444410b8012) (w 0x9dc138810b062e 0xc42085c00904fa 0xda4085414f844a 0x24112830d0622))) (q (q (w 0x56e1b483d88217 0x53a0b0c315061d 0xdbc34e414f86d2 0xea40b783430666) (w 0x92623b847d0756 0x1c240f880fd0e49 0x9ee226825a84a3 0x7840fa80610d39)) (q (w 0x186397834f0676 0xcec26a84ad0029 0x102c0038569097a 0x42c3e885a10ad6) (w 0x2413e827104ee 0x78625487b2802b 0x12a42b281f30e5d 0x12b42c585a10ad6))))) (q (q (q (q (w 0x1f4420580070ad2 0x9f413882770216 0x10bc0f042818012 0x1c2b481f309ae) (w 0x1f442d0856b0816 0x9f413882770216 0x12b42c541e18012 0x102c003856903c2)) (q (w 0x9c413b810b0fa2 0x1b720f0c00904fa 0x92434e839f0482 0x11dc23e80fd02de) (w 0x159416483430796 0xbdc18c84a91112 0x125400a82190ab6 0xa0426484bf092e))) (q (q (w 0x12b42c585a10ad6 0x1c2b481e1065e 0x9dc08587d10816 0x24111827d04e2) (w 0x1334256858b1076 0x15a4140849903c2 0x1684205856b000e 0x9dc138810b0fa2)) (q (w 0x1b200ac00904fa 0x208a036c38b01b6 0x13e40cf40fd89f6 0x4e422983d88217) (w 0x1b5c44980608273 0x15f2030c42f0976 0x18720cfc0950132 0x1d820f0c319045a)))) (q (q (q (w 0x53417742238e0a 0x9260c786a6829b 0x85a140c3570411 0x177a143c16502be) (w 0x10dc26b42b58822 0x7b441f42ef83ea 0xc2a1bdc18d0667 0x13ec244439f86fa)) (q (w 0xc9c05a84d48747 0x155c1d382e7097a 0x17d205ac34703fa 0x7f617c846d10d6) (w 0x30426b816700c5 0x148c28b80b103da 0x7f41b583a104da 0xaf41a3878110e6))) (q (q (w 0x17bc17c846d0bea 0x2c406140638bc2 0x9b401180210a46 0x86118888d079a) (w 0x18a058c3470245 0x862f785e10042 0x18e062807f0181 0x183c040825d0185)) (q (w 0x1414880630742 0x9b428b80210006 0x10ec05882bd016a 0x135c24a84bd0872) (w 0x185c439878109aa 0x17ac2f785e10966 0xa540984003868e 0x20e2002c329055e)))))) (q (q (q (q (q (w 0xd4409840218472 0xb64169813080c7 0x184416486e280ff 0x2062f683fd0be6) (w 0xe0c07982090261 0xb5c09840b18cb2 0xefc1be80b585a2 0xa0403140c18772)) (q (w 0x18e18980c10706 0x1792060c4a90c2d 0xc64061c5e7000e 0x1433040c5862e) (w 0xc541b0412388da 0xe6c13c82950246 0x219c2f4412388da 0x48e23682ad0246))) (q (q (w 0x3cc0b3c3d50bd1 0x12c12b41238246 0x48c139404b8ca2 0x8263aa85f683fb) (w 0xcbc20585f301fa 0x147409185f5000a 0xb72060c0c103fa 0x1a442f341fd86ca)) (q (w 0xd442f280070473 0x95e06082950262 0x64402a81510259 0x19f20a8c5f30b8e) (w 0x12f425f81830316 0x10bc37f847d092a 0x17ac20a83e08307 0xaec2f785e10306)))) (q (q (q (w 0x162415682b10532 0xb4c2c4815105a6 0xcbc12b82b1055a 0x48c2fa85f30182) (w 0x546091829503fa 0xcbc1d888230411 0x54409185f5000a 0x19c064415182ce)) (q (w 0x9cc18a830f0022 0xe6c0a88123000a 0xb54098832b019e 0xcbc15d83ab052a) (w 0xab40b0835e8193 0xe6c06482df04f2 0x3260918295000a 0x219c008809f0085))) (q (q (w 0x27e04f88908087 0x18c05a832b0085 0xec41d98005075e 0x10e0a880c90bd2) (w 0x822008c09f0021 0xcbc1a88011071e 0x48c2fa8151000a 0x184403940058766)) (q (w 0x193c2c483050bee 0xa54002813100fe 0x54402185f30182 0x48c021829503fa) (w 0x141d781fc800b 0x1609182950086 0xd4403f87b90b11 0x48c2fa83d50bd2))))) (q (q (w 0x142f380070bca 0xd4405a40118182 0x179400885f302ce 0x30400285e7000e) (w 0x46217868a800b 0x2ba021c54b003d 0x62408040638b32 0x4423e802704da)) (w 0x202c3d187e10fea 0x8c3c1085e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,68915413108903683971055668),(2,121510062096436),(3,6980034645),(4,163),(5,14647097636781151133702),(6,119860593524869),(8,170160791865581819177651687566929717379124),(9,119860593524871),(10,80273342496881),(11,119860593524883),(12,657604719426961424),(14,6241632277),(15,97926828761958442332684358),(16,8449622214436684669076),(20,57180846399558),(21,6788973845004180791383),(23,123709555146900),(24,490925348289396781),(25,14899929301),(27,572024230804684847),(31,7423676388583081296061342224465980),(32,77379554490088964776173728),(33,119989724969925424771072070),(35,126458267345030),(36,8389304373),(37,9408924972111030304974),(38,891803995416363143),(48,314474553264290113420530589762),(49,2535581008457013753881659217297452),(50,69827377856572),(52,72846082666527504676823176),(53,4353900032388126859332),(54,15101190279),(55,68727664943149),(56,29140078297108),(57,62129789796369),(58,279807395833728110513388732462),(59,4612194985665198686249),(60,876630),(61,1013428675763576967),(62,1135000024628928636),(64,72544035489869415301152809),(68,55531847458898),(69,8302003196159423725700),(71,32039855016569794759639046),(80,468422194566078471),(87,279808000370424893023302664236),(88,5192923329040788670459901453271092),(89,17614319690372888063741565640026431525),(90,8892344073304956895284),(93,51130847756321),(94,102266259734690),(95,309519165997544756919495245870),(97,963886880570277940),(98,1013429225250422836),(101,572025879736934494),(105,53332488618001),(107,7584096348),(112,15089819494550180372486),(113,572010484829118496),(114,1144053409076641879),(115,56631627399206),(116,1035941177349095608),(117,1013428123457339524),(118,828761845627920469),(120,9445881516150925041883),(121,9335065932723052249140),(124,55531914207237),(126,1148550411634614494),(127,57181383073797),(129,10773348923201055662084),(130,68723436593188),(132,572019281996062807),(133,9408979012007554146520),(135,2150190453584585897409895756611588),(136,4353900032388126547975),(137,32038674249289998237229062),(138,414377898989232148),(139,12349464745),(140,53332622876752),(143,563017029469773901),(148,1076417492459176023),(149,35667148993257142550298631),(151,468400752277356549),(152,981897982156111924),(153,68726255476821),(154,1643872141999194156),(155,572013783833829438),(156,4686036006805034360880),(158,563017030140862524),(162,1837537923642941517),(164,4649056922773817245740),(166,3837377681477190844452),(167,7932829615108083712095),(169,262463237818372264576912883718),(170,140200551743650),(173,122604070346862),(180,9445818464106941382829),(185,727944410248868926824579923974),(187,1148549861811667104),(188,262463237744567271133242507268),(189,3136216737647807332357),(204,486445391383175204),(205,277331515939669825596911108140),(207,963869836059918422),(208,1652879341253935148),(209,468429889603969032),(210,2271892347914856037619194541916176),(215,32989308690452),(220,572024230805119023),(224,1013431976379195590),(226,17114603735),(232,6571810230749138825169522901172273),(233,5704810549),(236,8523309088),(238,3020234784),(240,8302012231942960496709),(244,1085493417432424617),(245,2576175536713622981926657091674158),(247,88255274455431388676268036),(256,140200081981602),(257,12819202210),(258,6510256181),(261,4538430527368699109414),(262,574468258824014915266424414372),(268,80273342496835),(270,64877494984771),(271,572019281996005463),(272,224307217989731),(273,4612140932571314167849),(274,896305396087570564),(279,140203839586356),(281,562979093835259945),(282,1576329145255452749),(283,11953940565911115702276),(284,123707138424884),(285,116561924366468),(286,125358017388676),(292,563012079989465129),(293,17114833121),(295,981897982156013608),(296,563012082606710829),(298,126458200178887),(300,126457663250566),(301,495453140528414807),(302,12645793054724),(308,563000534983155748),(310,15053020595190753755202),(311,5152328797761643523429053203087534),(312,923326993851793540),(314,572024230804856911),(315,932334193106534532),(317,4685981958661636636759),(318,986377388634980484),(319,140204713058526),(320,77380144799408472895103136),(322,468418896635412488),(323,7315234848),(329,139103254085719),(333,9445818456959444779153),(338,38387453479846891496267846),(340,1026919682362122292),(341,69826572378191),(345,67),(346,139649252049001),(347,6778708053),(348,98966851813428),(358,5839167529),(375,68727060791341),(377,314473646016437503046470615084),(381,314468809833471633322033012780),(383,51682885550102),(387,4686036009552672604239),(388,62128917020713),(397,4685981958661636546622),(400,55531042127892),(401,68727664844845),(402,168798831569560898580547595256961442349097),(408,69826908110907),(409,8389001233),(421,123152013983796),(425,3557105681),(426,9335047913926496256052),(429,9335065932723455115348),(430,2150175606465544500002193808932908),(433,2150158270771006118239079124811820),(435,6510329941),(445,8388943889),(457,140203706245310),(463,123709756735703),(465,77077913376038260135559344),(470,62126568210473),(481,468400752277372935),(487,9482765963555997745204),(491,15503630505),(492,69827377872990),(502,1035953270701236276),(504,8302021240249244057760),(525,32039670540121858879045636),(526,140204713058535),(527,68725584339004),(530,60480052568151),(531,8302025743848468381841),(533,2109623158496576760461501847879684),(537,468430992404308006),(542,13429734148748914294828),(543,13429788193594314162220),(544,307042076661112988414421516332),(545,314473646569920896649327657004),(551,35667481111223211886567503),(558,7423676388583081296061343298338879),(559,68726725271643),(564,8523849825),(566,139102583685172),(573,69826371084375),(575,68726724976693),(576,8302025743848468627616),(577,9408852910117267865652),(578,68726724984891),(583,15302197353),(584,56631157776406),(585,544758907138607916221928480809),(608,16979255381),(610,572022030170824763),(622,16107503721),(623,123153758814260),(625,88860401641707632199393320),(628,69826371108926),(629,68725987065888),(633,171521921191263944284595012889902859173910),(641,3557064724),(643,1769950938648330244),(644,1787965337157812228),(645,414377898519330836),(646,1751958533056086060),(647,67294560868462422296364261772089245700),(648,12645591728132),(649,1842008532686258180),(650,68915413032346338462171156),(652,15436906601),(653,262470492037476332790842802182),(654,126455917649972),(655,16979230772),(658,3219749),(661,1080990366486569012),(663,508967238012510256),(665,3350823),(666,1769972931565568044),(667,14352044320389790793794),(668,1783483730447679532),(669,14499618272979467206722),(670,1819512527466643500),(671,1842030525603495980),(673,3350833),(674,1153061707238965410),(675,55528894308372),(677,3252549),(681,14794766178158820032578),(682,14942340130748496445506),(683,14610298737421724516418),(684,99515802632276),(685,80273342496875),(688,131953475788852),(690,1026900988382969956),(692,954843394345042004),(693,1134987379439861884),(697,14462814868921438027822),(698,6510190624),(699,1143994578694602878),(701,1080944183911415920),(702,963850593599782998),(703,1035908187637710950),(704,1008886589873487968),(705,490949539357368390),(706,508962288934658065),(709,810728206269186100),(713,98964368818228),(716,8389492795),(718,9445818460806795092077),(722,3837377668281373466665),(723,69822142816288),(726,1044962121505644678),(728,57177356402705),(730,1013423728363831441),(733,2150098844208105591415719610859524),(734,15053034108739421585474),(736,62129789829200),(741,9335137992517187502225),(746,4649079464411789738028),(748,4169432590551452295173),(753,3557163040),(760,468400752277233669),(765,572019281996062790),(766,118761685328007),(767,53332421566496),(769,486445941273698389),(771,572019281995980887),(772,139652338999382),(773,1035926876180766772),(774,9335034403677772824780),(775,119990241451739539201769476),(776,8855473082259450224692),(777,139653278580841),(779,125356406022196),(780,139653412798569),(781,138553766936681),(787,64878367359026),(795,1148550411701772486),(802,29140078370836),(806,1148519066962272343),(808,1148550411634647238),(813,468418346409451527),(815,1071984270166900942),(817,16912310325),(819,262474119626695511910847709250),(820,572019281593229374),(821,14610384314611676856352),(824,69823015288879),(825,572025880072405054),(826,4169432590551452295176),(828,37783470270965980770877486),(829,51682885394454),(831,69827377725500),(832,123709555146888),(833,4353927054535982620742),(834,59380540940324),(835,977373484559269928),(836,17114267814),(837,508966138500743209),(838,2089144),(839,572025880072536158),(840,1843415),(841,37480722203630075017445425),(842,47834460618772),(843,69827377872958),(844,12348424224),(845,69827176415294),(846,262470492037476332793191841836),(847,891805644482478215),(848,69825901322327),(849,17114530007),(850,12415565864),(851,68723637919792),(852,468430992873914404),(854,572022030372397118),(855,12349349948),(857,1148550411231887568),(858,1144045712428294318),(861,69827377766453),(863,68723033915428),(865,13540387581146570522690),(866,2271904730338006202848682145497134),(868,62126433837088),(870,554002134774620196),(872,3984965149814021595204),(873,3837377660034230853670),(875,69827377856604),(877,727944410248868925175312482327),(880,68723033899040),(881,508967238012370985),(883,1026919676791791668),(885,68726725189692),(887,53332488224785),(888,4612194982366663966773),(889,68725651431484),(890,563000536661000252),(891,508962288934977606),(892,262463237744553761983627837444),(893,53332018872340),(894,53332622876704),(896,17114710238),(897,454892702174330888),(899,563000534983155732),(902,68727664713781),(903,1085469776657326242),(905,68725315903541),(909,17181958369),(910,4353927054535982620710),(912,314470321470415540720478142508),(913,4353900032387120152614),(916,38387748713329811161399358),(917,77380144799411771631329440),(918,69827377668149),(919,563017031214735420),(923,56631627538470),(924,4353900032387388325910),(925,69827377741886),(928,8855473099851636269140),(929,56630687973398),(932,15503655047),(933,4353927054535982506022),(935,12348547111),(936,4685981960860727042096),(937,140202632265839),(939,468429892288651341),(940,1135032458745126981),(941,2089141),(942,56631157776466),(944,454896551270432809),(945,563012082606710825),(949,563007134804615245),(950,53332018855968),(951,53332421550148),(952,69825498669088),(954,140203706212542),(956,1144034165945630846),(957,16912310332),(958,8389484636),(959,68725651243067),(960,8389361723),(961,572024230804594735),(963,572022030170726447),(964,307042983687519092713074475052),(967,1148557009375576286),(968,17181958366),(970,1148557009375445182),(971,68725651120160),(972,15436415081),(974,4353900032388126400519),(976,4353900032388126990415),(979,8523595835),(980,12147720276),(984,69827377455136),(985,1026940575633997924),(987,15503704199),(988,8389533713),(991,508967238012370989),(992,698225990771489792647470661644),(994,2271899778577775274351287710793772),(995,9445818460806795624557),(998,1819512527466668073),(1000,981902380337037398),(1001,21103766325432849875462237062840041516),(1003,122408425186410819356295234),(1004,119688342092277903713206338),(1005,1004420928631717972),(1006,468429892288561160),(1012,10847149425138585632807),(1014,68727664902197),(1016,62128917299232),(1017,126458334470278),(1018,531486885349703759),(1019,1324083581899038729),(1022,6789217039383924539477),(1023,572025878461734974),(1024,9445818464107209556049),(1025,9445818464103182475345),(1026,307042983687519092713074475045),(1027,468429893161099300),(1028,55531511914516),(1030,436899747497435168),(1033,9408370959529418702918),(1035,69825498636373),(1036,5704802357),(1038,3557179412),(1042,6510067772),(1043,8389115936),(1044,17114521813),(1046,9445881516150522241214),(1047,5704687666),(1049,14497276111),(1050,101166412365969),(1051,1153061707239088283),(1054,572025879736934462),(1056,981901280825409620),(1058,128108541542441),(1059,1359935),(1060,1892521),(1063,68726725247029),(1066,62126568153129),(1067,311992929976338370547801489474),(1069,12818284592),(1070,13503584177088541343783),(1073,563003285440069692),(1075,15101255878),(1077,8389402718),(1080,6510313489),(1082,16107995241),(1084,68727664771117),(1085,999917878961578119),(1087,2576128491667288936085707345477676),(1088,55530706485316),(1091,1134986279256858705),(1092,1008926177124515936),(1095,17047535735),(1098,69824827506767),(1100,68725181481013),(1102,12752068774),(1109,436895898468458528),(1113,14832099453),(1115,4501537032623068954643),(1121,17114710111),(1123,55531041890324),(1125,4612235519711716900941),(1127,6510051376),(1129,2150190453584401461496005454520324),(1131,1819524075560099884),(1133,1556661),(1139,17114521798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2625307,get4 s2625307 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2625307 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e1c280c50615 0x7b41a6867f0bee 0x17a203fc0070bce 0x1fe1a6807f01ae) (w 0x1e2421f845b0269 0x19a422a8074813f 0xf241e68163013e 0x31406d80b080eb)) (q (w 0xd9a04fc5f508da 0xe543c740b186d2 0xaf408c40c188c6 0x11bc2f0878906e6) (w 0x8fc18840c9898e 0xe94130836901af 0x58c064833d0eae 0x1dbc23688070792))) (q (q (w 0x117427340c9880a 0x32424d80888203 0x147c064c5eb0dce 0x17a41e7809e8233) (w 0x131c2f584050232 0x2d41da409f88de 0x31407983850216 0x11b2079c4f708da)) (q (w 0x42e04f85f70d46 0xb0c15e87890da1 0x2f40ab80d50756 0x178418e832d106e) (w 0x11942cf846f080a 0xd0426384f70f1e 0x84c3b786928233 0x3541d582bd0da2)))) (q (q (q (w 0x4c422384d903aa 0x1e540fb83410232 0x131c27b84050bc2 0x179437383990233) (w 0x17a4236810b062a 0x101404f85f701e6 0x1dbc402410b8bd6 0xa7416186d1029a)) (q (w 0x1b9c06a83a70756 0x42c19783550bca 0x27c2fb80f30bd2 0x131c2f584050bc2) (w 0xaf41d2409f88de 0x141dc40f386e6 0x22cc2fa4005877a 0x48e37785888217))) (q (q (w 0x4d625284690be9 0x17a20a6c8290bee 0x5360a681518d22 0x17d20b0c0db0009) (w 0xd5c0984167894a 0x235c3c382148307 0x60e1a881828317 0x64603784990465)) (q (w 0x6820eac4b30c11 0x1ffc08084c502ea 0x12dc25d837508f6 0x7f600a857a8343) (w 0x18a433687130c71 0xa9c18f86c48413 0x1a6c272816f08e2 0x131c3bd84af041e))))) (q (q (q (q (w 0x19fc25d87ed051e 0xd5c127421383ce 0x36c1f8423386a2 0x5b4144869c84af) (w 0x1e0410b821109ae 0x15d434e42738f2e 0xa3c36141d983b2 0x12bc33f84d3007e)) (q (w 0x12ec26a831f0976 0xfe34b873b054e 0x12c4073885d0d05 0x94e129886684f3) (w 0xa7c21e823104c1 0xa4621185550556 0xa436b82890b05 0xa7c32d85088053))) (q (q (w 0xb9c174869d0522 0x15c434782ff05fa 0x14f429f853910fe 0xa561ac835a8523) (w 0x782156c0dd0b69 0x12e422741e1862e 0xac620287dc855f 0xc6a13dc3f504f5)) (q (w 0x10242ec42d587ea 0x9be14b826e85b3 0x183a14bc4b50e51 0xe2c034421d843a) (w 0x1861ff806080d3 0x19aa16ec4090ce9 0x11cc0e842df8efa 0x9ce3be827283a3)))) (q (q (q (w 0x7a2182c3f90cb9 0x1942106c107041a 0x5c009800d044a 0x13ec078430b8ef2) (w 0x556004815481e3 0xb5c18584050f65 0x1184078816905a2 0x52c27d84db07d2)) (q (w 0x50c0dd84f081e3 0x34016837f027e 0x122c16882d70476 0x67422281e9020e) (w 0xfa407887990a32 0xe342a2402d89f6 0x1c01684fb0012 0x102c104402d85d6))) (q (q (w 0x1304255856105d6 0xb4078c2f910ea 0x340fe402d800e 0x189c33384a0820f) (w 0x3c60788006827f 0x23a0a5c4110bb9 0x171a0ddc4110bae 0x6ea104c4110956)) (q (w 0x86c19b813f0352 0xd41e9869505e2 0xc1c25d811f078a 0x12cc17084c10296) (w 0x9b209fc0070412 0x12841ba81ad0ef6 0x3842bc82210202 0xc1c104813f1032)))))) (q (q (q (q (q (w 0xb8425984bb023e 0xd41e980f108de 0x1304424814b078a 0x1c42482b5000e) (w 0x84c30b40e1805a 0xf4c3db83d703ee 0x186c2028605091e 0x1c01686130982)) (q (w 0x212424740e181c2 0xbe42d640f1800e 0x406070800707d2 0x12ec080870d0411) (w 0x177a078c00701e2 0xbe420880f10b5a 0x384016800707d2 0xbe42d6814a805b))) (q (q (w 0xb4070800707d2 0x12428e402d8982 0x130418285190956 0x192016c02d000e) (w 0x89418640e183ea 0x1940dc80be81e3 0x12cc25d837706ea 0x12f418f84d48203)) (q (w 0x4fe16188aa823f 0x18cc26084a50c45 0xa8415183d8835b 0x2dc05c867e8373) (w 0xa7c14e83d8816f 0x177425285cc8377 0x5c40ba83dc83eb 0x1061c080408437)))) (q (q (q (w 0x1d42110c75904cd 0x205c324423b87ee 0x15aa15ac66f005a 0xad2183c099012a) (w 0x1c0a581c90d1a 0xc2e04286fa856b 0x34e2ca888701a5 0x15e02d80570ad5)) (q (w 0x10ca189c0d9110d 0x4de1b881370e9e 0x88218dc4ab0c35 0x13c02f88870956) (w 0x29c256862b0636 0x221c3b642218396 0x12b431580cf106a 0xba110c1cb0442))) (q (q (w 0x18ec1108649062e 0x12b431581cb056a 0x33c18983aa8443 0xc4e256862b0682) (w 0x28c189807b0c91 0x26404a856b0396 0xb94047407b8442 0xbd4079808f85c6)) (q (w 0xd043ad866f0616 0x1ec05683170c92 0x25403e856b006a 0x72c11080850132) (w 0x18ac15a863b0cca 0x23c178407b895a 0x15c069407d85ea 0x3cc03e8085014e))))) (q (q (q (q (w 0xd4007866f0cca 0x21ea007c4ad0c56 0x192418b80ad070e 0x18ac15a863b001e) (w 0xd04324400f895a 0xad431d80ad062e 0x6fa02bc4ad0c56 0x3c02b8045808a)) (q (w 0x7740ec400f838e 0xd9c06a83730b4e 0x1254261807480af 0xc441b484e709d2) (w 0xac4133823f0586 0x192432a87590ede 0x7dc18b804f0956 0x71c0de80ab014e))) (q (q (w 0x19bc257800f060e 0xad431d86150cca 0x1ec0a584ad0c56 0xd04069400f8eb6) (w 0x3c06d80d90c92 0x106a007c4ad0c56 0x8b417a8321051e 0xdac0f6827280eb)) (q (w 0x1ee1d383ab053a 0x146a047c28504c9 0x91c1fc802908ae 0x12051c2e905ce) (w 0x34e27d82810906 0x96a07ec0fd0a39 0x125425e8435015e 0x13d20a5c4d509ae)))) (q (q (q (w 0x17b40c0846710b6 0x135426b814b0cf2 0xa642f082ef0f02 0x5342f3832f0306) (w 0x13ec2f9807f0bca 0x1fe2f480c5000a 0x1bdc151841b0111 0x144218814d0bca)) (q (w 0xb7416c868b0dc6 0x11b420185ef0592 0x21403a40898bea 0x13c02980510152) (w 0x17d4433846c80a7 0x2a404285148297 0xac415f804f00a6 0x37c0a5823f04c2))) (q (q (w 0xf142f7822d018a 0x14e04485e90806 0x11b4029814d0bc9 0x16142f240538bea) (w 0x14e029858902ce 0x12f40ba80b30795 0x1214397820f092a 0x1dac0c78077053e)) (q (w 0x7b4201842f0d16 0x14e02985e10bde 0x1de115876b04cd 0xea2044c0530be5) (w 0x7b403240b3857a 0x17ac04f80888297 0x22623682530946 0x179c01684a90bc9))))))) (q (q (q (q (q (q (w 0x162204fc5e902a2 0x26c054805b06f6 0x26e45982f680b7 0x9041db83690885) (w 0x8f4131835705ae 0x2a4027809b044e 0x211a04dc4af0976 0x7b42c5803f023a)) (q (w 0xc8c02d809b012e 0x17bc0a685e701b6 0x31425d83d30bc2 0xaa42f580530be6) (w 0x2242fa8121013e 0x69202dc5f70bd2 0x220409980550376 0x8fc14186e70562))) (q (q (w 0xe1c1cf830f0262 0x16c2f280c304a6 0x17ac1548053018a 0x17a404485f5013e) (w 0x4842fb85e10bde 0x15c06a877080b7 0x17942f085ef00af 0x16c09a805b0bee)) (q (w 0x1a940df405b8bee 0x16e02d85c70236 0x484352811b0d12 0x26e15c80d28113) (w 0xa04fc5e9018a 0x11b42fa85e703da 0x14c2f9809f078a 0x2242e384070186)))) (q (q (q (w 0x12a4061400380b6 0x22400185eb0412 0x1b8c22587748007 0x17cc02d84110592) (w 0x14e04485c70006 0x104402980270bd1 0x2242e3800300b6 0x9c23084f4804f)) (q (w 0xc02d839900b6 0x462001c05b040e 0x17d42c980c1045a 0x9e2fb832f067e) (w 0x43444e80810b8d 0x17b41f984b107ba 0x14e001846f0c22 0x16e34880b10bd1))) (q (q (w 0xc2f683f30186 0xc44061408185d6 0xc2f682eb07e6 0x7dc02940818102) (w 0x17a4040823f052e 0x17b41f980c30d22 0x1622029c2eb0006 0x1c0406c844b00e6)) (q (w 0x14c2fb839902ee 0x17b423783f30186 0x48a029c2eb0006 0xc42039c0cf01b2) (w 0x13d41cc846304b2 0x334438858900ce 0x14c2f9802700e6 0xc2fb8399040e))))) (q (q (q (q (w 0x13ec18b8160804f 0x9c2f440738732 0x14c2f985f700e6 0x15e02b85c6804f) (w 0x180c13085011005 0x136c2f586e70192 0x9bc10640738bd2 0x1c3c039841903d2)) (q (w 0x17b42cf81ff0406 0x136c35a823f05d6 0x6f400181c9022e 0xbac06183110392) (w 0x17842f785e900ae 0x30c01380530be6 0x42c1db405785d6 0x36c00280b509fa))) (q (q (w 0x17cc02b8317073e 0xbac061802700a6 0x147417580c300b6 0x7e416a40058006) (w 0x17840f6821f0202 0x53423685f50bce 0x9e2f985ed0bca 0x57c00f8333059d)) (q (w 0x14dc07085490abe 0x182c212802910fe 0x13941bb81fb0a3a 0x17bc198868f08f6) (w 0x179c2f684b10bc2 0x53423685f50976 0x9c1cd846f0bca 0x28a029c003000a)))) (q (q (q (w 0x12443ae849b0f3a 0x15e25885e10bde 0x162439b80550fed 0xaec16d801f04ca) (w 0xcbc06280db076e 0x14dc33f85310a92 0xda41ba81eb0aaa 0x1474305802900ae)) (q (w 0x11b42fa85e10bde 0x142f2814d0bce 0xc2f6845708b2 0xc002802700a6) (w 0x1409a85e4804f 0x14c01385e880a7 0x203415e8272804f 0x35403d40538756))) (q (q (w 0x17d42f385e1068e 0x142f2814d08da 0x7b413983aa80ab 0x1542f44057868e) (w 0x7dc3a9842480ab 0x179c25488270bd6 0x17dc0a6846d0bea 0x142f28369004e)) (q (w 0x17aa02dc0030bda 0x17cc15d80110952 0x17842f780d3076e 0x314008c3f90962) (w 0x11b42fa805b019e 0x1794197814d063e 0x15401385f7000a 0xc2f683f906d2)))))) (q (q (q (q (q (w 0x440f6811e80b7 0x17dc00285e50632 0x17b41b48055004e 0x1fa008c0cf0006) (w 0x9c2fb801103da 0xfe41b480550736 0x4606780030bda 0x60424a87f50cf1)) (q (w 0x1ce10b84d509ae 0x60434e853f0289 0x11e416280ae80f7 0x132c3fa807b08fa) (w 0x52203dc495097a 0x182c11c407f8bde 0x1e04258807f0436 0x147c2fa80110f2e))) (q (q (w 0xfe4002802700aa 0x1fe02d80030bda 0x8fc30581c10bcd 0x7442a582de8103) (w 0x10d403f82150302 0x17bc039807b09a2 0x1e041cd84b10bc2 0x147c2fa80110f2e)) (q (w 0x20402d85ed07f2 0x1794013805506d2 0xf72039c003000a 0x9e203dc16b02de) (w 0xfe425883c10f42 0x117c14e885680ff 0x1fc2b8843d003e 0x1e043cb853f0af2)))) (q (q (q (w 0x8d41fc82df0a96 0x17842f7853f0ace 0x7e3cb87810736 0x12c410d807b0429) (w 0x4403983f9003e 0x16c2f6851f0bea 0x9c02a83690102 0x4600180050bca)) (q (w 0x5342f380030c15 0x26a00fc0050bca 0x18a02dc3190736 0xc8c02d85f3085e) (w 0xbf4341849705ce 0xa0c2f583ed003e 0xdfc1c481310952 0xc2f684b10bc2))) (q (q (w 0x15400880270bee 0x53423685f50bce 0x204a00fc0050bca 0x16e123875d0936) (w 0x4401385f70a56 0xc2f684b10bce 0x18e00285e5029a 0x7c03180fd00b5)) (q (w 0x17dc00185ed0962 0x179c02a8011004e 0xe00285e5029a 0xd0c1d2828909a1) (w 0x4606a8056800b 0x47c1d5829d00ad 0xe24395401f83da 0xdfc1c487d0804f))))) (q (q (q (q (w 0x1a740c087c480ab 0x18ec15a862a80af 0x18e197822280b7 0x192039c1a9116d) (w 0x12c4319407b83e6 0x12430e407f8966 0x1f4401688408103 0x18cc01686228113)) (q (w 0x27e25680028137 0x194051c163036d 0xa4c31740af83e2 0x2d624c87ec8163) (w 0x18c24940c18366 0x30e3b1863a80c7 0x110c062c2410521 0x10bc21a80568193))) (q (q (w 0x15e0c484d70f02 0x1732066c6cd0fd9 0x7b42ee40d3845a 0x5c009810681c3) (w 0x7c401884d281fb 0xefc1c482328063 0xdfc1dc4101877a 0x4041688233049e)) (q (w 0xa1c43f41018502 0x41e14780d10f62 0x34414380c50fa5 0x19fc14781070f4e) (w 0xc0f387ed006e 0x177c18e84ad0976 0xb6c27d824f0b0e 0x17241db83b905ae)))) (q (q (q (w 0x11bc17586870bae 0x12942ee84b30466 0xa062c5d101b6 0x127c14884ad0062) (w 0x12cc25d88950372 0x1b1429684e28063 0x172419d810b8a76 0x12942ee846f0bae)) (q (w 0xc40a541178506 0x21e43ae81a08063 0x42c08b82e70cfe 0x11bc2eb85c90062) (w 0x7e40fd82830976 0x12942ee868f0e76 0xe042ef824f0966 0x17440628369071a))) (q (q (w 0x31626380e08063 0x6ca085c36f0165 0x85c0b6807106c6 0x15c2ed41178422) (w 0x1994252862480af 0x27604e80028233 0xa04ac0950005 0x129c00140998132)) (q (w 0x47e2558002823b 0xa090c1c70005 0x1ea400141238eb6 0x4ce2ac80028263) (w 0x39209ac7fd0005 0x236c00140e58356 0x3e0078002828b 0xa076c0ed0005)))))))) (q (q (q (q (q (q (q (w 0x5ec0db4003833e 0x1f5c06540938126 0x536246820a8297 0x1882078c00901e1) (w 0x1a4431d41518d52 0x130415a41618c92 0x5b6024811e82cf 0x11fc07b828f0879)) (q (w 0x14a0a3c147020a 0x14e2e785d101c2 0x17720bbc33506b9 0x174406a85c900a6) (w 0x14e1cd85dd068e 0x1e620bdc16703e9 0x120401883e90cbe 0x112c0fb832f01b6))) (q (q (w 0xbe434787ff0cfe 0x1a1c2e884b302f6 0x36c080403185d6 0xc4080c5df09f6) (w 0x7b443585d10d0e 0x15a018c2eb02f6 0x13542ef84bd0d66 0x7dc070867f041e)) (q (w 0x175c21382ad065e 0x5ec14c84a50b92 0x37c16986910b9e 0x60627d882c80af) (w 0x19fc1a7833b05f5 0x61c0fb81810bbe 0x34419982110bb6 0x17242eb80e10f72)))) (q (q (q (w 0x173c0bd84a50532 0x15e02b85870d22 0xdc16d81070b0d 0x135406d83b700ca) (w 0x12ec070803106d2 0x129425985c90bae 0x8cc34885cf02f6 0x174a018c10100ae)) (q (w 0x30421781018952 0x31604280c5013a 0x89c04f86f10201 0x176c11980c505ee) (w 0x5ec01884dd00ae 0x322018c6910b9e 0xc6401840578976 0xee01d85128063))) (q (q (w 0x174425282f900a5 0x5d41ec40538062 0x1f1428687d70d5a 0x10f4079856d0ade) (w 0x177a062c4af099e 0x131c070867f1052 0x173c01885d1068e 0x12942ee403180a6)) (q (w 0x58c23c40318062 0x14e0f181890362 0x312064c4a30bb9 0x1b5c00281cf02ca) (w 0x12ec339813d067e 0xc40b685cc800b 0xb242e040c98192 0x41e04881148203))))) (q (q (q (q (w 0x1f140cd82a70661 0x1e0c0b5814c82c7 0x9ac008414d896a 0x14f422c86968023) (w 0x52c062416591ae 0x3cc43c801102ca 0x1e0425d867f0dae 0x1f6005807c8023)) (q (w 0x9a2062c8d71049 0x79c4278863078e 0xd3437a40f3867e 0x74c08e85dd01c2) (w 0x173406485d301a6 0x10441e140318062 0xcc40fd887e8193 0x113441e80cb1196))) (q (q (w 0x652037c4bb00de 0x39c2a18265024a 0xddc0b185bd034a 0xfe4257815f05e6) (w 0x69402140cb848e 0xddc15240438aae 0x6ba069c1bb08ae 0x3860ed878105da)) (q (w 0xea092c3ef0c05 0x6e13382610036 0x163a01dc40900c5 0x18c20a5c58d0982) (w 0x129430e8091118e 0x74a0b1c11d0946 0x50c018416b845a 0x3c076863e8287)))) (q (q (q (w 0x14ba0b6c11d023e 0x5d631686290e82 0x15942b48407000d 0x60e206800682f7) (w 0xc20c4c619000d 0x3dc066405980b2 0xe5c1c88888819b 0x163c016858c832b)) (q (w 0x1160908044833f 0xf2407c806b00e9 0x47c31883c103c2 0xb404d879900f2) (w 0x1882035c03100fe 0x188c12380e7023e 0x1a7c086806b0c3a 0x3440cf8067009a))) (q (q (w 0x29c0568085013a 0x1d243488255008a 0x484067803500da 0xe0168002806b) (w 0x29c0568133062e 0x3c400140458242 0x26404a80a50266 0x13608e800e8007)) (q (w 0xb408f863101da 0x32c1074067862e 0x7dc01f80370676 0x7b425d867f00ca) (w 0x4c40308077037a 0x12cc208811f0c42 0x19c30e862d0c4a 0x3440cf88350062)))))) (q (q (q (q (q (w 0xc0178319062e 0x33c01a8045009e 0xe6c15981210246 0x27c0b6861e8007) (w 0xe06a80030242 0x1e9c148824700ad 0xd1c2c04035896e 0x116252856a807f)) (q (w 0x15202bc1670231 0xe1c0ca4055870a 0x19e1f582ae80c3 0x66a035c0dd084d) (w 0x10843e2406d8842 0x1de0b7814c80eb 0xda04ac1e70181 0x93406940378976))) (q (q (w 0x27621a81d08133 0xc2052c72d02cd 0x105401840cb833a 0x34e20b8030819f) (w 0xc206ec1970061 0x174018405f80be 0x39e0e4803080bb 0xc2076c11b0061)) (q (w 0x50401840f18276 0x1be25a806e8063 0x9dc13e808b0c19 0x15ac022800904e2) (w 0x18340a783668117 0x24138827704fa 0x22242b580450ad2 0x9c413b827d0116)))) (q (q (q (w 0x1403040458012 0xcfc008400586d2 0x219c47388890aee 0x9c411282190ab6) (w 0xf14022827704fa 0x7f4209857f0ad2 0x7f420980468023 0x1aec2bb40118022)) (q (w 0xc44002856880c3 0x5410c855b008e 0x239c2bb8271008a 0xf141e984b1044a) (w 0x112c0ad8310800b 0x7f432883e10aee 0x460088225008a 0x1600880050afd))) (q (q (w 0x1ca008c0b50d7d 0x234c08781b10996 0x10ec023857d0e6e 0x3dc07c8685020a) (w 0xf4c022855b0432 0x15f200ac3c10962 0xf4c02380e70c9a 0x15fa00ac09f002a)) (q (w 0x8940fe80150c6e 0xac023857c80e7 0x15fc00a857701ce 0x562548565008a) (w 0x54069807300c1 0x114254856503fa 0x15dc0dd8116802b 0x64346826701a2))))) (q (q (q (q (w 0x17c21c83c70676 0x6dc04a8707009e 0x86401780850d02 0x101407381f30ab6) (w 0x542c08319008a 0x5625485650012 0xfa00cc1f30075 0x11403182230632)) (q (w 0x1594208804503e6 0x5e200ac0150952 0x5404f403b80a2 0x5409a8568802b) (w 0x47c2b286a5008a 0x16044338088807f 0x15a401f833f008f 0x9c41128045002a))) (q (q (w 0xfe004827704fa 0xf140bd80eb0af9 0x218a01fc03f002a 0xfc2c0822d03da) (w 0xfe02280150ad2 0xfe01f811f0ac9 0x11400280f30ac9 0x1415b857c800b)) (q (w 0x542b4803f0012 0x19440528576808b 0x1142b283f90afe 0x15a4002857d000e) (w 0x24112803f002a 0x9f413b804703fa 0x54004822504e2 0x127426783ca800b)))) (q (q (q (w 0xe9a00ac1b5036e 0x39c0df401f803e 0x32c06e80bc807f 0x1c0c01d86d2808b) (w 0xcec05f403b8812 0x6cc0118102808f 0x14d40ef81a7020a 0x20cc07440238a4a)) (q (w 0x3b401f4061861a 0x1e040a38002807f 0xccc02140738f62 0x1cc0b287cd0646) (w 0x1a8401485550ade 0x26400384bb048e 0x1924321860100de 0x27a039c2f90162))) (q (q (w 0x180403a815f0dc2 0x99402288008113 0x112c3908039039a 0x1cdc212832302e6) (w 0x22201cc2470976 0x10b401c804301a2 0x187c2d781ed00ca 0x9b429984db0a02)) (q (w 0x91c01480990d42 0x1804037864700e6 0x192400384b30c86 0xe61fc82f90162) (w 0xe4022c03f0c81 0x1c04f861e80df 0x47c31f840700e7 0x12430f408980de))))))) (q (q (q (q (q (q (w 0x2c432480890952 0x12a430f408b85f2 0xc8c43f8034813f 0x1fb414784070ec6) (w 0xd625d81e709aa 0xdc01a808b0c7d 0x2240f3821303f2 0x12cc321860100de)) (q (w 0xe417c80b10c92 0xc201cc4df006b 0x1a32018c0ed01a6 0x1c04f406f81ce) (w 0x1b4a044c63f0822 0x83c0b88089080e 0xe40f3806f02fe 0x192c17c80b10c92))) (q (q (w 0x12cc3a5408b806a 0x2d60ef81ae814b 0xc0205ec2370141 0x15ca05fc3030542) (w 0x1cdc3ae8023054e 0x22c01a8643014a 0xd2c17c80b10c92 0x6fc07686410e6e)) (q (w 0x39c100815708de 0x32e2d780350c96 0x192a069c0ed037d 0x32a06ec0350d12) (w 0x91c06e810d0e46 0x12cc07380d30c82 0x3b439c86408197 0x1902069c4b3021a)))) (q (q (q (w 0x32c0df80ed07f2 0x10ec37c40cb81ce 0x4ac08281a90462 0x3dc3b085a5019a) (w 0x22c3218601080e 0x2c432481e70966 0x27c31f40cd85f2 0x18fa04fc0cb019a)) (q (w 0x27c24f87610952 0x19240f380cb0c3e 0xbf204fc2f90162 0x1184328823f1186) (w 0x101c1fd863f0c82 0x192c04f800705c2 0x27e25980cb006a 0x27c03984110195))) (q (q (w 0x4140a486a680e7 0xf9204fc011086e 0x8fc32080ed019e 0x1924003809d04b6) (w 0x191c23882f90162 0x153404f847300e6 0x41424e84370a7e 0xd432186bf0022)) (q (w 0x192403986470116 0x134a008c2f90162 0x29436d8471092a 0x43432080d3048e) (w 0x50c07883e9019e 0x2c432484b301ce 0x164402f817d05f2 0x14b403986470326))))) (q (q (q (q (w 0x22c32181590046 0xbe4058864903ce 0x18fc044801101de 0x7dc07381bc8023) (w 0x192404480110d4e 0x18fc08f82f90162 0x190407680dc8023 0xa2c25e869d00ce)) (q (w 0x213c3f6825101ce 0x180401c87630de2 0xffc2cc808b0c86 0x1cc3238011085e) (w 0x4617c80b10c92 0x18fa011c11d0c91 0x24428180f70946 0x192401184a50c3e))) (q (q (w 0x187c0b5863e8047 0x19242518649094a 0x4c00b8004806b 0x174002400d801a) (w 0x44317400580b2 0x5e1cc87908027 0x17e400fc347003d 0x166315803981aa)) (q (w 0x16a02ec0490069 0x39c05640678496 0x5e282801680e7 0x22605a806d0129) (w 0xde2045c04900b5 0x25625e8301017e 0x17fa04ec1ed0dd5 0xa343c4409f81aa)))) (q (q (q (w 0x17e43428151050e 0x276216809c814b 0x13e427881f710a9 0x45419c8440817f) (w 0xafc04885470c8a 0x112c37184790512 0x20641d681f709ea 0x1bc20681e5031e)) (q (w 0x131c00b40cb8732 0x2e00585ba802f 0x191a065c0170195 0x32e0e280cb040a) (w 0x60c06582050c5d 0xe3405f40cd80de 0x32c066808b00de 0x22c16686388117))) (q (q (w 0x1a62045c06f0196 0x1bc0c781210006 0x22c11740bf8116 0xc2430f408b817e) (w 0x794037808b0c52 0x5c05fc08b0262 0x7b41844017838a 0x187c0378629017e)) (q (w 0x18ac12580bf8116 0x20c40e40cb8116 0x28412e85090107 0x215c2a5821d046e) (w 0x11e414482bf0aae 0xc741c9844b0dc6 0x28620684b309b6 0x20e12e80830a21)))))) (q (q (q (q (q (w 0x127c33d833b09e5 0x79c259881d0e0e 0x13542b18094819b 0x21c05c85070de6) (w 0x4340648083019a 0x28407e81c30506 0x1d8c0f386e109b6 0x20e259824903ee)) (q (w 0x103404180f5025d 0x7dc3dc858d055a 0xe6c2fc86250492 0x5c30e80bf0196) (w 0x63c045806f0c52 0x48c045806f0c52 0x7944678034802f 0xd60918049009a))) (q (q (w 0x1354269834900d9 0x20e27d871a809b 0x8a01ac035002e 0x98a011c06f040a) (w 0xa3c03a81270486 0x16643c080e1020a 0x79c20f8819030a 0x2c24a811080eb)) (q (w 0x5fc03a8539009a 0x79c0498819030a 0x48c02480228017 0x1260ef877e8047) (w 0xf1409288450f8d 0x1d60e28022809b 0x47a033c02300ce 0x11bc02686310016)))) (q (q (q (w 0xb403f863502fa 0x67c16d806709f6 0x5c01a806f031a 0x2e01180750136) (w 0x2c230809d090d 0xb6c03384fb02fa 0x1bc0c68075033e 0x2e00b8023006a)) (q (w 0xfa41fd83a30135 0x1d40cf82db0016 0x5f400b806f031a 0x162005c023006a) (w 0x2c30f801704fe 0x2c26d87db0047 0xda409484ee806b 0x5c005862b09ee))) (q (q (w 0x21ac0058623040e 0x187430f802306d2 0x162011c0350016 0x5c011861f083a) (w 0x104400b80830016 0x5e414800b80de 0x8e18a80e700c1 0x18b200fc0d5003d)) (q (w 0xd043164035840a 0x17ec3f4871c809b 0xd142de84410a66 0x1d0403b81010f7e) (w 0xdcc1a081750c46 0xb243f883ab009a 0x35c1324059911e 0xfc02c4061809e))))) (q (q (q (q (w 0x1fc41d5831f068e 0x16615980170592 0x16602c82050c51 0x1f4a033c0e7014d) (w 0x1d62aa84af0316 0x45201ac0170069 0x244404850b03de 0x1db41ce807d0002)) (q (w 0xacc2aa87d90a52 0xd41b68373027e 0x637e82f900f2 0xc41e280a50c45) (w 0x56411b80e700c2 0x235c043808d0036 0x178c108811702fa 0xda435d846f03ca))) (q (q (w 0x9b43ec854b0fae 0x1dc431285f906e6 0x6e00b862d0aea 0x235c043815d0f81) (w 0x84408b839d03f2 0x14840f285e30036 0x18943eb83730aa6 0x18b43b885750bf2)) (q (w 0x214033401b802e 0x189403a807101b2 0x5c31687710bf2 0xb2c15e858d00be) (w 0x15d4237801b0752 0x606a80590002 0x8141fc803f0c45 0x175412440018002)))) (q (q (q (w 0x24034401b8dc6 0x1604b80048013 0x2b2018c6910c7d 0x36c0178005800a) (w 0x8ea017c31901ce 0x63c2268607064a 0x68c4698760806b 0x118c0b4815480b3)) (q (w 0x6b432e40618302 0x1a6173885680cf 0x1c8434e821b0d2d 0x2643508029015e) (w 0x2d412384b107f2 0xc0c03482fe80e3 0x4b4064825f04ba 0x52415f82c502e2))) (q (q (w 0x64425982b30036 0x1a60c785f10492 0x2c31682050c95 0x19bc00b863a80eb) (w 0x7c421d806480ef 0x20e0eb81ae80fb 0x22e0f880a30181 0x1dc43eb80b30aa9)) (q (w 0x79406280d50aea 0x155446b801c8127 0xa4350867f00e2 0x79c1fc82470132) (w 0xa605b8070803b 0x12c20982d100c1 0x15c31a404b89f6 0x186045808880af))))))))) (q (q (q (q (q (q (w 0x18ca038c1630c75 0x1160228691007e 0x2aa044c31904ad 0xbc04d4005800a) (w 0x11417c803f0022 0x7e159801e8023 0x9c00640458022 0xc6406d80410502)) (q (w 0xbc009400d89f6 0x19ba017c01f004f 0x10601784a500de 0x19400e8029050d) (w 0x9c073802a803b 0x9a014c041008a 0x19c0738041026e 0xfc2528029060a))) (q (q (w 0x9c0178070804f 0x1bc0c4862c804f 0xe2014c03f004e 0x12ec01381e7027a) (w 0xacc00e402b8052 0x4c01681e70c4a 0xa4013802b0022 0x39c1fc81368023)) (q (w 0x4401f80670052 0x8440c388d6803b 0x15540f280d1042e 0x9940a582c70582) (w 0x15c159804f00be 0x19c12383f90d42 0x4402d8029007e 0x3ec089402b804e)))) (q (q (q (w 0x1d0c22c803d0a22 0x127c0d4825b07b6 0xfe4281881d093a 0x29c0428083048e) (w 0x39c03f80db0056 0x15c01f80670052 0x4402d801d0162 0x9c0404011804e)) (q (w 0x4600880710022 0x1401180c70065 0x39c01f8001062a 0x1abc03940018022) (w 0x17f43f9400581ce 0x4401f81e5000a 0x7602e861e800b 0x40028317062a))) (q (q (w 0x77404940018022 0x1e400082b301aa 0x582008c2f9000b 0x129425480310032) (w 0x19c2011c2f90002 0x992013c00102fe 0x1a74028824504ea 0x126419c802702a6)) (q (w 0x45404186450452 0x187c04881d3105e 0x1e415981e50046 0x4400084af05f2) (w 0x129427580768023 0x18b402681068047 0xcc1b480228053 0x3540f2802905f2))))) (q (q (q (q (w 0x4600880170c96 0xbe418a800500e9 0x4418a801d0022 0x461a98000800b) (w 0x420886910009 0x7c00bc071000b 0x6600c8630803b 0x140ea804b00fd)) (q (w 0x21401087d0803f 0xd3c030806b0112 0x7cc33f8037065e 0xb6c1e28319002e) (w 0x4c00f80110b1e 0x7e0028639003a 0xa6c02a80df0501 0x163c00f863d09f6))) (q (q (w 0x7400983190022 0x400c80050c72 0x740098319002e 0x12a43184019800a) (w 0x5c26380010186 0x187200cc019000a 0x5c0f980191132 0x1d8405e4017800a)) (q (w 0x23404381a70a26 0x155c08b869d0a96 0x774085817f04da 0x35433185e30aea) (w 0x1c159809f03ca 0x1400984a50002 0x12a432b4019802e 0x7743d8806c803b)))) (q (q (q (w 0xdc1a780610172 0x5c259807b0cfe 0x11a00fc1f30002 0x19fc01b813903f2) (w 0x9240f982b300f6 0x40c780170966 0x13c02c842a8043 0x69c054803b0256)) (q (w 0x1d840428087093e 0x195407b80ff0a8e 0x7942ca80df0952 0x425982b30022) (w 0x5c00c8319094a 0x72011c00500ae 0x6418c8063003e 0x34011800103e6))) (q (q (w 0x12a4329400d8032 0x6418c8063001a 0x36000802303e6 0xe6c383804900d1) (w 0x40f9877b0032 0x8c0108017094a 0x3242844019801a 0x6a415f81710aae)) (q (w 0x20c40e801b0292 0xd3c05d80b901ea 0x1b2401080190676 0x6441598249031e) (w 0x8c0f9877b001a 0xe9a006c4a50002 0x9c0ee80e302ee 0x189415981e501aa)))))) (q (q (q (q (w 0x1400983710f4e 0x34005862d0002 0x1442009c017000e 0xba440e879d011a) (w 0x1d74248849f0936 0x23a00cc0170966 0x10c14a8009009e 0x641b483770b96)) (q (w 0x91c35080110296 0xacc1e280e50136 0x1894005862d000a 0x1c00686290c56) (w 0x26009839b002e 0x10940cc82db0b39 0x16c404d88450296 0x2431080f701ca))) (q (q (w 0x14314801309fa 0x34315800b0002 0x14a004c017000e 0x1d0413d8035093a) (w 0xf1407282ab0136 0x18b400080050566 0x1c006862b0016 0x4c004846f002e)) (q (w 0x394084809a8023 0x2400980110c42 0x2c31680050c56 0x1600b8007001a) (w 0x18b400283c5003d 0x5c003800d0016 0x127c0d4850e8013 0x54082853d004a)))) (q (q (w 0x3dc03e85a50ec2 0x135401b86250566 0x2c31684bb03ce 0x5c2598007001a) (w 0x22008c0050002 0x1400886210042 0x1c006800b0c5a 0x60008411002e)) (q (w 0x40a24005823a 0x26000800e800f 0x22000c0010005 0x1c0fb8827000a) (w 0x2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h32 h36 h44 h60 h64 h76 h79 h91 h96 h100 h122 h123 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u91 (R u79 (R u76 Z544 76) 79) 91)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2625307 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u91 Z1592 91),(R u36 Z2659 36),Z4085⟩,⟨(R u1 Z417 1),(R u101 (R Z1904 u69 69) 101),Z2906,(R u1 Z417 1)⟩,⟨Z904,(R (R Z2193 u44 44) u171 171),(R (R Z3313 u96 96) u124 124),Z904⟩,⟨(R u32 Z1191 32),(R u79 Z2412 79),Z3871,(R u32 Z1191 32)⟩⟩,⟨⟨(R u1 Z41 1),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2710 21) 37),Z4116⟩,⟨(R (R (R Z533 u12 12) u15 15) u27 27),(R u37 Z1969 37),(R (R (R u57 Z2929 57) u58 58) u185 185),(R (R (R Z533 u12 12) u15 15) u27 27)⟩,⟨Z989,(R u37 Z2281 37),Z3446,Z989⟩,⟨Z1227,Z2444,Z3990,Z1227⟩⟩,⟨⟨(R u1 Z104 1),(R u36 Z1770 36),Z2778,Z4134⟩,⟨(R (R u14 Z695 14) u142 142),(R u36 Z2018 36),(R u57 Z3117 57),(R (R u14 Z695 14) u142 142)⟩,⟨Z1040,(R u14 Z2342 14),Z3550,Z1040⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),(R u57 Z2490 57),Z4013,(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩⟩,⟨⟨(R Z190 u100 100),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2837,Z4154⟩,⟨Z830,(R u57 Z2067 57),Z3231,Z830⟩,⟨(R u21 Z1082 21),(R Z2377 u78 78),Z3690,(R u21 Z1082 21)⟩,⟨(R u14 Z1510 14),(R (R Z2641 u113 113) u123 123),Z4036,(R u14 Z1510 14)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 Z1608 32),(R u36 Z2663 36),Z4089⟩,⟨(R u14 Z466 14),(R u37 Z1908 37),Z2910,(R u14 Z466 14)⟩,⟨Z924,(R (R Z2217 u105 105) u123 123),Z3321,Z924⟩,⟨(R u32 Z1197 32),Z2416,Z3901,(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z63 65),(R u36 Z1723 36),(R u101 (R u85 Z2736 85) 101),Z4120⟩,⟨(R u76 (R Z613 u75 75) 76),(R u37 Z1974 37),(R u122 (R u121 Z2980 121) 122),(R u76 (R Z613 u75 75) 76)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z2304 101),Z3495,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u57 Z1245 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3996,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z126 65),(R u36 Z1774 36),Z2803,Z4139⟩,⟨(R u79 (R Z772 u75 75) 79),(R u36 Z2028 36),Z3166,(R u79 (R Z772 u75 75) 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2346,Z3632,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u91 (R u76 Z1428 76) 91),(R (R Z2562 u58 58) u178 178),Z4020,(R u91 (R u76 Z1428 76) 91)⟩⟩,⟨⟨(R u79 Z334 79),(R u37 Z1873 37),Z2855,Z4160⟩,⟨(R u21 (R u1 Z849 1) 21),(R u57 Z2080 57),(R (R Z3235 u64 64) u191 191),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1106 85),Z2382,Z3773,(R u85 Z1106 85)⟩,⟨(R u32 (R u14 Z1514 14) 32),Z2647,Z4041,(R u32 (R u14 Z1514 14) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u60 (R u36 Z2667 36) 60),Z4094⟩,⟨(R u14 Z478 14),(R u37 Z1915 37),(R u57 Z2921 57),(R u14 Z478 14)⟩,⟨Z946,(R (R (R Z2222 u75 75) u105 105) u123 123),Z3326,Z946⟩,⟨Z1201,(R u79 Z2421 79),Z3909,Z1201⟩⟩,⟨⟨(R u65 Z69 65),(R u36 Z1728 36),Z2765,Z4125⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 Z1987 101),(R u60 (R u57 Z3001 57) 60),(R (R Z644 u5 5) u15 15)⟩,⟨Z1016,Z2330,Z3505,Z1016⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2475,Z4001,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u36 Z151 36),Z1791,Z2813,Z4143⟩,⟨(R u32 (R u14 Z791 14) 32),Z2045,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u32 (R u14 Z791 14) 32)⟩,⟨(R u85 Z1068 85),Z2356,Z3651,(R u85 Z1068 85)⟩,⟨(R u21 Z1456 21),(R Z2590 u113 113),Z4025,(R u21 Z1456 21)⟩⟩,⟨⟨Z353,(R u101 Z1890 101),Z2863,Z353⟩,⟨Z894,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3260 u123 123) u125 125),Z894⟩,⟨(R u21 Z1140 21),Z2388,Z3817,(R u21 Z1140 21)⟩,⟨Z1518,Z2651,Z4045,Z1518⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1659,Z2686,Z4101⟩,⟨(R u76 Z499 76),Z1958,(R u57 Z2925 57),(R u76 Z499 76)⟩,⟨(R u91 Z970 91),(R u76 Z2262 76),Z3424,(R u91 Z970 91)⟩,⟨Z1218,(R u79 Z2427 79),Z3981,Z1218⟩⟩,⟨⟨(R u1 Z91 1),Z1755,Z2770,Z4129⟩,⟨(R u14 Z684 14),(R u101 Z2000 101),(R u57 Z3013 57),(R u14 Z684 14)⟩,⟨Z1033,(R u14 Z2336 14),Z3521,Z1033⟩,⟨(R Z1335 u89 89),Z2484,Z4007,(R Z1335 u89 89)⟩⟩,⟨⟨(R u76 Z175 76),(R Z1814 u100 100),Z2824,Z4148⟩,⟨(R u79 (R u76 Z808 76) 79),Z2052,(R Z3208 u125 125),(R u79 (R u76 Z808 76) 79)⟩,⟨(R u21 Z1077 21),Z2367,Z3666,(R u21 Z1077 21)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z2616 u179 179),Z4029,(R u32 (R u14 Z1503 14) 32)⟩⟩,⟨⟨Z405,(R u101 Z1895 101),(R (R Z2881 u64 64) u184 184),Z405⟩,⟨Z899,Z2170,Z3293,Z899⟩,⟨(R u85 Z1169 85),(R Z2406 u15 15),Z3825,(R u85 Z1169 85)⟩,⟨(R u32 Z1557 32),(R u60 (R u36 Z2655 36) 60),Z4081,(R u32 Z1557 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u91 (R u79 Z1596 79) 91),Z2660,Z4086⟩,⟨(R u1 Z420 1),Z1905,Z2907,(R u1 Z420 1)⟩,⟨Z906,(R (R Z2194 u44 44) u171 171),(R (R Z3315 u96 96) u124 124),Z906⟩,⟨Z1192,Z2413,Z3898,Z1192⟩⟩,⟨⟨(R u1 Z43 1),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2716 21) 37),Z4117⟩,⟨(R u76 Z604 76),(R u37 Z1970 37),(R u122 (R u121 Z2977 121) 122),(R u76 Z604 76)⟩,⟨Z992,(R u37 Z2284 37),Z3449,Z992⟩,⟨(R Z1229 u96 96),Z2450,Z3991,(R Z1229 u96 96)⟩⟩,⟨⟨(R u65 Z115 65),(R u36 Z1771 36),Z2790,Z4135⟩,⟨(R (R u14 Z696 14) u142 142),(R u36 Z2022 36),(R u57 Z3118 57),(R (R u14 Z696 14) u142 142)⟩,⟨Z1041,Z2343,Z3551,Z1041⟩,⟨(R (R u91 (R (R Z1393 u75 75) u89 89) 91) u123 123),Z2511,Z4014,(R (R u91 (R (R Z1393 u75 75) u89 89) 91) u123 123)⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2840,Z4155⟩,⟨(R u21 (R u1 Z836 1) 21),(R u57 Z2070 57),(R (R Z3232 u64 64) u191 191),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1083 21),(R Z2378 u78 78),Z3752,(R u21 Z1083 21)⟩,⟨(R u32 Z1511 32),(R (R Z2642 u113 113) u123 123),Z4037,(R u32 Z1511 32)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 Z1609 32),(R u60 (R u36 Z2664 36) 60),Z4090⟩,⟨Z469,(R u37 Z1910 37),Z2911,Z469⟩,⟨Z934,(R (R (R Z2219 u75 75) u105 105) u123 123),Z3322,Z934⟩,⟨Z1198,(R u79 Z2417 79),Z3905,Z1198⟩⟩,⟨⟨(R u65 Z64 65),(R u36 Z1724 36),(R u101 (R u85 Z2742 85) 101),Z4122⟩,⟨(R u76 (R Z614 u75 75) 76),(R Z1983 u167 167),(R u122 (R u121 Z2981 121) 122),(R u76 (R Z614 u75 75) 76)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z2311 101),Z3496,(R (R Z1013 u28 28) u148 148)⟩,⟨Z1288,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3998,Z1288⟩⟩,⟨⟨(R u65 Z130 65),(R u36 Z1775 36),Z2806,Z4140⟩,⟨(R u79 (R Z773 u75 75) 79),(R u36 Z2029 36),Z3167,(R u79 (R Z773 u75 75) 79)⟩,⟨(R u85 Z1061 85),(R u14 Z2347 14),Z3635,(R u85 Z1061 85)⟩,⟨(R u76 Z1434 76),(R (R Z2563 u58 58) u178 178),Z4021,(R u76 Z1434 76)⟩⟩,⟨⟨(R u79 Z335 79),(R u37 Z1875 37),Z2856,Z4161⟩,⟨(R u85 (R u65 Z862 65) 85),Z2117,(R (R Z3236 u64 64) u191 191),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1130 21),Z2383,Z3774,(R u21 Z1130 21)⟩,⟨(R u32 Z1515 32),Z2648,Z4042,(R u32 Z1515 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2674,Z4096⟩,⟨Z479,(R u101 Z1932 101),(R u57 Z2922 57),Z479⟩,⟨(R Z957 u27 27),Z2250,Z3327,(R Z957 u27 27)⟩,⟨(R u32 Z1202 32),(R u79 Z2424 79),Z3913,(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z70 65),Z1729,Z2766,Z4126⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1988 101),(R u60 (R u57 Z3002 57) 60),(R (R Z669 u69 69) u78 78)⟩,⟨Z1020,Z2332,Z3506,Z1020⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2476,Z4002,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u36 Z157 36),Z1808,Z2814,Z4144⟩,⟨(R u14 Z792 14),Z2046,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u14 Z792 14)⟩,⟨(R u85 Z1073 85),Z2358,Z3661,(R u85 Z1073 85)⟩,⟨(R u85 Z1487 85),Z2594,Z4026,(R u85 Z1487 85)⟩⟩,⟨⟨Z386,(R u101 Z1891 101),Z2872,Z386⟩,⟨Z896,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3262 u123 123),Z896⟩,⟨(R u21 Z1142 21),Z2390,Z3820,(R u21 Z1142 21)⟩,⟨(R u14 Z1519 14),(R u60 Z2652 60),Z4046,(R u14 Z1519 14)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u37 (R u1 Z1666 1) 37),(R (R Z2697 u100 100) u124 124),Z4102⟩,⟨(R u76 Z500 76),(R u37 Z1959 37),(R u57 Z2926 57),(R u76 Z500 76)⟩,⟨(R u91 Z971 91),(R (R Z2270 u100 100) u124 124),Z3425,(R u91 Z971 91)⟩,⟨Z1220,Z2435,Z3982,Z1220⟩⟩,⟨⟨(R u1 Z92 1),(R Z1760 u100 100),Z2771,Z4131⟩,⟨(R u14 Z687 14),Z2011,(R u57 Z3106 57),(R u14 Z687 14)⟩,⟨Z1036,(R u14 Z2339 14),Z3522,Z1036⟩,⟨(R u91 Z1372 91),Z2485,Z4008,(R u91 Z1372 91)⟩⟩,⟨⟨(R u76 Z178 76),(R u36 Z1819 36),Z2826,Z4149⟩,⟨(R u79 (R u76 Z810 76) 79),Z2057,Z3211,(R u79 (R u76 Z810 76) 79)⟩,⟨(R u21 Z1078 21),Z2369,Z3668,(R u21 Z1078 21)⟩,⟨(R u32 Z1504 32),(R Z2618 u179 179),Z4030,(R u32 Z1504 32)⟩⟩,⟨⟨Z406,(R u101 Z1896 101),(R (R Z2884 u64 64) u184 184),Z406⟩,⟨Z900,Z2188,Z3298,Z900⟩,⟨(R u85 Z1171 85),(R Z2408 u15 15),Z3854,(R u85 Z1171 85)⟩,⟨(R u32 Z1562 32),(R u60 Z2656 60),Z4082,(R u32 Z1562 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u91 Z1597 91),(R u60 (R u36 Z2661 36) 60),Z4087⟩,⟨Z459,(R u37 Z1906 37),Z2908,Z459⟩,⟨Z908,(R (R Z2195 u44 44) u171 171),(R (R Z3316 u96 96) u124 124),Z908⟩,⟨(R u32 Z1193 32),Z2414,Z3899,(R u32 Z1193 32)⟩⟩,⟨⟨(R u1 Z44 1),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2719 21) 37),Z4118⟩,⟨(R u76 Z606 76),(R u37 Z1971 37),(R u122 (R u121 Z2978 121) 122),(R u76 Z606 76)⟩,⟨Z995,(R u37 Z2287 37),Z3489,Z995⟩,⟨(R Z1230 u96 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3992,(R Z1230 u96 96)⟩⟩,⟨⟨(R u65 Z117 65),(R u36 Z1772 36),Z2792,Z4136⟩,⟨(R (R u14 Z697 14) u142 142),(R u36 Z2023 36),Z3129,(R (R u14 Z697 14) u142 142)⟩,⟨(R u21 Z1044 21),(R u14 Z2344 14),Z3610,(R u21 Z1044 21)⟩,⟨(R u91 Z1422 91),Z2541,Z4016,(R u91 Z1422 91)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2841,Z4158⟩,⟨(R u21 (R u1 Z842 1) 21),(R u57 Z2074 57),(R (R Z3233 u64 64) u191 191),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1085 21),(R Z2379 u78 78),Z3756,(R u21 Z1085 21)⟩,⟨(R u32 (R u14 Z1512 14) 32),(R (R Z2644 u113 113) u123 123),Z4039,(R u32 (R u14 Z1512 14) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 Z1614 32),(R u60 Z2665 60),Z4092⟩,⟨(R u14 Z476 14),(R u37 Z1911 37),(R u57 Z2919 57),(R u14 Z476 14)⟩,⟨Z936,(R (R (R Z2220 u75 75) u105 105) u123 123),Z3323,Z936⟩,⟨(R u32 Z1199 32),(R u79 Z2418 79),Z3907,(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z65 65),(R u36 Z1726 36),Z2753,Z4123⟩,⟨(R u76 (R Z616 u75 75) 76),(R u101 Z1985 101),(R u122 (R u121 Z2982 121) 122),(R u76 (R Z616 u75 75) 76)⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R Z2325 u105 105) u125 125),Z3500,(R (R Z1014 u28 28) u148 148)⟩,⟨Z1294,Z2467,Z3999,Z1294⟩⟩,⟨⟨(R Z139 u75 75),Z1782,Z2811,Z4141⟩,⟨(R u79 (R Z775 u75 75) 79),(R u36 Z2030 36),Z3168,(R u79 (R Z775 u75 75) 79)⟩,⟨(R u85 Z1064 85),(R u14 Z2348 14),Z3641,(R u85 Z1064 85)⟩,⟨Z1447,(R (R Z2565 u58 58) u178 178),Z4023,Z1447⟩⟩,⟨⟨(R u79 Z344 79),(R u37 (R Z1888 u5 5) 37),Z2858,Z4163⟩,⟨(R u85 (R u65 Z868 65) 85),Z2135,(R (R Z3258 u123 123) u125 125),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1131 21),Z2385,Z3810,(R u21 Z1131 21)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R u60 Z2649 60),Z4043,(R u32 (R u14 Z1516 14) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2677,Z4099⟩,⟨(R u76 Z488 76),(R u101 Z1933 101),(R u57 Z2923 57),(R u76 Z488 76)⟩,⟨(R Z962 u27 27),(R u76 Z2253 76),Z3328,(R Z962 u27 27)⟩,⟨Z1205,Z2425,Z3916,Z1205⟩⟩,⟨⟨Z88,Z1732,Z2767,Z4127⟩,⟨(R u14 Z674 14),(R u101 Z1995 101),(R u57 Z3010 57),(R u14 Z674 14)⟩,⟨Z1021,(R u14 Z2333 14),Z3517,Z1021⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2482,Z4003,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u36 Z160 36),(R Z1812 u100 100),Z2815,Z4146⟩,⟨(R u32 (R u14 Z793 14) 32),Z2047,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u32 (R u14 Z793 14) 32)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2361,Z3663,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1500,Z2613,Z4027,Z1500⟩⟩,⟨⟨Z401,(R u101 Z1892 101),Z2875,Z401⟩,⟨Z897,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3263 u123 123) u125 125),Z897⟩,⟨(R u21 Z1144 21),Z2394,Z3821,(R u21 Z1144 21)⟩,⟨(R u14 Z1520 14),(R u36 Z2653 36),Z4048,(R u14 Z1520 14)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u37 (R u1 Z1672 1) 37),(R (R Z2699 u100 100) u124 124),Z4114⟩,⟨(R u76 Z501 76),(R u37 Z1960 37),(R u57 Z2927 57),(R u76 Z501 76)⟩,⟨(R u91 Z982 91),Z2276,Z3427,(R u91 Z982 91)⟩,⟨Z1221,Z2437,Z3983,Z1221⟩⟩,⟨⟨(R u1 Z102 1),(R Z1761 u100 100),Z2776,Z4132⟩,⟨(R u14 Z690 14),(R u36 Z2016 36),(R u57 Z3111 57),(R u14 Z690 14)⟩,⟨Z1037,Z2340,Z3524,Z1037⟩,⟨(R (R u91 (R (R Z1390 u75 75) u89 89) 91) u123 123),Z2486,Z4009,(R (R u91 (R (R Z1390 u75 75) u89 89) 91) u123 123)⟩⟩,⟨⟨(R u76 Z181 76),(R u36 Z1822 36),Z2829,Z4152⟩,⟨(R u79 Z812 79),(R Z2058 u100 100),Z3225,(R u79 Z812 79)⟩,⟨(R u21 Z1079 21),Z2372,Z3670,(R u21 Z1079 21)⟩,⟨(R u14 Z1506 14),(R Z2619 u179 179),Z4032,(R u14 Z1506 14)⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1898 101),(R (R Z2885 u64 64) u184 184),(R u1 Z408 1)⟩,⟨Z901,(R (R Z2191 u44 44) u171 171),Z3304,Z901⟩,⟨Z1182,Z2409,Z3866,Z1182⟩,⟨(R (R Z1579 u15 15) u27 27),(R u36 Z2657 36),Z4083,(R (R Z1579 u15 15) u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u91 (R u79 Z1598 79) 91),(R u60 Z2662 60),Z4088⟩,⟨(R u14 Z465 14),(R u37 Z1907 37),Z2909,(R u14 Z465 14)⟩,⟨Z922,Z2201,Z3319,Z922⟩,⟨(R u32 Z1196 32),(R u79 Z2415 79),Z3900,(R u32 Z1196 32)⟩⟩,⟨⟨(R u1 Z45 1),Z1712,(R u37 (R u21 Z2720 21) 37),Z4119⟩,⟨(R u76 (R Z612 u75 75) 76),(R u37 Z1972 37),(R u122 (R u121 Z2979 121) 122),(R u76 (R Z612 u75 75) 76)⟩,⟨Z1001,(R Z2299 u173 173),Z3491,Z1001⟩,⟨(R u57 Z1242 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3995,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z118 65),(R u36 Z1773 36),Z2793,Z4137⟩,⟨(R u79 Z760 79),(R u36 Z2024 36),Z3158,(R u79 Z760 79)⟩,⟨(R u21 Z1046 21),(R u14 Z2345 14),Z3613,(R u21 Z1046 21)⟩,⟨(R u91 (R u76 Z1423 76) 91),Z2560,Z4017,(R u91 (R u76 Z1423 76) 91)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2849,Z4159⟩,⟨(R u21 (R u1 Z847 1) 21),(R u57 Z2076 57),(R (R Z3234 u64 64) u191 191),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1086 21),(R Z2381 u78 78),Z3757,(R u21 Z1086 21)⟩,⟨(R u32 Z1513 32),(R (R Z2646 u113 113) u123 123),Z4040,(R u32 Z1513 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u36 Z2666 36),Z4093⟩,⟨(R u14 Z477 14),(R u37 Z1913 37),(R u57 Z2920 57),(R u14 Z477 14)⟩,⟨Z943,(R (R Z2221 u75 75) u123 123),Z3325,Z943⟩,⟨(R u32 Z1200 32),Z2420,Z3908,(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z66 65),(R u36 Z1727 36),Z2764,Z4124⟩,⟨(R u76 Z617 76),(R u101 Z1986 101),(R u60 (R u57 Z3000 57) 60),(R u76 Z617 76)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2329,Z3501,(R (R Z1015 u28 28) u148 148)⟩,⟨Z1296,Z2472,Z4000,Z1296⟩⟩,⟨⟨Z141,Z1785,Z2812,Z4142⟩,⟨Z777,Z2035,Z3178,Z777⟩,⟨(R u85 Z1065 85),(R u14 Z2349 14),Z3644,(R u85 Z1065 85)⟩,⟨(R u21 Z1449 21),(R (R Z2567 u58 58) u178 178),Z4024,(R u21 Z1449 21)⟩⟩,⟨⟨(R Z349 u69 69),(R u101 Z1889 101),Z2859,Z4167⟩,⟨Z883,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3259 u123 123) u125 125),Z883⟩,⟨(R u21 Z1133 21),Z2387,Z3816,(R u21 Z1133 21)⟩,⟨(R u14 Z1517 14),(R u36 Z2650 36),Z4044,(R u14 Z1517 14)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2680,Z4100⟩,⟨(R u76 Z489 76),(R u101 Z1937 101),(R u57 Z2924 57),(R u76 Z489 76)⟩,⟨(R u91 Z967 91),(R u76 Z2256 76),Z3380,(R u91 Z967 91)⟩,⟨Z1215,(R u79 Z2426 79),Z3917,Z1215⟩⟩,⟨⟨(R u1 Z90 1),Z1737,Z2768,Z4128⟩,⟨(R u14 Z683 14),(R u101 Z1996 101),(R u57 Z3011 57),(R u14 Z683 14)⟩,⟨Z1022,Z2335,Z3519,Z1022⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2483,Z4004,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u76 Z172 76),(R Z1813 u100 100),Z2823,Z4147⟩,⟨(R u32 Z797 32),Z2051,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u32 Z797 32)⟩,⟨Z1076,Z2366,Z3665,Z1076⟩,⟨(R u32 Z1501 32),(R Z2615 u179 179),Z4028,(R u32 Z1501 32)⟩⟩,⟨⟨Z404,(R u101 Z1894 101),(R (R Z2880 u64 64) u184 184),Z404⟩,⟨Z898,(R Z2165 u105 105),Z3292,Z898⟩,⟨(R u85 Z1167 85),Z2399,Z3823,(R u85 Z1167 85)⟩,⟨Z1553,Z2654,Z4049,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 (R u1 Z1677 1) 37),Z2700,Z4115⟩,⟨(R Z510 u78 78),(R u37 Z1961 37),(R u57 Z2928 57),(R Z510 u78 78)⟩,⟨Z985,(R u37 Z2278 37),Z3428,Z985⟩,⟨Z1224,Z2439,Z3984,Z1224⟩⟩,⟨⟨(R u1 Z103 1),Z1765,Z2777,Z4133⟩,⟨(R (R u14 Z692 14) u142 142),(R u36 Z2017 36),(R u57 Z3112 57),(R (R u14 Z692 14) u142 142)⟩,⟨Z1038,Z2341,Z3525,Z1038⟩,⟨(R (R u91 (R (R Z1391 u75 75) u89 89) 91) u123 123),Z2487,Z4010,(R (R u91 (R (R Z1391 u75 75) u89 89) 91) u123 123)⟩⟩,⟨⟨(R u76 Z184 76),(R u36 Z1825 36),Z2830,Z4153⟩,⟨(R u76 Z821 76),(R Z2059 u100 100),Z3226,(R u76 Z821 76)⟩,⟨(R u21 Z1080 21),Z2376,Z3689,(R u21 Z1080 21)⟩,⟨Z1507,Z2626,Z4033,Z1507⟩⟩,⟨⟨(R u1 Z411 1),(R u101 Z1901 101),Z2903,(R u1 Z411 1)⟩,⟨Z903,(R (R Z2192 u44 44) u171 171),(R (R Z3312 u96 96) u124 124),Z903⟩,⟨(R u32 Z1187 32),Z2411,Z3868,(R u32 Z1187 32)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R u60 Z2658 60),Z4084,(R u91 (R u79 Z1591 79) 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
