import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087703092) (lf 57349) (lf 57349)) (lf 128104984289445) (lf 14027448519) (lf 9298240007368015970476)) (node (node (lf 11342585993) (lf 138553901154406) (lf 11342585993) (lf 11342585993)) (lf 7583703087) (lf 52232641470487) (lf 2023603)) (node (lf 5838659591) (lf 12550824091) (lf 1826911) (lf 141304359002353)) (node (lf 15100813457) (lf 6912794631) (lf 130307497435301) (lf 3293521))) (node (node (node (lf 1089541) (lf 15033983072) (lf 1089541) (lf 1089541)) (lf 10994736881380318609442) (lf 7583965261) (lf 132507192058063)) (node (lf 13892968591) (lf 132503030833321) (lf 123159866687700) (lf 16577781975)) (node (lf 14563942549) (lf 68723570810925) (lf 15101321431) (lf 3178761)) (node (lf 55528894341157) (lf 43985163288584) (lf 131407277777063) (lf 3252619))) (node (node (node (lf 13221601413) (lf 123159530176596) (lf 13221601413) (lf 13221601413)) (lf 7315234853) (lf 1008921229322190992) (lf 62129789829200)) (node (lf 3422724115) (lf 1482805) (lf 16846119067) (lf 68727732019293)) (node (lf 119859250946194) (lf 1597507) (lf 53332555735073) (lf 3178789)) (node (lf 8412526040113556504708) (lf 1794243) (lf 893035) (lf 131951059927056))) (node (node (node (lf 11208351879) (lf 125359358771296) (lf 11208351879) (lf 11208351879)) (lf 7449468967) (lf 50583239802948) (lf 9445818463007429755056)) (node (lf 46732801122323) (lf 9002839869819446395028) (lf 6241820749) (lf 9445872513900345000124)) (node (lf 12819030159) (lf 55531042086981) (lf 9445746397716005126304) (lf 3244337)) (node (lf 8486285992611741450374) (lf 14832738501) (lf 68726792429613) (lf 16912769148)))) (node (node (node (node (lf 548883) (lf 125356405981236) (lf 548883) (lf 548883)) (lf 128104984289417) (lf 14966972615) (lf 62129856897103)) (node (node (lf 112709673787525) (lf 16912449643) (lf 112709673787525) (lf 112709673787525)) (lf 3288702993) (lf 47834259308566) (lf 1859795)) (node (lf 1237127) (lf 499771) (lf 69825498701911) (lf 141304291885296)) (node (lf 811043) (lf 127008023109831) (lf 9003056068993060733092) (lf 3318163))) (node (node (node (lf 4630585349) (lf 15436636262) (lf 4630585349) (lf 4630585349)) (lf 1925293) (lf 6510223377) (lf 132507191861423)) (node (lf 2951695242168969052168) (lf 1080961229026328744) (lf 8255152219) (lf 8389615675)) (node (lf 14564139145) (lf 139100905971885) (lf 140202699612375) (lf 3326221)) (node (lf 88255274414894044026257412) (lf 647245) (lf 9076843046387410583718) (lf 3342715))) (node (node (node (lf 7231862348606289805445) (lf 15772319828) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12685025453) (lf 6107603027) (lf 62129655382064)) (node (lf 3025491222364862709779) (lf 32988906012692) (lf 68725987057755) (lf 68727664902204)) (node (lf 4093911061) (lf 811075) (lf 53332488618016) (lf 3326245)) (node (lf 2751782919) (lf 5436448837) (lf 1941739) (lf 12080930868))) (node (node (node (lf 13356032135) (lf 131956428636256) (lf 13356032135) (lf 13356032135)) (lf 11879702671) (lf 121510599237843) (lf 811091)) (node (lf 46732801122309) (lf 409638) (lf 139103322218715) (lf 2089087)) (node (lf 999903581619568790) (lf 125908377247941) (lf 6913040483) (lf 3227973)) (node (lf 22542605918217) (lf 15906480269) (lf 110016824881924623630434348) (lf 13087604776)))) (node (node (node (node (lf 1335429) (lf 131953475846196) (lf 1335429) (lf 1335429)) (lf 8560081976655523119240) (lf 14966972559) (lf 69826438291535)) (node (node (lf 9731956871) (lf 138554572243056) (lf 9731956871) (lf 9731956871)) (lf 7583703081) (lf 9076798002144061571222) (lf 16980549861)) (node (lf 14429642887) (lf 8389107771) (lf 12913153249393756520526) (lf 3187075)) (node (lf 1859747) (lf 1035945575865442498) (lf 61029808365607) (lf 3244397))) (node (node (node (lf 4630814725) (lf 1925315) (lf 4630814725) (lf 4630814725)) (lf 1532067) (lf 132506252353743) (lf 140203773255855)) (node (lf 7674566190327676371080) (lf 3959857203) (lf 4501428942933745877018) (lf 114248139091603012690067514)) (node (lf 972878684649324680) (lf 17114325167) (lf 14967038159) (lf 3293461)) (node (lf 125906229469349) (lf 12175328519692063703106) (lf 128108608659625) (lf 9664225296))) (node (node (node (lf 4764803079) (lf 123159664394326) (lf 4764803079) (lf 4764803079)) (lf 11611185293) (lf 102157552558725185994768402) (lf 132507057660081)) (node (lf 10403111059) (lf 99517816152213) (lf 8389369947) (lf 141304224768189)) (node (lf 6241624085) (lf 1859779) (lf 123709890961617) (lf 3326247)) (node (lf 6912532487) (lf 7315497029) (lf 1941613) (lf 14228414548))) (node (node (node (lf 2751537157) (lf 15301697636) (lf 2751537157) (lf 2751537157)) (lf 16040452263) (lf 9003002018649834406084) (lf 2023669)) (node (lf 117110136283283) (lf 12416622761) (lf 139103322218701) (lf 8523825246)) (node (lf 1318945) (lf 954875284410613892) (lf 59930162520101) (lf 3342663)) (node (lf 22542538801160) (lf 6376005711) (lf 132507057823917) (lf 125355600674856)))) (node (node (node (node (lf 1597575) (lf 14228676692) (lf 1597575) (lf 1597575)) (lf 385069) (lf 6510223439) (lf 110620845065368920025317422)) (node (lf 113811198713999) (lf 97318524493969) (lf 123709622509781) (lf 16443547829)) (node (lf 14563942551) (lf 499757) (lf 140202833862875) (lf 3260675)) (node (lf 29139809902597) (lf 4765294601) (lf 56631426072614) (lf 3244399))) (node (node (node (lf 11074084997) (lf 16913031292) (lf 11074084997) (lf 11074084997)) (lf 3288703013) (lf 123709085556881) (lf 62129856946257)) (node (lf 7674638256168252833928) (lf 12550840499) (lf 14832853147) (lf 17114816731)) (node (lf 1270064576834265106) (lf 491552) (lf 1843297) (lf 3277079)) (node (lf 125906229436549) (lf 1925325) (lf 128108541542568) (lf 123154966773776))) (node (node (node (lf 9597689991) (lf 15772336214) (lf 9597689991) (lf 9597689991)) (lf 15906218125) (lf 14698602707) (lf 9445818464107210014896)) (node (lf 7748434236364146507923) (lf 103915996881045) (lf 68725987057741) (lf 141304224522429)) (node (lf 414364152811913228) (lf 5167947781) (lf 141302345441489) (lf 3260715)) (node (lf 127004935774343) (lf 14027432133) (lf 68727060930637) (lf 15436374118))) (node (node (node (lf 92918464454791) (lf 139653278580836) (lf 92918464454791) (lf 92918464454791)) (lf 1450033) (lf 9003002017000365523092) (lf 2007219)) (node (lf 117110136283269) (lf 549472143847866394) (lf 1135030266232520916) (lf 9445881521099733975230)) (node (lf 6509830161) (lf 6912860231) (lf 59380406698020) (lf 3260747)) (node (lf 92919941079177) (lf 5302181903) (lf 139104127590605) (lf 131952670539816))))) (node (node (node (node (node (lf 155653) (lf 116560312827956) (lf 155653) (lf 155653)) (lf 128104447385737) (lf 14966989007) (lf 9298226494919463764140)) (node (node (lf 756683911430455428) (lf 139653412798566) (lf 756683911430455428) (lf 756683911430455428)) (lf 62125695688721) (lf 52232641372183) (lf 2056419)) (node (lf 1252047976952643590) (lf 16845856923) (lf 53332690034775) (lf 141304359002337)) (node (lf 303139) (lf 56630151012359) (lf 9003074085041039229124) (lf 3277139))) (node (node (node (lf 872488965) (lf 15301640259) (lf 872488965) (lf 872488965)) (lf 1433773) (lf 62128917192781) (lf 132507192058031)) (node (lf 927837190414786694) (lf 132503030833297) (lf 1794139) (lf 2056315)) (node (lf 12416360585) (lf 8389107765) (lf 140202833862863) (lf 3211529)) (node (lf 55528894275589) (lf 4698177544) (lf 9076870068535266394310) (lf 3187075))) (node (node (node (lf 11074183301) (lf 125358553464916) (lf 11074183301) (lf 11074183301)) (lf 7315365933) (lf 1080978823360118928) (lf 62129789829168)) (node (lf 5570207763) (lf 29140480991253) (lf 9224371956933029675162) (lf 68727731888189)) (node (lf 4093911067) (lf 565315) (lf 53332622934096) (lf 3195173)) (node (lf 1368103) (lf 1925339) (lf 909419) (lf 138548129792016))) (node (node (node (lf 13355835527) (lf 126458870415456) (lf 13355835527) (lf 13355835527)) (lf 495422350444249102) (lf 50583239802900) (lf 1007715)) (node (lf 3556941829) (lf 9002857884217955877012) (lf 8389369941) (lf 9445872513899808129212)) (node (lf 14966513807) (lf 46734412128261) (lf 9445746397715736690848) (lf 3309873)) (node (lf 1035923583015338118) (lf 15906480325) (lf 110016824881924623630630988) (lf 17046986878)))) (node (node (node (node (lf 9518817198302440767492) (lf 126455917625396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128105521160329) (lf 16040714439) (lf 62129856897071)) (node (node (lf 112711552868493) (lf 16913358972) (lf 112711552868493) (lf 112711552868493)) (lf 7583703085) (lf 51682885550102) (lf 1859763)) (node (lf 1761431) (lf 8389107771) (lf 69825498701903) (lf 141304291786976)) (node (lf 1351843) (lf 118211393151111) (lf 9003074083391570215076) (lf 3309923))) (node (node (node (lf 2483134469) (lf 876611) (lf 2483134469) (lf 2483134469)) (lf 1433763) (lf 7583965201) (lf 140203773452495)) (node (lf 2951695242168969035784) (lf 1080961229026328720) (lf 6376087635) (lf 8523833435)) (node (lf 828750302433935496) (lf 103916332548268) (lf 14967070935) (lf 3211535)) (node (lf 99517413531813) (lf 630851) (lf 9076870068535266164902) (lf 10939924496))) (node (node (node (lf 1105927) (lf 131955623329876) (lf 1105927) (lf 1105927)) (lf 11879686285) (lf 5704933395) (lf 141303419363565)) (node (lf 10134659219) (lf 29140413874196) (lf 6510321755) (lf 68727664771132)) (node (lf 6241394709) (lf 1614019) (lf 123710025212121) (lf 3211559)) (node (lf 6912548903) (lf 6241787981) (lf 1958123) (lf 548899))) (node (node (node (lf 7305658333200028598407) (lf 138553498501216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040468655) (lf 121510599237829) (lf 811059)) (node (lf 10182981059645083369476) (lf 409622) (lf 139103053766869) (lf 69827243663455)) (node (lf 999903581619568782) (lf 117111747289221) (lf 106993846205060452603936802) (lf 3293509)) (node (lf 26940786663433) (lf 8707854109071898083468) (lf 110016824868412175078228012) (lf 116559507521576)))) (node (node (node (node (lf 1597573) (lf 138550545711156) (lf 1597573) (lf 1597573)) (lf 8560118005452542083208) (lf 16040714383) (lf 69826438291503)) (node (node (lf 113809185431687) (lf 139654083887216) (lf 113809185431687) (lf 113809185431687)) (lf 62125695639569) (lf 9076770979996205891734) (lf 16980549845)) (node (lf 12416376981) (lf 4094074925) (lf 12913288357932669026382) (lf 3195139)) (node (lf 1351717) (lf 963883583311200390) (lf 61029808136231) (lf 3309933))) (node (node (node (lf 2508919334607006007301) (lf 16107044931) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1925307) (lf 123709085573265) (lf 8855513644349823500462)) (node (lf 7674638247921714299016) (lf 3557187603) (lf 14967087323) (lf 17114833147)) (node (lf 972878685320429704) (lf 139650796044462) (lf 17114587351) (lf 3162391)) (node (lf 125905424130181) (lf 1695949) (lf 132506789404841) (lf 13087408144))) (node (node (node (lf 2617434119) (lf 125358687682646) (lf 2617434119) (lf 2617434119)) (lf 15906218149) (lf 14430150867) (lf 141303419314385)) (node (lf 12013723795) (lf 103916265447589) (lf 53332555767885) (lf 141304224719037)) (node (lf 6241624077) (lf 1613893) (lf 141302345474265) (lf 3162411)) (node (lf 88859811084653856798556166) (lf 7315628109) (lf 68727060930661) (lf 14362632278))) (node (node (node (lf 2751602697) (lf 15772450916) (lf 2751602697) (lf 2751602697)) (lf 12819226767) (lf 8117540287063797563540) (lf 2056437)) (node (lf 12147925125) (lf 12416614568) (lf 139103053717709) (lf 8523726942)) (node (lf 270353) (lf 1026932878448541828) (lf 55531981545509) (lf 3162443)) (node (lf 26391030841352) (lf 7449747535) (lf 139104396091597) (lf 126455112319016)))) (node (node (node (node (lf 1335443) (lf 14362001475) (lf 1335443) (lf 1335443)) (lf 876589) (lf 7583965263) (lf 110621361578709332567638062)) (node (lf 11745222791) (lf 132503030849705) (lf 14564384981) (lf 16443416757)) (node (lf 12416376969) (lf 8389107757) (lf 15101321435) (lf 3293443)) (node (lf 55528894308389) (lf 5436399625) (lf 60480052314150) (lf 3285391))) (node (node (node (lf 13221568645) (lf 17046683715) (lf 13221568645) (lf 13221568645)) (lf 4094042157) (lf 132505178579089) (lf 62129856946225)) (node (lf 1204243) (lf 12148170899) (lf 16846151899) (lf 17114816699)) (node (lf 12550627475) (lf 4026925088) (lf 53332690051153) (lf 3326231)) (node (lf 6641602578041397330052) (lf 1695939) (lf 131957033582760) (lf 125353990062096))) (node (node (node (lf 10134560903) (lf 131955757547606) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 14430134419) (lf 8892402629997261095088)) (node (lf 1220629) (lf 6936804533563976614036) (lf 6510321741) (lf 139104127525053)) (node (lf 414364153214566412) (lf 6778691653) (lf 9445746397716005191888) (lf 3309867)) (node (lf 127005338427527) (lf 14832771277) (lf 68727060930605) (lf 1335403))) (node (node (node (lf 11342520455) (lf 15435915366) (lf 11342520455) (lf 11342520455)) (lf 3288719401) (lf 9003002018649834291348) (lf 2056439)) (node (lf 954862087049461892) (lf 12819341499) (lf 1135030266232520908) (lf 9445881521099197104318)) (node (lf 1319057) (lf 5302181895) (lf 55531914428452) (lf 3293515)) (node (lf 101716705222823) (lf 7449862223) (lf 139104127590573) (lf 138549740404776))))) (node (node (node (node (node (lf 548869) (lf 117659824472116) (lf 548869) (lf 548869)) (lf 101716705222793) (lf 16040730831) (lf 1957999)) (node (node (lf 9887797121270329483268) (lf 16107044971) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288703017) (lf 51682885648454) (lf 2056403)) (node (lf 1237139) (lf 1548349) (lf 69825498701915) (lf 141304358904033)) (node (lf 319523) (lf 56630687883271) (lf 9003074085041039229092) (lf 3211615))) (node (node (node (lf 1409359877) (lf 15302418532) (lf 1409359877) (lf 1409359877)) (lf 1417379) (lf 53331750395921) (lf 140203907735759)) (node (lf 1187857) (lf 132503030800529) (lf 6376104027) (lf 8523849851)) (node (lf 14563844233) (lf 8389107757) (lf 15101321423) (lf 3326217)) (node (lf 88253503491431971867082756) (lf 5369282568) (lf 9076870068535266394278) (lf 3219847))) (node (node (node (lf 13221666949) (lf 126458065109076) (lf 13221666949) (lf 13221666949)) (lf 7315234829) (lf 1728595) (lf 508967238280806448)) (node (lf 3422740499) (lf 33538661720085) (lf 1810525) (lf 68726792364093)) (node (lf 6241394715) (lf 581699) (lf 53332622934048) (lf 3227941)) (node (lf 3154452519) (lf 1053962173398220994) (lf 876643) (lf 139647641436176))) (node (node (node (lf 11208417415) (lf 15033262176) (lf 11208417415) (lf 11208417415)) (lf 11879702695) (lf 46734747664404) (lf 1007699)) (node (lf 5704425477) (lf 9002857885867424645268) (lf 8389369933) (lf 9335178535360133824700)) (node (lf 855771900466610318) (lf 55531042021381) (lf 9445746396616225063072) (lf 3350935)) (node (lf 1384489) (lf 13758931085) (lf 110016824881924623630630956) (lf 98967321215016)))) (node (node (node (node (lf 1106053) (lf 12080472116) (lf 1106053) (lf 1106053)) (lf 6789194545579406164104) (lf 13893165199) (lf 69826572574799)) (node (node (lf 112161729912964) (lf 17046683755) (lf 112161729912964) (lf 112161729912964)) (lf 62125695672337) (lf 9076798002144061571270) (lf 1728691)) (node (lf 14429642887) (lf 4094124085) (lf 69825364451415) (lf 141304157569248)) (node (lf 1368227) (lf 127007486173319) (lf 9003074085041038983332) (lf 3342691))) (node (node (node (lf 2483200005) (lf 1925187) (lf 2483200005) (lf 2483200005)) (lf 1532079) (lf 62128917192721) (lf 140203773452463)) (node (lf 114908697059465) (lf 1466419) (lf 8255168603) (lf 8523833403)) (node (lf 972865490509791368) (lf 138551150198956) (lf 17114587355) (lf 3178773)) (node (lf 125905692598437) (lf 745539) (lf 9076870067985174806694) (lf 92368640737296))) (node (node (node (lf 1543577607) (lf 138552693194836) (lf 1543577607) (lf 1543577607)) (lf 15906250925) (lf 6107619411) (lf 141303419347177)) (node (lf 10403094675) (lf 32988905898004) (lf 68725718605909) (lf 68726725247036)) (node (lf 4093911053) (lf 1630403) (lf 123710025179345) (lf 3227943)) (node (lf 56627600613383) (lf 7315529805) (lf 1925347) (lf 1335363))) (node (node (node (lf 1122313) (lf 139653010145376) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 119311307415701) (lf 679987)) (node (lf 12147925139) (lf 3355754518) (lf 123709890928845) (lf 69827176546398)) (node (lf 999903581619536014) (lf 125907840311429) (lf 15504023779) (lf 3342661)) (node (lf 26940786647049) (lf 1695823) (lf 139104396091621) (lf 117659019165736)))) (node (node (node (node (lf 1204359) (lf 139650057355316) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 8781650092566125265038) (lf 69826438094895)) (node (node (lf 11745239183) (lf 139654889193596) (lf 11745239183) (lf 11745239183)) (lf 7583703057) (lf 9076798002144061472918) (lf 16980549813)) (node (lf 10805764233) (lf 499765) (lf 12913288357382577635406) (lf 3227907)) (node (lf 29140078370853) (lf 1035941177349128326) (lf 60480052543558) (lf 3342701))) (node (node (node (lf 9463472261) (lf 16107724912) (lf 9463472261) (lf 9463472261)) (lf 1053944579064430754) (lf 132505178595473) (lf 9372026984762365821102)) (node (lf 7674638256168252850316) (lf 483379) (lf 14832853203) (lf 16980599003)) (node (lf 972878685320413320) (lf 4094042145) (lf 17114587343) (lf 3211543)) (node (lf 99517413499013) (lf 1679555) (lf 132506789388457) (lf 116557896908816))) (node (node (node (lf 4764917767) (lf 126458199326806) (lf 4764917767) (lf 4764917767)) (lf 12684992653) (lf 14698586323) (lf 141303419314353)) (node (lf 12013756563) (lf 101716973625493) (lf 68725987057749) (lf 141304224653533)) (node (lf 414348759649124364) (lf 5704884293) (lf 141302345474257) (lf 3195179)) (node (lf 96218610196615) (lf 7315496973) (lf 62129722662989) (lf 15033720928))) (node (node (node (lf 9740061023700435124228) (lf 131956697071716) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16040583343) (lf 9003002018649834406036) (lf 2007267)) (node (lf 14295408773) (lf 4094124083) (lf 9298167940976811344076) (lf 9445881521099734106334)) (node (lf 6509830161) (lf 1630279) (lf 59930162274341) (lf 3195211)) (node (lf 26391030824968) (lf 6375989319) (lf 139104396091565) (lf 11275165736)))) (node (node (node (node (lf 1597587) (lf 14362894422) (lf 1597587) (lf 1597587)) (lf 483375) (lf 62128917192783) (lf 110621361574202983892762670)) (node (lf 13892706439) (lf 132503030849681) (lf 15101272279) (lf 17114783975)) (node (lf 14563860617) (lf 1024061) (lf 123710025162959) (lf 3326211)) (node (lf 55528088969221) (lf 5436383241) (lf 135805726957799) (lf 3309935))) (node (node (node (lf 10000375941) (lf 17047249022) (lf 10000375941) (lf 10000375941)) (lf 7315267629) (lf 132506252353681) (lf 62129856716849)) (node (lf 1543675923) (lf 12550824083) (lf 14967070875) (lf 16846119099)) (node (lf 14698111123) (lf 393248) (lf 53332690051105) (lf 3277083)) (node (lf 8412490009117514285188) (lf 1794255) (lf 131957033566376) (lf 126453501706256))) (node (node (node (lf 11208302727) (lf 138552827412566) (lf 11208302727) (lf 11208302727)) (lf 3288719399) (lf 1744981) (lf 9445818464107209818288)) (node (lf 3556941843) (lf 9002857885867424759972) (lf 8389402717) (lf 9445872513900345131228)) (node (lf 14966595739) (lf 5704818693) (lf 8302034753247350751392) (lf 3326251)) (node (lf 783718705347707014) (lf 15906513101) (lf 62129722466349) (lf 1925283))) (node (node (node (lf 9731907717) (lf 15772467302) (lf 9731907717) (lf 9731907717)) (lf 62125695688745) (lf 1761367) (lf 2023651)) (node (lf 1237015) (lf 12685107355) (lf 1135028616763703500) (lf 9445881518900173848766)) (node (lf 1843361) (lf 6912925767) (lf 59380406452260) (lf 3342667)) (node (lf 128104984289447) (lf 7449731087) (lf 139104127393965) (lf 139649252048936))))) (node (node (node (node (node (lf 548871) (lf 123157382692916) (lf 548871) (lf 548871)) (lf 128105521225897) (lf 14027448463) (lf 69826572574823)) (node (node (lf 95117487743109) (lf 16108052592) (lf 95117487743109) (lf 95117487743109)) (lf 62125695672361) (lf 51682885648406) (lf 2056371)) (node (lf 14429642899) (lf 4094124085) (lf 53332690001999) (lf 141304224686305)) (node (lf 417827) (lf 98531217821735768159698950) (lf 8707908163813707907236) (lf 3293535))) (node (node (node (lf 2483101701) (lf 15435874371) (lf 2483101701) (lf 2483101701)) (lf 1532077) (lf 7584096337) (lf 140203907735727)) (node (lf 26940249612297) (lf 797232803100295312) (lf 6241869907) (lf 8389615707)) (node (lf 14564139157) (lf 139100906021045) (lf 17114603743) (lf 3293453)) (node (lf 88255274378863047984037892) (lf 5369266184) (lf 8781695141208057757862) (lf 3277179))) (node (node (node (lf 13221798021) (lf 14227955796) (lf 13221798021) (lf 13221798021)) (lf 11879686309) (lf 5839167571) (lf 62129789599792)) (node (lf 5570224147) (lf 32988906012708) (lf 53332555817045) (lf 68727664902236)) (node (lf 6241624091) (lf 680003) (lf 53332622835744) (lf 3309861)) (node (lf 56628003282983) (lf 1679437) (lf 1007723) (lf 11275624488))) (node (node (node (lf 13355901063) (lf 15772418144) (lf 13355901063) (lf 13355901063)) (lf 12819243183) (lf 50583239688212) (lf 1007667)) (node (lf 5704687637) (lf 3422871575) (lf 123709890978005) (lf 9445872510601273245884)) (node (lf 999887088542466190) (lf 97926681115943859833552900) (lf 1859683) (lf 3178821)) (node (lf 26940786663461) (lf 15906611405) (lf 110016382146554406048989228) (lf 11274838056)))) (node (node (node (node (lf 1204357) (lf 15772057652) (lf 1204357) (lf 1204357)) (lf 8560118009301034123428) (lf 16040845519) (lf 69826572574767)) (node (node (lf 1215997189231337478) (lf 17047576702) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 3288670225) (lf 8191327264458147414166) (lf 9224480056518695862450)) (node (lf 14429642899) (lf 68723570860085) (lf 69825364418639) (lf 3162371)) (node (lf 1466531) (lf 127008023044231) (lf 1892455) (lf 3178861))) (node (node (node (lf 4630683653) (lf 1597547) (lf 4630683653) (lf 4630683653)) (lf 1925295) (lf 101553901350691461298487312) (lf 131407143362735)) (node (lf 6493974569610265067656) (lf 434227) (lf 6376087579) (lf 8255135803)) (node (lf 972878685320429716) (lf 17114325179) (lf 140202699579599) (lf 3277077)) (node (lf 99517145063557) (lf 876635) (lf 132506789404901) (lf 98965710602256))) (node (node (node (lf 2617319431) (lf 139652204838996) (lf 2617319431) (lf 2617319431)) (lf 12684992677) (lf 5839151123) (lf 132507057856721)) (node (lf 12013707411) (lf 103915996995749) (lf 6241869909) (lf 141304224768221)) (node (lf 6241624097) (lf 1728707) (lf 141302345490649) (lf 3309863)) (node (lf 6912598055) (lf 6241755205) (lf 2056427) (lf 1597603))) (node (node (node (lf 2751537159) (lf 126459138850916) (lf 2751537159) (lf 2751537159)) (lf 11745419407) (lf 121510330671253) (lf 67076786634802)) (node (lf 14295408787) (lf 311318) (lf 139103322218709) (lf 8523825262)) (node (lf 999903581216882830) (lf 125908377182341) (lf 1876069) (lf 3211591)) (node (lf 26391030841380) (lf 5436465223) (lf 132507057823949) (lf 123156577386536)))) (node (node (node (node (lf 1335431) (lf 14227767363) (lf 1335431) (lf 1335431)) (lf 8560118009301034107016) (lf 1712209) (lf 110621361578709332567834670)) (node (lf 13892722831) (lf 91882494582086001678942224) (lf 9076798001593970114710) (lf 16443547861)) (node (lf 12416458903) (lf 8389107765) (lf 123710025195735) (lf 3252619)) (node (lf 55528357437477) (lf 5436399685) (lf 60480052543526) (lf 3211631))) (node (node (node (lf 10000343173) (lf 16912449603) (lf 10000343173) (lf 10000343173)) (lf 1417261) (lf 132506252353741) (lf 1974385)) (node (lf 7674638256168252850312) (lf 417811) (lf 16846135515) (lf 16980598971)) (node (lf 1269787) (lf 491568) (lf 9371954918371161194702) (lf 3227927)) (node (lf 125906229502117) (lf 1794253) (lf 131957033582820) (lf 117657408552976))) (node (node (node (lf 4765048839) (lf 14362173526) (lf 4765048839) (lf 4765048839)) (lf 15906349229) (lf 14295916691) (lf 9445818464107210014928)) (node (lf 14161240211) (lf 134702591025301) (lf 6510321749) (lf 141304224653501)) (node (lf 414364153214615564) (lf 6778626117) (lf 123709890896033) (lf 3244331)) (node (lf 127005338443943) (lf 3984911095072614285324) (lf 62129722662957) (lf 15302156388))) (node (node (node (lf 9731907719) (lf 138553766936676) (lf 9731907719) (lf 9731907719)) (lf 16040452239) (lf 9002984002601856041108) (lf 2007251)) (node (lf 14295670933) (lf 8254890043) (lf 1008927827197329612) (lf 9445881521099734106302)) (node (lf 794657) (lf 5839118407) (lf 59380406698052) (lf 3244363)) (node (lf 97318121824421) (lf 7449731143) (lf 132507057627309) (lf 15771959336)))) (node (node (node (node (lf 873787397950718084) (lf 15033172035) (lf 873787397950718084) (lf 873787397950718084)) (lf 876591) (lf 6510223437) (lf 140203907735783)) (node (lf 113811198697607) (lf 97318390276241) (lf 15101272277) (lf 17114783959)) (node (lf 14564139159) (lf 4094074925) (lf 140202833862871) (lf 3350935)) (node (lf 29140078338053) (lf 5369282628) (lf 131407277777095) (lf 3342703))) (node (node (node (lf 11074117765) (lf 117661971955796) (lf 11074117765) (lf 11074117765)) (lf 4094009381) (lf 1080987069898670284) (lf 62129722499121)) (node (lf 1812111379) (lf 837768498751226002) (lf 14698569883) (lf 2072701)) (node (lf 14698373275) (lf 4026925088) (lf 53332689952801) (lf 3326235)) (node (lf 8412526037914533249156) (lf 1925327) (lf 1925227) (lf 15771762704))) (node (node (node (lf 13355786375) (lf 139652339056726) (lf 13355786375) (lf 13355786375)) (lf 7449485359) (lf 51132995510293) (lf 9445818464106941382832)) (node (lf 5704425491) (lf 9002857885867424759956) (lf 68725718556749) (lf 9445872513900345131196)) (node (lf 12819112087) (lf 6778560517) (lf 9445746397716005191840) (lf 3178801)) (node (lf 1035923583082487970) (lf 14027432077) (lf 68726792429645) (lf 16107462768))) (node (node (node (lf 11342520453) (lf 131956831289446) (lf 11342520453) (lf 11342520453)) (lf 3288719377) (lf 52232641470535) (lf 2023635)) (node (lf 5838659603) (lf 12819325083) (lf 1135030266232471756) (lf 9408965512754617893054)) (node (lf 15100813457) (lf 5839052807) (lf 128108474179749) (lf 3178833)) (node (lf 101716168335497) (lf 4058707078566841466894) (lf 8855504637150434525356) (lf 12080144436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1212358c5c70d61 0x19e4172489786fa 0x1a9437842db85b6 0x2266223848685cb) (w 0x226e363866508c1 0x105244ec6650de1 0x9ac292816d00ce 0x19cc371489f84ce)) (q (w 0x14bc24646e38dce 0x19ac17646e78d3e 0x19d42c648a18b32 0x71417445878b0e) (w 0x1d5c0d382210b1b 0x1c5438887170e82 0x1692451c00b0e1e 0x1bba452c6810d16))) (q (q (w 0x1a1437a48a78c0e 0x1141b948a98cfe 0x1b7423884750bda 0x22ae22a86930d6a) (w 0x121a456c66705d5 0x19dc23948af8cda 0x1a1423a447388f6 0xbaa23dc6930dba)) (q (w 0x1acc36e48b1855e 0x111c23148b38d26 0x22de34f8490916b 0x1a9436548b98216) (w 0x414084801e9177 0x123c33f8494917b 0x204c2f68808891f 0x17b442144959022)))) (q (q (q (w 0x1b7245fc84b109a 0x5f409948c18cf6 0x23162b485949187 0x22ca463c0f708e9) (w 0x1ff43fd87f10bda 0x1dd2464c7eb0ff2 0x127c3f748cb8f4a 0x1acc37048cd8fd6)) (q (w 0x23460be812c919f 0x1c0c35983290dc1 0x2356198823491a7 0x20542298533116d) (w 0x15ea46bc8051006 0x1a9437648d98cd2 0x237615782ca91b7 0x1bb246fc5210921))) (q (q (w 0x1bba470c4850cca 0x1acc36f48e38d4a 0x231e34d88c691cb 0x6ac0d888730469) (w 0x1c0c46748e78316 0x23ae34082de91d3 0x1b92476c7350205 0x123a477c4c50ba2)) (q (w 0x17b437148f18a66 0x23d626b815491e7 0x213a47bc6931005 0x23da47cc81501ee) (w 0x3dc42548f78d2a 0x1e243bd48fb9022 0x23f611083b10eb6 0x23fe07882bb05bd))))) (q (q (q (q (w 0xff61fc83fd11c1 0x1d76110871f0eb9 0x1212470c45308e9 0x111c2324901913a) (w 0x2416335857a9207 0x201245cc5331171 0x1cda483c7ed05e2 0x1c7c39d47378f42)) (q (w 0x242612382348e77 0x15ea485c5f30dc5 0x634109490d8ad2 0x1744371490f8316) (w 0x244e290848e9223 0x130a48ac6ab0de1 0x19b423249178d6a 0x1d6e3ad82209233))) (q (q (w 0x246e0be85270ac5 0xf1248ec6070de5 0x159420484b307c2 0x181c2ca491f8ac6) (w 0x121a491c5691243 0x207445e4925913a 0x22f2493c10b0fa6 0x1b2a45ec8190fa2)) (q (w 0x24ae26e89298646 0xcfa496c5d30d99 0xdbc23b492f82e2 0x1af635e868e9263) (w 0xb22499c323058d 0x232c3cb49358cda 0x24e630c89378762 0xe7a49dc19303dd)))) (q (q (q (w 0x199c378493d86a6 0x14244a0c2e9127f 0x251635986f49287 0x1d5c4a3c7a10e29) (w 0x94c30049498016 0x8d24a5c5830b12 0x1b6423c494d8652 0x253e17082db0d1a)) (q (w 0x1dda4a6c3271299 0x251e1d8800b128e 0xb1a4a8c31d0d95 0x198c2bc4953855e) (w 0x255e284848492ab 0xba24acc5f90b09 0xbfc199495b855e 0x1c724aec16d02ce))) (q (q (w 0xaec06c471d8e3e 0x257e33485768e3f 0x93c11a496188c2 0x25961a9858292c7) (w 0x1b1a4b3c19b03dd 0x1ad434749698d4a 0x135c073846292d7 0x25be0cd857a92db)) (q (w 0x15224b8c4470909 0x17dc1e24973884e 0xd3432f86590802 0x197c126865692eb) (w 0x180e32b860312ef 0x1b224bcc6bb0469 0x9e419f497b8bb6 0x1b224bfc65f12fb)))))) (q (q (q (q (q (w 0xd6c23049818c76 0x261620b85489307 0x2a4c3c5d10d8d 0x1af238ac7170e2a) (w 0xd6c40446bd88b2 0x26261e886c68e2f 0x8d24c5c2790679 0x109c1d2498d83ae)) (q (w 0x25264a48220931f 0xb224c8c4290a91 0x264e49483170cce 0xaf635d82bd0d1d) (w 0x8824cac427073d 0x19ac17447578eae 0x26663318576932f 0x1b2a3bbc7770761))) (q (q (w 0x2676230899b8cca 0xb7a4cfc35b073d 0x35415f49a1849e 0x268e2fd858481ab) (w 0x2a4d2c4d308c1 0x118a387c7110e1e 0x135c2a2471189ae 0x25e62e78978934f)) (q (w 0x26a635c852d0dfd 0x1bda4d5c5010a89 0x131423a49ad8d66 0x3340a049af81b6) (w 0x122433682ec9363 0x26d61b785889367 0x1b1a4dbc66d0911 0x199c36549b98ba6)))) (q (q (q (w 0x11ca4dec2c91377 0x14243fe49bf86de 0xcbc37f49c18fda 0x271603e80b09387) (w 0xb224e3c081016d 0xe924e4c32301ce 0x114c24849cb80da 0x176c19086c8939b)) (q (w 0xec44658784939f 0x270a4e8c5151197 0x3f424449c38d76 0x2756147833e93a7) (w 0x271a4ebc6650909 0xd4c23949c7854a 0x276e229847693b3 0x15e24eec1710671))) (q (q (w 0x138c45a49df8cd6 0x2e24f1c0e713c3 0x91c16e49e582e2 0x279e12686df0d0e) (w 0x1bb24f4c095016d 0x138c23149eb8c0e 0x27be316823493db 0x11924f8c51d0919)) (q (w 0x19824f9c35b11b2 0x11c22d0c65d0b42 0x149c37c49f586d2 0x27e61a9858a93ef) (w 0x1b2a4fdc5690b2d 0xb724fec6a509c6 0x27fe11382b9037a 0x156a500c19305b5))))) (q (q (q (q (w 0x102c31a4a0389fa 0x184430988fc940b 0x28263348598940f 0x3cc09a803905c1) (w 0x283633185949417 0x158a507c5d10dbd 0x14842b14a118862 0x10c428e85629427)) (q (w 0x285e2e986c8942b 0x15f250cc3750b59 0xdc0974a1b8ba6 0x10ac1d34a1d8266) (w 0xb7a510c073143f 0x131406d86e10d0e 0x1662511c46108ca 0x1652512c56906fa))) (q (q (w 0x28242444a278c0a 0x273624c89cc9453 0xde01b803905b5 0x1212500c0db1401) (w 0x20a504c37d1412 0x772515c08d016a 0x1b7a516c26d00ca 0x12740994a2f8bda)) (q (w 0x212c30388449463 0x28d61be84889467 0x16a2484c2671211 0x3dc23b4a3780be) (w 0x19d434582dc9473 0x19d434582e09477 0x28fe35085ac947b 0x290634d84531471)))) (q (q (q (w 0x2a521c3e90119 0x1a742d2471d8e3a 0x291e28f848e948b 0x15b42d786a10b51) (w 0x292e2b68a3e9493 0x1922526c073074d 0xdf42cd4a4f8856 0x294e116832c94a3)) (q (w 0x295634c81b905c1 0xb8252bc4c51169 0x147c45b49a19342 0x296e303864294b3) (w 0x2976148828f0f81 0x22ea52fc31d13f9 0x15a42cc4a61863a 0x1b742a8865c94c7))) (q (q (w 0x299e35186e494cb 0x1b8a534c2470551 0x13bc23a4a6b84a6 0x29be280855e94db) (w 0x11da538c56d0b45 0x189c4bc4a738076 0x220253ac6fd0df2 0x235453a4a77863a)) (q (w 0x29e634e861f1386 0x1b7453dc6830b15 0x8d419786f894fb 0x19ec37e4a7f92f2) (w 0xd6c43b46fb8df6 0xfc12881bc8dfb 0x28b60c68a2c9503 0x77a540c18b1501))))))) (q (q (q (q (q (q (w 0x63c15f41df831a 0x18ce2e58632857f 0xe521c8c34d0721 0xd341c94395869a) (w 0xdc61a583708727 0x7721b9c34b06e5 0x6340f141dd831a 0x7860c681e083c7)) (q (w 0x17fa31ac5cb0c69 0x172430045ff8b92 0x6f60c581bc8c03 0x6fa0ddc18b0375) (w 0x62c0e041bf8316 0x35618080d48383 0x2422180c49b1481 0x172c50249098316))) (q (q (w 0x178e2e085e2940b 0x17a22f5c5c10bd5 0x17042f345e98b82 0x17962e085e48bcf) (w 0x11420e9c18503a5 0xd0c1b34451868e 0xe1e1a2838686cf 0x186a0d2c1830349)) (q (w 0x170c30e461b8b86 0x185e2e186168c3b 0x15aa30cc5c30c31 0x60c0d3456b8b8a) (w 0x6a60c181a8834f 0x2562469c69511a5 0x1a444d149598d22 0x26d634b89b49347)))) (q (q (q (w 0x29f251cc69b1471 0xca44f34a418d22 0x247e1a5891e93cf 0x25d24a7c695129d) (w 0x8c44ff49758452 0x22ae1e088aa93ff 0x281a1fec50f07f9 0x9a444f4a078b86)) (q (w 0x227e34a8a2284d3 0x2a0c1c1831145 0x1c4c005471b8e36 0x2e38c800a8e27) (w 0x88238cc7530441 0x1d6411047538eaa 0x1d563b983b08443 0xec23acc7750761))) (q (q (w 0x1dec1d847738ef2 0xec63be83b08eeb 0x15aa228c78308a1 0x1e2c2b547798f1a) (w 0x1dee3d386b08ad7 0x1cca358c7a90d61 0x1e8c38c47338f46 0x1d563d187548e33)) (q (w 0x1c4a3a1c7a50e85 0x1e943a947138f4a 0x1d663d287588ea7 0x1d323a2c7a10e89) (w 0x1e843b4474d8f42 0x2e3cd800a8ed3 0x1dca110c79b0441 0x1e2439347738f36))))) (q (q (q (q (w 0x1cc63c487308e4f 0x1e023b5c7890ed5 0x1e243c3477d8f12 0x1c6e3c4871a8f03) (w 0x1d223bac7890ee9 0x1d9439f47498eca 0x1d463b287508e7f 0x1ca2392c7650e49)) (q (w 0x20c400f47298eca 0xeee1dd801e8ecb 0x7a1a7c34f003d 0x20bc00f434b8696) (w 0xd061a0801e8f07 0x7a1a6c34d003d 0xed400f435186a2 0xf061e0801e876b))) (q (q (w 0x7a3c3c7e9003d 0x206400f4789904a 0x1e3641c801e8f17 0x7a3cdc83d003d) (w 0x207400f47a1906a 0x1e96414801e8f47 0x7a3d3c821003d 0x1ecc00f47a99002)) (q (w 0x7600e83c4803f 0xf123d9c7cf0789 0x641e240138026 0xf163ee87b28033) (w 0x3523b2c7dd0ec9 0x1f6c3c140d5831e 0xd063e683408f07 0x1de21a8c19106a1)))) (q (q (q (w 0x6242b547798312 0x15ae3e387868313 0x1e2a3c3c7d70f11 0x1f843c647898fa2) (w 0x1e363f1879a8f17 0x1e8a3cdc7df0f41 0x1f643d247a18fa6 0x1e963ea87a68f47)) (q (w 0x7a3d3c7c90f51 0x1a544f3401f8f56 0x1eae1db88aa8f53 0x162a3d9c66b0595) (w 0x131434486cd0ba2 0x1f3e34b847308ee 0x1fa60cd8905058d 0x200615982b11291))) (q (q (w 0xcb240cc315067d 0xb842c282b90be2 0x6c434c8a3d05b6 0x10dc32b481d8b6a) (w 0x148c00c48218bde 0x95c37048258a32 0x1a14417c5ff1053 0x1a4c23a847307c6)) (q (w 0xb7a418c4ef08f6 0x1aec41ac9a1065a 0xabc16448398d0e 0x6c415d82e0907b) (w 0x22ae07384649147 0x279e07780f50ad5 0x288e14a85d3149d 0x202a53ec37d1015)))))) (q (q (q (q (q (w 0x21e2541c8110c0e 0xa5419e4a8586b6 0x2a260d782e0950f 0x1b7241cc6731071) (w 0x115c1a5482f905e 0x20ba545c473118e 0x22cc359847107c6 0x15da546c4ef0d26)) (q (w 0x66c1634a8f86a6 0x2a4e50b86671523 0x16b454ac6050ddd 0x2ba54bc6830d46) (w 0xb7254cc26704e6 0x27fc15c8a9b8086 0x112c224894693ff 0x2a7621383a6928f))) (q (q (w 0x15ea54fc4230a91 0x36c33482db0326 0x17fa550c46708c2 0x1b8416e83e704a6) (w 0x2a8e33d86810dbe 0x71e0e381cd1291 0x6f24a4c6b30df1 0xb7416f804304a6)) (q (w 0x6f637186e10d0e 0x27fe15c89ff05bd 0x165a552c06d0171 0x2a9e2b486070396) (w 0x12c248ac5051229 0x175432044b18d56 0x2aae0e589fa9553 0x23be2a488ef0c91)))) (q (q (q (w 0x16f42d24aad884e 0x2ac6148833e955f 0x2ace2e085c30c85 0x17aa55ac4d70a91) (w 0xbaa55bc7750f26 0x36c2324ab9856e 0x2af626384609577 0x252255fc5050a89)) (q (w 0x19b41754ac18d3e 0x2b160c982e29587 0x2d2563c6b70dc1 0x134c54f4ac9812e) (w 0x2afe2658abe953f 0xcfa565c3e50119 0x11c1b94acd8632 0x1662567c3e305c6))) (q (q (w 0xf9c3704ad18396 0x2b5633382e895a7 0x1e3256bc1c905d9 0x2b6644780130032) (w 0x2b6e2e085c30c81 0x15da56ec3fb0c81 0x208c41b8adf8ba6 0x2222570c3430692)) (q (w 0x2b8e2e085c70d92 0x1b1a572c6a5142d 0x18fc2a44ae78b8e 0x2bae15a866e95d3) (w 0x1b2a576c531091d 0x1bfa188c3110d52 0x97c3774aef8d3e 0xd1c1a1846095e3))))) (q (q (q (q (w 0x171c2e186ee95e7 0x1d543c785e895eb 0x170411e83cd15ef 0x2bde2e08af695f3) (w 0x64c0f84afb847a 0x97456a8af095fb 0x1dfe3aa877e95ff 0x17a2580c1e705d1)) (q (w 0x1c044a24b03847a 0x15e2583c61f160b 0x1c045604b098b8a 0x1ab430c86ee9617) (w 0x2c3e3358598961b 0x2b9a588c25d05dd 0x8ec3664ae78b82 0x177c1b089609627))) (q (q (w 0x2c5e02a8598962b 0x165258cc5690af1 0x2c5a58dc3f507f6 0x14cc44a4b1780a6) (w 0x2c7e30f865e963b 0x1dda590c5690aed 0xf4c2be4b238832 0x1a1c3704b25879e)) (q (w 0xf4c57d4b2785c6 0x2c0c3ae879495f7 0x170c3764b038b82 0x1ab43784b298b8e) (w 0x2cb61e985769657 0x2132593c695164d 0xc1419c4b2f8d36 0x2cce18483389663)))) (q (q (q (w 0x142c2a383f30dd9 0x2c262e08b08966b 0x2cde2f0823b0d91 0x15c636085710cdd) (w 0xe924ccc9990d91 0x11c1a54b398832 0x2cf621483a69677 0x2cde2f08955166d)) (q (w 0x1e1a59fc02d03e1 0x2d06009801d0032 0x1c32589c23d1625 0x2d0e37c86ff0c3e) (w 0x2cea597c695165d 0x1a424b4b3b8316 0x2d1e280848e968b 0xc7419f4b4981fa))) (q (q (w 0x2d360c9857c9697 0x25825a7c68d0921 0x2d1a5a8c3c9079a 0x1a8c37f4b4786ea) (w 0x17042e2857696a7 0x2d5e35686ee96ab 0x2d6623b83e109f5 0x23925adc6251289)) (q (w 0x2d7634a83290bea 0x2d7e04b84350169 0x10d431083890829 0x233a5b0c531012e) (w 0x2d8e34a88cf8e02 0x2d961e483cd1135 0x2d9e3ba87930bcd 0x19825b4c79f0c31)))))))) (q (q (q (q (q (q (q (w 0x1a9c3654b6b8ba2 0x2a3e547847896db 0x1d6a5b7c30b0671 0x2d725b8c27b050a) (w 0x643d04b738e02 0x2dd642c801d0026 0x11825bbcb2b11f9 0x1adc3724b798892)) (q (w 0x2df649f82ea96f7 0x16625bfc35f0745 0x72c2b48aab07ee 0x2e0e1ba848e9703) (w 0x11d423b83e106e5 0x2e1e00780f1170b 0x1b7a5c4c3bd09f5 0x9d453f4b8b8d6e))) (q (q (w 0x2d765ae8ac1128a 0x8d44a685f50dbd 0x2e3e1a983a2971b 0x6459d4b9188ee) (w 0x2e4e26e85449677 0x168a5cac01306e5 0x29d25cbc6f50d06 0x13744a84a758662)) (q (w 0x142c28287749733 0x142c28287769737 0x14562528514973b 0x2b6255ec4491579) (w 0x213a56cc88f003a 0x14cc41d4b9f8a66 0x2e8e2e986489743 0x2c25d2c401087d)))) (q (q (q (w 0x15220afc16102be 0x10a42a34161884a 0x63c0c582dc884b 0x2ea634382e0974f) (w 0x2eae07e8375092d 0x26725d6c38f0925 0x25825d7caa1060a 0x1e6a5d8c4d50ba6)) (q (w 0x2ece443801d0032 0xf125dac5310919 0xd441a6818f12d6 0x168c13881dc976f) (w 0x3c423b4bb98b52 0x2a6e54d82de9777 0x18ca5dec1cb03dd 0x2b044a28bbf84ea))) (q (q (w 0x123c07e82ee9583 0x283e1828a0e9783 0x2ba5e1c45b069d 0x18943014bc5848e) (w 0x17cc27988b28c07 0xa7404a80b4978f 0x189c19886f69793 0x11be23782e29797)) (q (w 0x2f361cf83f50a8d 0x2f325e7c7490349 0xfc44e84bcd8832 0xd5c2ef857697a3) (w 0x2f56579881697a7 0xdca5ebc74d03a5 0x2c6c2a34bd987c6 0x1dae3b5879297b7))))) (q (q (q (q (w 0xba25eec06d0421 0x7441764bdf839e 0xfcc1f7859497c3 0xe7a5edcbdb17c7) (w 0x1e5c30d4be586ea 0xd141a1839e97cf 0xe0c0e8859897d3 0x2fae294848c8707)) (q (w 0x1b225f6c2410349 0x102c1ca4bef862e 0xedc27c459f8b3e 0x4040e944f989fe) (w 0x2dc01a808c89ff 0x5dc4d34035816a 0x2fce04680b897e3 0x5a40b382730145))) (q (q (w 0x2fd61de851b04e7 0x1b725fbc5010de1 0x295c3724bf98e0e 0x2fee277847294af) (w 0x2eba5fec5ed0db9 0x174c4cc4baf86b6 0xe8a600c35b17ff 0x42c46f4c0386b6)) (q (w 0x17442c34c05893a 0x28de02e8a36980f 0x2ffa604c5ef0b0d 0x17442bb4c0b862e) (w 0x303e2138546981b 0x4ca608c07d0269 0x304e03b817b0212 0x305630483790b29)))) (q (q (q (w 0xe7a4fdc1cf13f5 0x4d260bc35306fa 0x162260cc12f00b6 0x115423c4c1b947a) (w 0x307e26e8542983b 0x1612610c69b05bd 0x2a82611c5f1036e 0x15b42c24c2586b6)) (q (w 0x25413280ae984f 0x18343764c2983ba 0x30b61208af69857 0x18341bb83fd07fd) (w 0xffe1ad857a87fb 0x1b8a617c14102dd 0x257c2324c3189de 0x30ce1ad846692bf))) (q (q (w 0xcfa61ac5030a89 0x118a61bc31b1626 0xba2255c4a50956 0x11820c2c185030e) (w 0x61e1a1834709c6 0x11d2549c3171525 0x2bca61cc471008a 0x105c1d04c3b89aa)) (q (w 0x30fe0668340987b 0x19ba4c0c9810ddd 0xd241a38c41855e 0x31160be855e9887) (w 0x1bea623c1770a89 0x9dc0b64c498c4e 0x3d461f4c4b8df6 0x31364ab883a987f)))))) (q (q (q (q (q (w 0x11d424d89571035 0x313e1a38345187e 0x39c1a1834708c9 0x314e40b8c518ffe) (w 0x209a62ac6930d2a 0x1bd4302861f0b2a 0x20cc33786a51076 0xd241a3834515c2)) (q (w 0x127c4634c578d7e 0x316e0c3881698b3 0x265262ec3231079 0x1ffa62fc343068a) (w 0x1a4c34a881712da 0x2f52630c837068e 0x319640b8c6389ae 0xabc633c3150591))) (q (q (w 0x1dee110877a98d3 0xc54635c1770671 0x31be59886e498db 0x17442f685771045) (w 0x31bc638c3490686 0x317c419817718e7 0x20dc25c84c118c2 0xd241a1857698c3)) (q (w 0x1b7263bc82318eb 0x130463cc70718e2 0x15640964c7b8972 0xd0405780b7007a) (w 0x2040c0813d012a 0xd1c1a2848901fa 0x31f620b8be8807b 0x31fe24e817f0ab9)))) (q (q (q (w 0x8d401e881b18fa 0xa543f3813f0f62 0x1b8419e82790522 0x31d441185fb1662) (w 0x20b43e68c6f0ba2 0x20cc25c84bd0982 0x20dc630881f18f6 0x2bcc0a58464807b)) (q (w 0x31f42ae849f102e 0x12e425e8343068e 0x31f42ae4c7b82e2 0x12fc61f84749903) (w 0x10f42b04c838972 0xf2643c707190b 0x3154630881f18f6 0x174c63a403d906e))) (q (q (w 0x1a5c4e4881698ab 0x12f42608c571393 0x2b8262bc2af0ce2 0x315c38288331392) (w 0xabc33786a51076 0xf435f8349068e 0x1ffc34d8c5a9393 0x320a4e4c03d1392)) (q (w 0x272401e8c5b093e 0x2b8618e83389393 0x272440f8c5782ee 0x317c419403d807a) (w 0x274a4e4c6fb0e02 0x20ca4e9c347068a 0x31863498c5f18e6 0x3182631c45d18c5))))) (q (q (q (q (w 0x3ac0aa4c618d66 0xa3c3938731010a 0x1441587cb16e2 0x502398c3ab0012) (w 0xbc416f82b90576 0xc243ff87310fce 0x8ec63084c5062a 0x4dc19c833d060a)) (q (w 0x31863498c3f08ba 0x31ce17881b105b5 0x31ee34e861f0de9 0x320e1a3834512ad) (w 0x320c41d8c6118c9 0x31aa644c03d02ee 0x315c41b4c8b862e 0x31cc4114c899912))) (q (q (w 0x17441488c750fce 0x1a545b186e51066 0x9743bd4c758d66 0xabc4ad83070cde) (w 0x131406d8c750ffe 0x318440b8bd508ca 0x20ac3e583470dd2 0xc141d683490686)) (q (w 0x20dc19e83390476 0x40c39b8756875b 0x20ac3e588b1060e 0x313a3bdc009000e) (w 0x131426b881708a6 0x1f9c17882de989f 0x11845ea8731187e 0x40c17582ad189e)))) (q (q (q (w 0x1f2c1a382210e72 0xd0c00480071056 0x1a54182881b026e 0x8ec57f877b0ffe) (w 0x1cc641b8339067a 0xd1c17bc2f715d5 0xc74398477b8692 0x22e2398c3390ef6)) (q (w 0x205c627c4530936 0x1cc441d83ad1876 0x322440f81771036 0x30121d6c03d103e) (w 0x30fc398c4750ce2 0x20ca630c49d08a6 0x209c2ca860718f2 0x19ec34f86a11076))) (q (q (w 0x20da63ac349068a 0x1a7c63a883b14be 0x1b461e4c758ce2 0x42c290812d0aba) (w 0x12741a1834502fa 0x205c1a183471576 0xd142444c3d98c2 0x1b41d04c61868e)) (q (w 0xd1448180db025a 0xec0964c798686 0x31e440b8c3f08e6 0xe8a63cc55d082e) (w 0xd0c1a28c8980da 0xbc445587fe991b 0x22ae1a183470fce 0x20cc148814b0679))))))) (q (q (q (q (q (q (w 0x22ac0c388370e0e 0x323e20b839e9157 0x323409588ab0ac2 0xd0c1a2890317aa) (w 0x240c06d88170a02 0x140463c849f102e 0xd0c1a38345090a 0x206c0be8c6101fa)) (q (w 0xce2455c3ad187a 0x32460a88c798296 0x205c1a1890317aa 0x324e644812c9207) (w 0xd040668903093e 0xd1463080fd1156 0x5f461e881b0686 0x127c5ea48ab875a))) (q (q (w 0x7dc2d24c3d898a 0x740098340992b 0xf6c64cc431192f 0x1c1448d4c9b905a) (w 0x13bc5308836993b 0x326c64e883b098a 0xf41d688ab187a 0x327e0738c669937)) (q (w 0x13145794ca1855e 0x22ac64d88171947 0x6e417981349937 0x1a242c580390366) (w 0xdbc11384770c02 0xf41a0817d0282 0x5f4649403d8d2e 0x3154411803d01a2)))) (q (q (q (w 0x205c27784ed106e 0x30f41a183451946 0x326c41983ad1156 0x205c0798c50807b) (w 0xf40668c3f0682 0x33634c88a2807b 0xeb61a183450745 0xeb2455c6a10925)) (q (w 0x30fe3d88c3d80e6 0x206a628c2530375 0xd1407e810b0912 0xd145684c55868e) (w 0x10dc64c4c938692 0x326e2c084789933 0x1bea651c5270df5 0x207a652c6250a6a))) (q (q (w 0x1a4c5364ca798be 0x32ae3598bca9953 0x124a656c4330ac5 0x5b2657c4910812) (w 0x2040954cb18662 0xf8423b4cb382f6 0x2d6423a4cb588ea 0x32de311865a96b3)) (q (w 0x1f465cc9910f61 0x32ec0bc87b09977 0xa9405c4cbb80fa 0x32fe147833c997b) (w 0x1be264cc82d1931 0x20ea181c30305fe 0x13142ae4cc185ca 0x13b42394cc3882e))))) (q (q (q (q (w 0x12340338490998b 0x4441c5848e998f 0x332e27880191993 0x2e8628082e51741) (w 0x124a666c5ed0b09 0x10dc00c4ccf80ca 0x157c2b284bd0806 0x1bd45df86f8897b)) (q (w 0x334628482e4977f 0xb240c980db0f9d 0x36c16447cf858e 0x92c17f88d499a7) (w 0x244058816d016e 0x10a403687b102f6 0xd145f483a3082e 0x14041a1882d0f9a))) (q (q (w 0xd14630848501fa 0xd1c1a28c4d068e 0x2e865d0883691ab 0x50266ac1c305dd) (w 0x212260c6b70982 0x13142a481550852 0xc543ff80eb118e 0x8843ad872f0e4e)) (q (w 0xce457f877b0476 0x1441587cb067a 0x114c09b83ab0012 0x206c63188170936) (w 0x2aec096400982ee 0x220aac343068e 0x313c41d400988fa 0x1ec17940098012)))) (q (q (q (w 0x260048c648443 0x1dee25f84b908e9 0xf400488d51035 0x1f2e3528b988013) (w 0xa54415c1730679 0x12142808c8091ab 0x127c0be8347068a 0x2aee004881f09de)) (q (w 0x240a5fec69117f9 0x1a143704abb9576 0x19ec3428cc698c7 0x12f638384bc9903) (w 0x1c0c41989211075 0x5f4665855f097a 0x209c1a4882d068a 0x43424e848f071e))) (q (q (w 0x248606d8c68897b 0x205c463877b0ffe 0x12e4663867118ea 0x127429084bd097e) (w 0x207c01e8abb1036 0x5cc19c44bd8012 0x5cc14a8b4a9577 0x31d624f8c5a9697)) (q (w 0x205c07b8c5d0ffd 0x434630881a9997 0x36c6654cd781fa 0x32340aac12d02aa) (w 0x31d40be8c8d99ae 0x12f441b8009103e 0x324c3f34009807a 0x12f630388e2807b)))))) (q (q (q (q (q (w 0x206a63ac5270ac1 0x240e24f849d1206 0x20da665c1b105c1 0x140438387051982) (w 0x3262660c55d0aca 0x31f46604c998032 0x209a63ec90302fa 0xf62d785b5007a)) (q (w 0x3b415d845b01b1 0x25345b14cc1820e 0x325e00c8c9699b3 0x2e2a66dc173067d) (w 0x20b464c4b8b8bda 0x139c5ea4c998862 0xf6c64c4cdd898a 0x20dc530883a9933))) (q (q (w 0x337e26287070e0a 0x12142778ba11035 0x13141a3834517aa 0x326466f85630a02) (w 0x31f4481817d19ba 0x31f64168c969743 0x162264bc2670cb9 0x145c48b4c998ada)) (q (w 0x1c0c5be883a99bb 0x4b42b2850101fa 0x1b43d881810aba 0xe8c26284170856) (w 0xd0c1a28bd517d2 0x20cc4818c5b106e 0x1b40964ba19742 0x31841d180fd17ab)))) (q (q (q (w 0x29b4229881b02fa 0x316e34d8343068a 0x5f40368c5502a9 0x20dc1a183450746) (w 0x5564818ba118b6 0x36c07b8465102d 0x5561a1834702aa 0x314a517c691145d)) (q (w 0x148440d4ba182aa 0x130a629c501090a 0x1bea62dc5190d72 0x314a66fc403080a) (w 0x9ca629c347068a 0x4b402c8407015a 0x157462a80ad82ce 0xb2406d817d18a6))) (q (q (w 0xabc4818009062a 0xeb2139c1550ffe 0x206c63080fd17aa 0x20ec06d817d189e) (w 0x20dc19186a50592 0x2e84621827309de 0x5543ff82af1206 0x11c434286dc82ab)) (q (w 0x9ce34983d907ba 0x25ea203c0db18b9 0x10ac32349038636 0x95c300497b852a) (w 0x2f5622c8cc69743 0x32aa621c2910c8d 0x1c045ae4c538e02 0x31560aa8ca696bb))))) (q (q (q (q (w 0xf4653c1930b0d 0x11dc3ff80db11ba 0x32ae229849b0602 0x207a670c6290cb1) (w 0x311a671c15518da 0xeec66b848f0a02 0x1f3467187ff1982 0x335e0aa881f0012)) (q (w 0x9e43ff81771031 0x10041a0865b1982 0xf466b838b0816 0x242f68cab06de) (w 0x1a4c2628155103e 0x31f462a88330936 0xcf2655c4f309d6 0x2d844134cd782ee))) (q (q (w 0x1e5439280751926 0x90421485e90f62 0x15dc1d6857b17d2 0xd241a18007000a) (w 0x20cc0aa881f0756 0x7942dc40058d7e 0x32ac0028822800f 0x13cc2758c7d18aa)) (q (w 0x1974182897c800b 0x189420b853f0dbe 0x20ec5f487010d66 0x15dc4ab84850ba2) (w 0xd1c1a2803d1046 0x55440f83490686 0x1c0431286568757 0x255c1cf883b082e)))) (q (q (q (w 0xd0c1a3834518e2 0x20cc1d58155103e 0x1440d8c5f0d26 0x13ac63e8155103e) (w 0x322c40f400589e6 0x1441b83ab82aa 0x197e312865e8e4b 0x32e2498c0f51261)) (q (w 0xd024bec17102f6 0x330424d836f191a 0x4b25b0c3010012 0xec1b94c558216) (w 0xc0465a8b6118aa 0x5c424d8c7188a6 0xd1424285451036 0x3dc0aa881f068e))) (q (q (w 0x1a6c6384c7d8d36 0x55440f897d01ee 0x31c60b88ae092fb 0x32ec1a084570e3d) (w 0x31c40b3812d00b2 0x25f440d8c6101fa 0x3dc0aa881f0012 0x1f9a4becc7d0a02)) (q (w 0x4ac3d882f1187a 0x1f9a61ec0590122 0x1241788087187e 0xd0465d81b50256) (w 0xcbc11a871f187a 0x3f40b481670662 0x255c6308c711076 0x126c234846b1036))))))))) (q (q (q (q (q (q (q (q (w 0x3dc63e850112fa 0x1f341a287250ffe 0x207c0048347105a 0x1441b84c502aa) (w 0x1ec03f8340800b 0x11a61ca848c8093 0x13140028461102d 0x122002c343068e)) (q (w 0x6c434c82171146 0x7742d2404985e2 0x1a7430f8095187a 0x3f441d850102ce) (w 0x206c6308957090a 0x5ec4138b610ada 0x241a387e71926 0x317c419803d01ee))) (q (q (w 0xd0c1cf84290f62 0x1c960aa881f068a 0x1ec439282a50091 0x20cc01e839f0852) (w 0xd0c1a280f718be 0xce201ec155103e 0xb6c1828be90a7e 0x15ec0c980f705e2)) (q (w 0xf441183430692 0x205c0aa881f18fa 0x7b419e4049830e 0x1f9c5f483ad0a7e) (w 0x207c2bd8c7d0092 0x208c1a1834902aa 0x13740c38817007a 0xf641b8155103e)))) (q (q (q (w 0x20dc01e83ab0ffd 0x9dc66c8832807b 0x1f340b789c918be 0x55440f8009105a) (w 0x31da004c03d000a 0x8d437285d10bf6 0x24198832f129a 0x1f341a284850a02)) (q (w 0x1a540028347105a 0xf43598ce30ffe 0xd1c1a28c4d13a6 0xbb2004c155103e) (w 0x126c470404981fa 0x1a54632816f81ee 0x55440f8ce30ffe 0x2440d803d000a))) (q (q (w 0x2622c8490800b 0x124201ec179150d 0x160a0aac4590a56 0x19dc344858918a2) (w 0xeae18a86cc830f 0x19221d6c315066d 0x1ec637287258ba2 0x23ca451c179067d)) (q (w 0x1c0436e48e18e0e 0x25f634886b30bda 0x19ba4e4c2610c35 0x1a4c23842c38586) (w 0x1c0c45949d389de 0x1a6c1704b6189de 0x1140984be981ee 0xa3c40c4c3d8076))))) (q (q (q (q (w 0x313613c8336987f 0x1a640d880ed05c1 0x317e28f86f498a3 0x6ea5adc52316b5) (w 0xc5c19c4c6584a2 0xecc218860298ef 0x743c446038e0a 0x31f642480190026)) (q (w 0x322e07680f30f11 0x123c248838f1785 0xae416e4c8d8d42 0xa6c10a4c938362) (w 0x111c2444cab83ae 0x32ee34e85a29973 0x16942d386a10725 0xf4c25283b09983))) (q (q (w 0x338e02381ba99b3 0x339607080e90e39 0x1c7a673c4d51339 0x3372674c45701e2) (w 0x50266ec4e908b2 0xbec11a4ceb85fe 0x33b637086dd04ae 0x2ece44380131765)) (q (w 0x1b24016871d19b1 0x336616386cb0592 0x2faa400c8010591 0x59a5f5c69f08b2) (w 0x1a944954ceb99d6 0x33be250812e9257 0x69a678c45f1079 0x1c6c3a2810115ae)))) (q (q (q (w 0x1b32679c75b0eae 0x104c3194cf58482 0x33d41634cf784ee 0x15c2444cf58642) (w 0x249267cc10105da 0x3e454449258a12 0x5dc5c94cfb8d36 0x10f40c080b699fb)) (q (w 0x340618e86c899ff 0x340e34a84ef02dd 0x268a682c68d05c1 0x1a744d64d07836e) (w 0x2ba419f4d098c3e 0x174418286e495d3 0x1524324833f098a 0x10b614a842d02f2))) (q (q (w 0xdc2685c3d1073d 0x13742a44d0d87c6 0xbc46594d0f8852 0x344e2138c1e9a23) (w 0xe4a68ac9370c35 0x190268bc5a50816 0xc541634d198c0a 0x276606d89d89a37)) (q (w 0x29b268ec29913d1 0x1a4c24f84ef18c6 0x318e201856494db 0x2cd41f7866512ad) (w 0x347e20b8546966b 0x1662690c04706e1 0x10f42b14b839706 0x1b41d34d238302)))))) (q (q (q (q (q (w 0x349e06d88dc9a4b 0x1de20c4c3490311 0x1c0468447798692 0x322e07b8c8a9a13) (w 0x9ca0b7c69b02dd 0x1a445c5427387b6 0x32ae2d98caa9717 0x3142649c6991925)) (q (w 0x13ac3d54c5185e2 0x20e635988388f57 0x2be25c3c69b170d 0x137c58a4af98c7e) (w 0x180e1df8602962b 0x2a8a546c7031519 0x3dc5454aa38ce2 0x2ade2e08ab69517))) (q (q (w 0x6f2560c69f1581 0x19ec54b41bd8d2a 0x2e3634a8b8c952f 0x2e2259bc239166d) (w 0x143c1fe4b898766 0x2d0e34e8b4287fb 0x169e2d3867d0b55 0x2e1a2d5c2bb18a1)) (q (w 0xf2c5a84b8788ae 0x2d9626f8b6496a3 0x2d721fec41b07f9 0x66c46e4b5d8d3e) (w 0x2c9c3428c9a98a3 0x2cea64dc6e10dc6 0xb0c2324b3b803a 0x13c57b89470d56)))) (q (q (q (w 0xe8c1e68241004e 0x15ec4918a63073e 0xb0e0c285690aee 0xb2a694c1cb12b5) (w 0x1c0c4a24d2b8346 0x32163828c849a5b 0x1b8a697c1cb05d9 0x105c1d24d3187c6)) (q (w 0x34d61f08d209a67 0x165a69bc2f505d1 0x34e612f8997932e 0x32d4023857f06e5) (w 0x34ee1be85948aff 0x21cc5a04d3d8ad2 0x17d419486e29683 0x147c24e8d229a7f))) (q (q (w 0x434083878c9a83 0x5400680fa9a87 0x1d643c2851281f7 0x351e41d888d1a8b) (w 0x15da6a4c4c50a91 0x352e33483570baa 0x353607f82b705d9 0x353e26f898908c1)) (q (w 0x33ba6a8c2610c39 0xfc41d24d5385e2 0x6a24b8c37712e2 0x3cc6084d558472) (w 0x41c076812e9823 0x35660ba85489aaf 0x357626e8d5b8852 0x152421384290f81))))) (q (q (q (q (w 0x358631686fe9abf 0x285a6b1c1090255 0x4143d2495592aa 0x172c4f74d658212) (w 0x17a24f7c69d0b5a 0x19a42bd85770482 0x318e631855e9acf 0x125a6b4c4d50a85)) (q (w 0x191a6b5c69f0a3e 0x30aa6b6c25d04c2 0x12644e94c2b8cca 0x191c11e8ab69adf) (w 0xc6c3654d718c82 0xba402981029ae7 0x3345c34d7585d6 0x1a424740cd81e2))) (q (q (w 0x17c2474d7780ca 0x43c646405b80b6 0xf442eb88fc9af3 0x35ee0c2857b0af2) (w 0x35f6355850d0dd9 0x1bba6bfc17f02cd 0x143c47e4d81915a 0x4a6c1c1850a1a)) (q (w 0x11e26c2c4390866 0x15126c3c6750d12 0x281a6c4c5470796 0x6140e34a07830a) (w 0x1c3e0c2870e838f 0x1c4a005c1850015 0x6144a34713830a 0x1c760c2871c928f)))) (q (q (q (w 0x1c6a38ac1850e29 0x6143ad471b830a 0x1d760c2875c8eb7 0x1c623abc1850ead) (w 0x6143a94719830a 0x2dde0c28b768ea7 0x2dc247ec18511f9 0x6145814b71830a)) (q (w 0x20060c288009607 0x339266cc18519b1 0x6146794ce5830a 0x1834308887e830b) (w 0x1c6c3a781d299e7 0x362e38a87988e9f 0xfdc1bf8d8d8c32 0x23f26c7c89712ae))) (q (q (w 0x20410642898512 0x364e21487c29b23 0x1d1a6cac70f0e41 0x191a6cbc1a70e36) (w 0x643d24d99884e 0x366e433801d0026 0xe7a6cec71d0761 0x28926cfc41906ee)) (q (w 0xf846984da18396 0xb2e0cd82ca87c3 0x5024c6c18d1319 0x4b225fc0d7097e) (w 0x123a698c10d00b6 0x365a6d1cc8d072a 0x365e16382c9005a 0x143c6d2c3770909))))))) (q (q (q (q (q (q (w 0x88c116832a9b4f 0x36ae0d082c69b53 0x1a840ec838f0b51 0x118c20c89469b5b) (w 0x36be1aa835d0a92 0x36c628385030eed 0x26f26d9c25f0c31 0x15726dac4e301ce)) (q (w 0x36726dbc3e707ba 0x3e423c4db986aa 0x226442c4dbb8d36 0x5ac07e85010a42) (w 0x1a4436f4dbd82ca 0x16126dfc5c90b9e 0x17241dc85831a42 0x70c2d64d218b9a))) (q (q (w 0x370e0e185a49b83 0x17242e786930dbd 0x371e02f83929b8b 0x4aa6e4c35317c9) (w 0x256c07e81e91a4e 0x372e03682af05d6 0x7d26e6c5af0b49 0x80464a4dcf8336)) (q (w 0x168a64ac5cd0b96 0x27826e8c5a500d2 0xe4c2d64dd381b6 0x19c43408a9a9bab) (w 0x376634a86de9baf 0x21226edc5c90b9e 0xba26e9c0f71ba6 0x72c0f94ddd8b22)))) (q (q (q (w 0x37166e2888a9bbf 0x219a6f0c1011b39 0x64c4fc4de3893a 0x379e2ed88fc9bcb) (w 0x1bda6f4c4ef1091 0x2340584deb8d3a 0x2d040398dce9bdb 0xf0c1df83b90b5e)) (q (w 0x161467185829b9f 0x3f465c884899c7 0x37c607f84869bdf 0x37ce07680f30ec9) (w 0x540338063185d 0x37de082812e9beb 0x7726fcc0ed0281 0x13dc3724dfb80ca))) (q (q (w 0xc141714dfd8d2a 0xc7419b4dff866e 0x222c701c2791c03 0x172421e86570e0e) (w 0x8a415382a90b96 0x18c4ae4e05845e 0xf0c6fa4e0780ce 0x382611782330666)) (q (w 0x219a705c31d1115 0x381613c8e0519ae 0xc744078ddb1115 0x9e419f8819060a) (w 0x219c2908d229c1b 0x19541538e0d02ee 0x8bc11482a91c0a 0xc1418b8dc4854f))))) (q (q (q (q (w 0x12941f88d9c9b8b 0x12241cf80bd0796 0xd6c2328461090a 0x383641685bf088e) (w 0x1c5426784e10eed 0x384641685bf1c1f 0x384455cc0ff1571 0x111c706846106ee)) (q (w 0x3846038806f06b6 0xa9e15384d71bc5 0xa9c4c1866d05d1 0x216435085ad0386) (w 0x21cc2e685cb1c22 0x8a41548e050b5e 0x37fa6f1c7f7045e 0x19c4340846501b6))) (q (q (w 0x2d442d6880f128e 0x64c0ce819b07de 0xe8c1d381c30392 0x172c6f181f303ea) (w 0x9e441685cd0b7e 0x16bc439835b0fee 0x8bc11482a91c0a 0x216415384609bc7)) (q (w 0xe8c03780711c1a 0x378c1ba87f706b6 0x8a415485af10e6 0xba2153ce05045e) (w 0x19b4334857b03d2 0xdd41d182a706b6 0x16bc439835b1bc6 0x8bc11482a91c0a)))) (q (q (q (w 0x371416342a78fee 0x382a6e2c2af0336 0x203c62683051bb6 0x21cc15388491b8a) (w 0xaa470286550b5e 0xa9e11782290fee 0x219c4c5c1771315 0x378e0bb8c0e9b8b)) (q (w 0x17242e786930db9 0x21cc47385849bff 0x17342e48233045e 0x34b4700888a91cf) (w 0x371413c85cb0d3a 0xb6c4d881689c0b 0xbbc182817101fa 0x38141998337067a))) (q (q (w 0x8bc0e181fb03ee 0xa9c13c83c30466 0x5c47038cc09363 0x16942d3869d067a) (w 0xefc11785cb1362 0xeb24d8c2790b9a 0x38364078e0584f2 0x38241a649b19362)) (q (w 0x222c07980ed1a5a 0xc5440782db063a 0x1f742e58c950b5a 0x81c0fe8dc50b9a) (w 0xa9c4d88337060a 0xc544074c9584f2 0x804338868105ba 0x81c19b8305192a)))))) (q (q (q (q (q (w 0x26c615382791362 0x30e264ac4531add 0x35be277869308a6 0x149c0bd843f1bd9) (w 0x121433286f1111e 0x8bc11485b30556 0x140415383bf0772 0x17c00689b106ea)) (q (w 0x37161c7885900c6 0x169434e8901111d 0x1a41c788591b8a 0x26c428085cd0b96) (w 0x8fc3a94dc586ea 0x1aac0e98d7b0e96 0x14c306860f0cc6 0xcdc59586f30de2))) (q (q (w 0x20b42df894116fa 0x14040f2858f04f2 0x221c2d888731362 0x223a6bdc2a70b66) (w 0x37b64d88d7b0a66 0x223a704c5331361 0x14047048e119282 0x17342d281c31362)) (q (w 0xe4c6f686a10b96 0x223a6e2c3bf1b8a 0x8a42d389ef1af6 0x173411987dd0b96) (w 0x7f465d8e109af7 0x17342e58d7b0386 0x37144d88501054e 0x26c61898daa854f)))) (q (q (q (w 0x90c5f18bdf11f9 0x199c33186ab079a 0x229c52d864716ae 0x9e441685bf0c0e) (w 0x1efa6bdc2a710fa 0x35ec44382a502e6 0x35ee13c8337067a 0x181c45386631a75)) (q (w 0x1efc15288871b57 0x222a6e2c2a710fa 0x3dc18e884914ae 0x173c17882df01b6) (w 0x346a52bc3050b92 0x6bc3b24ded8326 0x5dc19f4e09820a 0x21cc34c88e69c23))) (q (q (w 0x203c34a8e0a91cf 0x385601681a49c27 0xbc409582d10425 0xcf4175817101fa) (w 0x384c52b82ad04f2 0x38144078859189a 0xdc03d876485a3 0x295c15d82d1040a)) (q (w 0x216462683051c26 0x15e2102ce05101e 0x28c2168c23f0486 0x5c40bb886705e2) (w 0x295e085812a9463 0xcf4407810b1461 0x8161028e0504f2 0x5cc518c0810f7d))))) (q (q (q (q (w 0x81613c8205067a 0x172c2e7869f18bd 0xc1c189875c98bf 0x8a419682dc9c2f) (w 0xc5c1664e198466 0x387634b85849c37 0xba270fc4c514c1 0x38860e58b0f961e)) (q (w 0x23b2711c31b11f9 0x389615b88ed8e26 0xbbc174806f00e2 0x20b423e81cb1bbe) (w 0x814153887d0fee 0xdf47104e2784f2 0x21f471388591c53 0x81610287f7054e))) (q (q (w 0x28a61c281011451 0x1d5a713c1cb1411 0x13343634e2b8e8a 0x127c60c4e2d8d4e) (w 0xee41b8876501ee 0x4ac0af86fe9c5f 0x114020854f0ab2 0x38643408e2f1822)) (q (w 0x172c2e781810b56 0x172434c858b0e06 0x127c6f7415f8b9a 0x31326f7c1350256) (w 0x16dc0af880f062e 0x222c1048201040e 0x195438182ab0552 0x814153822f0452)))) (q (q (q (w 0x382a0afc98b10ce 0x9e419b83051b7e 0xc146ed8e0c8403 0x222c0af8279066e) (w 0x72c4a1415f9c06 0x250e085848e8413 0x36fe0af8d7b111d 0x21f4705c3751c41)) (q (w 0x38663fb82a71c1b 0x38be338868105b9 0x125c156867705b9 0xc1440781931c5e) (w 0xcdc1748d2903de 0x1fdc0e582791c32 0x3866153887d1b7e 0x3864718c5011281))) (q (q (w 0x21f46df87f70396 0x42c0af888f054e 0x195410085b89b7f 0x8a46df82070552) (w 0x36fe1538205045e 0x3dc424814f1169 0xcdc18282df01b6 0x36fc42c8279067a)) (q (w 0x36fc6e288589c33 0x8bc15580a50552 0xaae0af888f0452 0x203c70c8e13066d) (w 0x81413c82071c0a 0x371671487f6840f 0x2164153887d040e 0x371443e42079b7e)))))))) (q (q (q (q (q (q (q (w 0x37166df8859054e 0xc2c5e98d8305c9 0xc1416886df1116 0x15a469e8613189a) (w 0x173c32a85b510e6 0x21f441685c90b7e 0x19e46df8859054e 0x223c1028dc5040e)) (q (w 0x333a0afc2ab02be 0x7dc2c2420580d2 0x57c2e685c903fa 0x57c6bd81de83ef) (w 0x2162103c22f054e 0x802155c49d06fa 0x8a40f282a90e0a 0x806103888f045e))) (q (q (w 0x222c33cc317066d 0x239c0fb880f0d22 0x9e410087f703fa 0x78a0fbc87302be) (w 0xdf442c851f1aee 0x8bc0fb8a630556 0xa9c43e815f0386 0x57e4338207111e)) (q (w 0x23f20fbc193058d 0x1a5437241fd8c16 0x262c0af42019116 0x81e35286c882bf) (w 0xb32153c509181d 0x175447e48e78326 0x152c36e498b8bae 0x42c50e8c8c8a97)))) (q (q (q (w 0x10843244ccf82fa 0x35ee18283369aef 0x150a6dfc1930b15 0x13545d74dc58992) (w 0x15ec5f685769c0b 0x384e15a82e897db 0x38661ad84cd16f1 0x1662719c7190f1d)) (q (w 0xa140fa4e35838e 0x1dfc2174e37832e 0x6741b2857a8eff 0x7341c28a629c73) (w 0xd5c5968548870b 0x18e44714e3b883e 0x1d5c0e487149c7b 0x390614883369c7f))) (q (q (w 0x1b1a721c1cb10f9 0x1b22722c6a7094a 0x23f2723c6a9061e 0x13bc6ff4e498842) (w 0x392e30787569bff 0xb2426283050dc5 0x1c0c62f4e4d88c6 0x394603383929c9f)) (q (w 0x2b7e2b4835b15bd 0x23f2729c4d30a91 0x173c6fe4e558502 0x14e42e483c30772) (w 0x395e26d85489bfb 0x1d4c3a54e598846 0x39760e982b51cb7 0xe7a72fc3cb0c91))))) (q (q (q (q (w 0x74a730c3f107ea 0x28344534e5b9cb6 0x2aec3df4a0d8c0e 0x376c21e83051cc7) (w 0x399644387070cba 0x53c37288b51bd1 0xcf419b83050292 0x36f26f4c5c90b9e)) (q (w 0x37cc42481410122 0x230c688849f01da 0xbc40be83c30466 0xab45444dbd8102) (w 0x4241758df30eca 0xbc46de80fd020a 0xa4414a87f70f7e 0xccc44586951bd2))) (q (q (w 0x3994374822f0466 0x222c0af85c90b96 0x381c0078da29513 0x14840b4848f0282) (w 0xefc3ee810b02fa 0x8bc11983330786 0x1ba45448859093a 0x176472f86c69513)) (q (w 0x16fc19b830b1b06 0x1bbc3078903105a 0x127c4244dbd8d4a 0x13146c1855f09be) (w 0x18ec36486c70616 0x240c30787091b7a 0x1ba441685bf0c6e 0x140435286ef0d7e)))) (q (q (q (w 0x40401387149b7b 0xbbc6a681ef03e6 0x1e5c30c8db304c2 0x20b42df87770eb2) (w 0x397e2238d4e9bd3 0x196c3b285af170d 0x164051843d00fa 0x172c24f80f7025a)) (q (w 0x57c2e483bf045e 0x1660be822f12ba 0x7140e480211b19 0xbac1778765056e) (w 0x16407e81050212 0x21f46f48e5f1092 0x1404374882d1c52 0x143435286ef07f6))) (q (q (w 0xb940be8dbd110e 0x1ec05140599512 0xefc1178d110256 0x25740b48df905e2) (w 0x8bc11983330786 0x1fc0d7820c82d3 0x42417787650386 0xbc40b480fd020a)) (q (w 0x57c0be80590fee 0x2a2417285010dd2 0x4b403e8c8c80b3 0x38846f980a310fa) (w 0x123c3fb83751c0e 0x42c0be895d02d2 0x1ba41df822f0fba 0x127454482e50a02)))))) (q (q (q (q (q (w 0x1c7202cc05910b2 0x16c3b240a386ba 0x21f2544c133143a 0x1cc6e783a506fa) (w 0x105c21e87bf051e 0x172c38386590cba 0xb0a6c6c15f0b92 0xd6c69d8a250b26)) (q (w 0x111c43e85691b4e 0x16d442485b310e6 0x363432c8dff0fee 0x17242df85cb0e0e) (w 0x164407815f105a 0x327c42442c39116 0x203c157849f1b1b 0x373e43380591b7b))) (q (q (w 0x36c14a8a310259 0xbac07e883d066e 0x373c518c315055e 0x203c161888702fa) (w 0x60a6e7c86700b2 0xc6418381990336 0xa446e5833703ea 0x3fc6e787f705e6)) (q (w 0x5f415782eb0202 0x20b42df82c3110e 0xb0e4338059101e 0x28c26e7c6771809) (w 0x5f402c880f093a 0x37e614883ac9463 0x1644078a310fee 0x1c1c6ff8d8c9463)))) (q (q (q (w 0x21641578a31110e 0x164407888b0586 0xec23942c390ce 0x22ec63c883c9463) (w 0x203c1618c79862e 0x393202cc86700b2 0xb0e15785c9088e 0x172c2e7870714c9)) (q (w 0x37ca532c15f0b92 0x3636097813300f6 0x1a54381854b1a59 0x152e2e485cb0b9e) (w 0x1efc382843d0b41 0x784148828f110e 0x8bc036805d03e6 0x1fdc0e1815f0b92))) (q (q (w 0x1efc68887f683c3 0x5cc14880db01fa 0xce419b88b5146a 0x221c18284c510fa) (w 0x29946ed86dd0d3a 0x173c34a87030a96 0x127c42484470b92 0x21cc34c8d208a97)) (q (w 0x212443e85bb15be 0xa4470045a1910e 0x1fdc382888714cb 0x1a74714887c9a43) (w 0x172c2e785270dea 0x222c3fb8d211bb7 0x1c1432e4d218a96 0x288c1d38887082e))))) (q (q (q (q (w 0x1d942d5887306b6 0x1ec040807f0f7e 0x57c2e485cb00da 0x21f466a89ee9c9b) (w 0x37bc07e83750556 0x34841788e4d0256 0x152c4458dd302fa 0x1f74114849f1092)) (q (w 0xaae44785cd0466 0x1fdc07e82f11b19 0x1a7443e8ddb146a 0x111c0be85271a5a) (w 0x172c3818dff1092 0x16846e389ee8a97 0x1f741148ddb0e0a 0x11f42e683bf0466))) (q (q (w 0x23440f0845d0fee 0x16862a5888b1ba6 0x7c41d18de510e5 0x21f40e5837d144a) (w 0xefc2e58dc70b5a 0x1b423e85cd0b92 0xcb456281f08fbb 0x1a0434e887d0396)) (q (w 0x8a403681e10fba 0x152c4458dd30466 0x4b4424869b0fee 0x222c0be8dd30b42) (w 0x16b472141e18a96 0x173c37f8a2d05de 0x3f43fb85cd0b96 0x16860e582ee8453)))) (q (q (q (w 0x8a434e87dd90fa 0x226465c850106ea 0x3f43fb8059111e 0x27be18e86cc8453) (w 0xefc2e58e510b59 0x3f423e87dd0b9a 0xbb418e89ba8fbb 0x11d443e84c50396)) (q (w 0x37ec3ee867f0d3a 0x3f411488490d36 0x374c11787f703c2 0x223c155854b1116) (w 0x21220f0c86700b2 0x1fc3b28e4d019a 0x7841788c19026a 0x152c4458dd302fa))) (q (q (w 0x16444788670556 0x8a64338dbd03c3 0x1efc382843d0cb9 0x172c148828f110e) (w 0xb0a155c15f0b92 0x1c0c6ff884901ce 0x152e15583368587 0x330c32447dd8fee)) (q (w 0x28b61208cf50472 0x365c3ab86a9142d 0xb1c41685bf145a 0x2b1618b8db4945b) (w 0x97402987151459 0x20b419b895b05d6 0xabc163802d02fa 0x149c516c317107a))))))) (q (q (q (q (q (q (w 0x398a661c2c31116 0x221c382865d087a 0x1f740f280dd1986 0xb0c4458317107a) (w 0x219c0af85c90b96 0x7844078059111e 0xaac70041e18452 0x116c54482f10fee)) (q (w 0x1274085817d1172 0x8a6727888b0a3e 0x28b2155c3170a95 0xc5c155883d01c2) (w 0x222c28f8229101e 0x212438288871c9e 0x216424e8c5f189e 0x219c02c888f03c2))) (q (q (w 0x222c1828dd880b3 0x17242e782e5066e 0x223c29c82910e16 0x223c284863700b2) (w 0x5dc6c441e180b2 0x255c1fb8de90453 0x38a444e86f3122a 0x78402c888f0a12)) (q (w 0x227444b41e18fee 0xcf414487be8557 0x5c40bd83f71b12 0x24540b4826112ae) (w 0x3f44a0889d0de6 0x20b42df8b2b16fa 0xf0c1df85390a6e 0x164447850908fa)))) (q (q (q (w 0x37e4407416983c2 0x1620f0c7f702d2 0x30fc3df428982ee 0xe9a161c17102f6) (w 0x37a46c7841f06b2 0x372c0f0895707ee 0x71444e86f3122a 0x38a45be895b01fe)) (q (w 0x20b43fb82c305e6 0x203c02c888f0a12 0x198c2cb41e182d2 0xc4c0cf82c68587) (w 0x74c3a587530e26 0x1bcc4ab82610b26 0x256c07f8101113a 0x20b42df82af16fa))) (q (q (w 0x79402c85091656 0x5a4407888f03c2 0x78603983a482d3 0x16b229bc14b1079) (w 0x36c633454b8ce2 0x219e1488cd68fbb 0x5dc2a4488f80b2 0x2a2620b84c5145b)) (q (w 0x221c380865d0dba 0x172c2e78695111e 0x203c0b4815f0b92 0x31ac02c488f80b2) (w 0x317e445831d187f 0xb6a661c7f7111e 0x2446f98d111c12 0x13142a48417016e))))) (q (q (q (q (w 0xa2419c83050dca 0x1efc178817b0102 0x1a54447842d0fee 0x203c0af85c90b9e) (w 0x223e4438c5f00b2 0x105c26282890a91 0x1a54380865d0dba 0x57c2e485cb0b9e)) (q (w 0x16cc0f14c5f80b2 0x6bc66ac217041a 0x344408281090eca 0xbc40af822f0102) (w 0x1d96212805882bf 0xcf20b0c4d902c1 0xc2c18d875d04fe 0x140c0b083b10672))) (q (q (w 0x57c3df87650a0e 0x317c4458dd30512 0x20b42df888f1986 0x57e407816900b2) (w 0x256a0b0c1010e29 0xb1c0b4c33703ce 0xc5461f427f855e 0x28a20afc15f0ecb)) (q (w 0x79c163488f83a2 0x35d4005873898bf 0x2e3e0368b8e8e73 0xd6c44385af10e5) (w 0x16941ba83a3131e 0x72c43e86a10b5a 0x1642e685cb0386 0x269a2e5c15f10b2)))) (q (q (q (w 0x16407b88490512 0x17364d380588513 0x1642e581eb19ad 0x1c447645cb8fee) (w 0x173419a81f300de 0x172c17782e9056e 0x57c3fb8c3f105a 0x5bc2628c468b97)) (q (w 0x57c42c85cb1092 0x8022e5c80f00b2 0xd6c5508e05098a 0x173c1b983011092) (w 0x216402c85c90772 0xb6c0d7887302be 0x30fc182828918e6 0x80640785cb05e2))) (q (q (w 0x66c1ad87b312dd 0x8063b282008513 0x150a1dcc35d08cd 0xd6c46c45c989ae) (w 0x16422e8dfc8b97 0x315c44545cd901e 0x31aa2e6c0590b9a 0x173402c85cf860a)) (q (w 0x1d960bc8cbe8b9b 0x1ece64f866d12d9 0x38322e6c0590b9a 0x126c24784910d42) (w 0x1fdc2e6884908a6 0x804280815f10b2 0x1fde34885848b9b 0x37cc233804b1b5d)))))) (q (q (q (q (q (w 0x16441685bf01b6 0x10a468887be8b7f 0x5dc2e685490b7e 0x203a2dfc05909ae) (w 0x16602c85bf0f66 0x37d21dfc3bf0729 0x22dc35083bf0666 0x114c24d848f0922)) (q (w 0x8cc11780591092 0x14040af88590786 0x57c42c810b0402 0xcf40a7833680b3) (w 0xfec1f8864682bf 0x8be01881f48403 0x8ce19e8149066d 0x40438e43bf8522))) (q (q (w 0x16fe38189488787 0x17361b08b2d08c1 0x236a254c4a90cdd 0x1a744a247bf87ee) (w 0x20b61ad8464901f 0x149c6424849888e 0x143c6d98b5690b3 0x2db243ec75710e7)) (q (w 0x2d442a44887899a 0x23662f086c89117 0x7c2476c9e11111 0x1aa4364496d80ae) (w 0x16462c8866e92df 0x15224d3c6411109 0xd541d84b2d8792 0x14346c085c316db)))) (q (q (q (w 0x111c24483f518c2 0x7c46aa81f2987f 0x32fe68c86fa98c3 0xcf2661c2950c91) (w 0x743d34d1996e2 0xb32690c0130032 0x23626aac3130342 0xcc44d648d98636)) (q (w 0x1c726c6c69d0c5a 0xddc26783b101fe 0x22640028055079e 0x36be1ae8447090a) (w 0x1c0c6dac6b317f9 0x205440488111b7b 0x7ba6e5c8071026 0xc2c4b74dd38352))) (q (q (w 0x376e01881f09bb3 0x37961ae83771b39 0x111c2318daf08c9 0x2ace1488ab29b5f) (w 0x22143828db511d9 0x1314594888d1566 0x2194438844708c6 0x8ba424c8491b5e)) (q (w 0x135c424422f8052 0x2d32424c44708c6 0x23b63718b270ba2 0x2cfa593c0e51c1d) (w 0xb40fa4b3f804a 0x5f442c4daf804a 0x21ac3e1889110b3 0x171c2e2866e9b6b))))) (q (q (q (q (w 0x37be64888489bd3 0x37ce1f783f70c81 0xba26facb710465 0x7bc0c982e3055a) (w 0x65418982cc9bf7 0x162c2b68a7c9bfb 0x380630786f29bff 0x60e15781950305)) (q (w 0x60a0cac5fb0b15 0x24403541838336 0x187c2b68cba9c13 0x1dd40c44e0d8b5e) (w 0x390e1bb837d1c1f 0x1d5a726c1890cdd 0x17aa727c28704fa 0x33fc3d74e5187a6))) (q (q (w 0x2b361428acc9cbf 0xf3c6f281890951 0x237423184650336 0xdf422382af1bd2) (w 0x1a4436d858a9cc7 0x3a40cc88dc9ccb 0x399c38d8e629ccf 0x2db65b684609cc7)) (q (w 0x3fc00280e71cc5 0x149c53c4e638202 0x21e43eb887510de 0x314c4a64e6980b2) (w 0x37fc732867d0322 0x1643488a2f0bda 0x39ae2b68e649bff 0xb9c2308de9164d)))) (q (q (q (w 0x39b60fa81ef0732 0xd6c4c18b55164d 0xb9c13187569cdf 0x8fc19b4263856a) (w 0x1c6c3a38e6d0352 0x1abc6f24e6d800a 0xb9c6f4866f16e2 0x11841cc835518c2)) (q (w 0x62473687471bde 0xddc002871b06fa 0x4042428e631092 0x1abe223889901fe) (w 0x37be22383771cdd 0x1aba731c6670d8d 0x40407f80051bde 0x226422384851092))) (q (q (w 0x21a2357c84901ca 0x782424c7030e02 0x32142b087c3082e 0x239c52041e18e0a) (w 0x239e2f688f3060a 0x3792642c04d0749 0x2b62736c35506fe 0x1444b64e6f8d6a)) (q (w 0x14c02681f092db 0x31924b6c96d0912 0x3fc0644c65807e 0xc340a381830193) (w 0xb2467c8de91cce 0x23742238463055e 0x39ce07f84889ce3 0x39c273ac6910b11)))))))))) (q (q (q (q (q (w 0x3732738c00501ce 0x373634e856d0c3e 0x39de1bf806f0745 0x258a73cc1cb0b35) (w 0x29046d486b70316 0x125434886e30dba 0x20424b1c0591012 0x20aa73dc8070e0e)) (q (w 0x181c7264e7d851e 0x32142444e7f8dd6 0x1222642c3f507e2 0xdfc0378c6100a6) (w 0x32143ba87471d03 0x2d6c6904e838002 0x372c40884e909e2 0x16440388150e06))) (q (q (w 0x3a1e34185829d0b 0x28b2744c0df164d 0x135c2304e8b8792 0x1b7420b87249d1b) (w 0x1acc38182910ac2 0x1a4440388151b96 0xa440af47259012 0x39f43d78c871022)) (q (w 0x201c262850102fa 0x34b26e5c44708c6 0x2534747c69d0c5a 0x39a45fe87df10fe) (w 0x1acc37086dd04ae 0x21a2748c0590d2a 0x2124748886117fa 0x16bc2c14e918d66)))) (q (q (q (w 0x15b474ac5ed1d27 0x3a4443c88831126 0xa441004e978d2a 0xfd41fd8e791d2e) (w 0x36f44424e998a02 0x351443888651566 0x2dc26dece991a8e 0xa40fa829110e6)) (q (w 0xec43ce871d0062 0x21ce2878e830eea 0x36f47148ab915ea 0x2ae40514dbd86a6) (w 0xc401481f08147 0xec274dcd4d0e3a 0x36f46e540a38146 0x11941e784c50956))) (q (q (w 0x36f6002844708c6 0xfec0f08c431121 0x22546a283f507e2 0x21ac0be88890a02) (w 0x78428780a283c3 0xf3c6de88891d06 0x118c23284ab098a 0x2042051c005088e)) (q (w 0x202440a880b1b9a 0x372e01283a69b7b 0x3a1274ecdcd1121 0x205453e869d077e) (w 0xb9c7264e9f8146 0x1b43a08c610396 0x404095870f0e36 0x12b474f848901fa))))) (w 0xbc06d8005088e 0x28c403817d01be 0x1c9b 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,128108541542441),(4,9076798003793396162710),(5,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(26,62871669684270893737582734),(27,846777897163235461),(30,7584096273),(36,10133848102),(44,235),(45,999917878961578119),(81,2515266407878389152609444307476500),(86,67103352923392055109140628),(100,3210102791484442050579),(102,7969952807730374058131),(106,12081062043),(125,116560313360519),(170,1108005919353659542),(175,761904),(176,14647106643978392584196),(180,32988905938981),(183,120960709206197),(193,2150098843603642659086558461739012),(194,144296340689158281091032394228289358675972),(195,70126147096801536703266948),(196,222108194734179),(202,76473561133181838197891236),(210,10773132750418941878276),(211,10773348923201055662084),(212,10773348927599370608644),(221,810742502202318980),(222,633901773084911518939671339176),(223,1026919682362613892),(224,1026919682631049348),(227,2150190453584585897409895756611588),(233,10847144907794660253702),(238,95668787273862),(239,126455515512999),(240,41875144309336023506489827173067145257),(241,126455515504774),(251,90713736257586),(254,18777597050402363529304283675741339692),(256,62128782958640),(258,9076770979996205637767),(259,69827377856572),(260,572013784035156009),(272,101716906287239),(276,6510329933),(279,37936372719621),(281,393237),(305,980481760485000033621063688206),(308,68009752131199995640807559),(313,9445872495206566863053),(319,4026966057),(324,454910295165706260),(339,572019281593294880),(341,69825901346903),(350,77078097897519442973646995),(351,102266662445202),(353,67627347927078),(357,454892702778335252),(360,55531914371117),(365,846777897163456660),(370,8523849822),(379,53881573187643),(384,118211795779765),(385,9445881518899099820187),(392,8389361723),(416,80273342496835),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,124804368744580),(435,11953940565911115702276),(440,116561924366468),(441,125358017388676),(449,56631426146311),(450,463926292795170823),(451,12027736550504854511622),(456,126458200178887),(457,117661570228358),(458,126457663250566),(469,68726725247029),(470,434224),(472,15053020595190753755202),(474,923326993851793540),(476,50583239294981),(477,932334193106534532),(479,7583637525),(480,986377388634980484),(481,15089828501747421822980),(482,119860593524899),(496,1153060606586691772),(510,69826572378191),(511,55531914567716),(515,10000244789),(530,53332622442513),(534,9335178535351878426641),(552,14757800630218742456338),(564,609136020754362200886062203014),(567,604181540181999570305777287332),(569,990910679573102740),(573,77380587570808037050065044),(583,999917878962077846),(586,8744567407048492089396),(596,441403896880578610),(597,52232909922324),(600,4685896383670841393178),(606,69827377897575),(607,14161494171),(608,139105066508434),(636,138553499295956),(639,88859811269304740122779671),(650,12913288357382778961998),(667,51131317657633),(677,9039976579837755703462),(693,756685010740740136),(696,37782953708079925550268453),(703,604185167070210948325298184340),(707,1062977070777794724),(710,3355828265),(712,4501505510174120886311),(719,131407277514886),(720,6912548886),(723,1071984270166769830),(725,125906229469331),(735,9408979023552627589310),(740,53332622876752),(741,55531042136100),(742,454917444139106381),(743,1548385),(753,13429788193594314358860),(754,13429788193594314358828),(755,13429734148748914294828),(756,13429788193594314162220),(757,13429788191944442740780),(767,1080994217999302828),(768,1135039063399170220),(769,77078319244940828349309135),(779,13503584177088541540398),(780,13503521126143398363182),(781,13503584177088541343790),(782,13503584176538181550126),(793,1080995317645164718),(794,1144046262788145326),(815,77380661380308926557970608),(828,8389042224),(855,51682885673001),(856,15053110685878018850874),(862,74357940935341591244529842),(881,1153060608667254972),(883,9408812373322977894598),(893,1153061708313116862),(894,1135032458745126981),(903,1751936540138848260),(904,53332018872340),(905,1769950938648330244),(906,1787965337157812228),(907,1026919676791791668),(908,1751958533056086060),(909,1823994134176776196),(910,1842008532686258180),(911,7748447747163028619411),(914,344402645863448576019600336127308790661161),(915,3318029),(916,3350797),(920,68010194893611054587854996),(921,3186967),(923,3252503),(924,3173137245742448033796),(925,3350807),(927,3350811),(929,3219749),(930,3252517),(932,3350821),(934,3252519),(935,252559716987521837668862312452),(936,3350823),(937,1769972931565568044),(938,14352044320389790793794),(939,1783483730447679532),(940,14499618272979467206722),(941,1819512527466643500),(942,1842030525603495980),(946,6509895697),(948,3252549),(949,2990405),(953,14794766178158820032578),(954,14942340130748496445506),(955,14610298737421724516418),(956,224307217989731),(957,9002997515050206584980),(958,3318097),(959,2271892347914856037619194541916176),(960,3318111),(961,80273342496875),(963,1026900988382969956),(964,954843394345042004),(965,1134987379439861884),(966,1143994578694602878),(973,1080944183911415920),(976,963850593599782998),(977,1035908187637710950),(978,1008886589873487968),(979,810728206269186100),(980,9445872477612233072813),(981,9445872508950864920789),(984,626473226745130336672335659056),(985,6510256181),(991,572025878461669447),(997,8523849825),(999,567041827846159105529970335794),(1006,9999654962),(1012,454900949786730537),(1019,9335115478367811158180),(1024,2150098844208105591415719610859524),(1031,9445881522748464619742),(1036,3557163040),(1038,76171218997790647896055956),(1040,77380144857964065217847501),(1042,9408893443614701092999),(1044,77380587633871627382128813),(1045,393233),(1046,55531042127892),(1047,633901773896676373164203933900),(1048,633901773527669425848832401556),(1050,76171329484600306176508052),(1052,1148555906038276244),(1054,4026966036),(1060,1157565308946219104),(1068,1148550411231920273),(1075,7584096297),(1081,95042366051626082443347739814824574438167411805200402),(1086,539068083959717036300030579836313512820780),(1091,68725584339004),(1093,3726679202636424126496),(1095,6912925703),(1099,56631157776466),(1100,51682885672982),(1101,563009333223923780),(1102,8523595859),(1103,633901771609009859601386586180),(1104,56629546762262),(1105,53330340872209),(1106,1071984270166614182),(1107,69827176570983),(1108,1153061708313116883),(1109,8523368657784919343254),(1110,1007638),(1111,51682885394454),(1112,434198),(1113,9445881522748330311893),(1114,50583374045204),(1115,9408839395470833500310),(1116,140202229817554),(1117,69827377725500),(1118,116558367064148),(1119,8744711522236567945300),(1120,9445872512251077689564),(1121,1013428675763421320),(1122,60480052568134),(1123,990910679573217461),(1124,5192841602931646757680385245216808),(1125,12950091770787864870978),(1126,977373484559269928),(1127,9408979022454189686972),(1128,1013428673481703560),(1129,9408979012007419617453),(1130,925713),(1131,65288635762665729982890036),(1132,68727664844845),(1133,69827377872990),(1134,3557064724),(1135,9076811512942943682710),(1136,9335137994716412084412),(1137,8523849838),(1138,9445881522748867313852),(1139,633901773564567414845756317716),(1140,9408979022453115945148),(1141,9113790554088039424148),(1142,633901772789619494721535385668),(1143,5132068673494926788620288161873952),(1144,1148536666665304214),(1145,9445872508951536042172),(1146,3579051173861910544396),(1147,139104663273524),(1148,1143996227424780340),(1149,1080945831702069300),(1150,262470492037476332793191841836),(1151,9002970478057333629075),(1152,69825297309766),(1153,68727664943149),(1154,55529901023268),(1155,963872030854643752),(1156,1053947328648847525),(1157,9445872508950931939516),(1158,56631627382820),(1159,1044936279962443912),(1160,1153060607593250925),(1161,1013428677844189334),(1162,8523620443),(1163,9335052421375286984858),(1164,46733808001044),(1165,1153061707440652496),(1166,69826572509278),(1167,633896030576569881606447734944),(1168,1220661),(1169,572019281996062790),(1170,69825498636310),(1171,10134519894),(1172,68727664771125),(1173,69827377766453),(1174,563012082607030332),(1175,10805018672),(1176,9003042551046480740485),(1177,68723033915428),(1178,45633759518740),(1179,13540387581146570522690),(1180,2271904730338006202848682145497134),(1181,90712930852902),(1182,13221101638),(1183,8523595827),(1184,8523595814),(1185,122060287959238),(1186,9445881522749001547998),(1187,262468981064678267941168398340),(1188,9445881522749001416894),(1189,5111771407403575510474127448834244),(1190,9335106447525834768546),(1191,636377652609971868687901425812),(1192,8389607516),(1193,4026966052),(1194,4612194984565687156772),(1195,572010484829143110),(1196,9335097462319832735908),(1197,434214),(1198,9371945884229978734734),(1199,486444290798026772),(1200,486444291267928132),(1201,5192923322692858044147204203774004),(1202,9003074085041039228997),(1203,454892702644117542),(1204,69827377856604),(1205,76473634987712128990462130),(1206,391858250309730311),(1207,68726724984891),(1208,47834460708872),(1209,62128917282848),(1210,633898146676441616215547707565),(1211,9445818464106941382829),(1212,1148555905367113890),(1213,7584202769),(1214,1148557009375502556),(1215,77380144857964063807209504),(1216,4686036011753440510001),(1217,55531511914578),(1218,114905475416096),(1219,130300517498972),(1220,563017029805252677),(1221,2292182188181463838263381710028846),(1222,8634116660276118233255),(1223,62128917102600),(1224,53332488224785),(1225,68725651185684),(1226,62128917102660),(1227,7382818854),(1228,563009333827764284),(1229,68725651431484),(1230,563000536661000252),(1231,55531042111558),(1232,9002839869819446468756),(1233,9335097462319832473764),(1234,436895898602676292),(1235,1080924390957080656),(1236,1148553160883396798),(1237,122602056810528),(1238,9445881522749001547966),(1239,9002984002601855197205),(1240,55528894382125),(1241,47833453740054),(1242,8560320698775009263749),(1243,47833453846550),(1244,563017031214735452),(1245,68725651243059),(1246,563000534983155732),(1247,8449599696438547349637),(1248,9371909852130196578344),(1249,1148553160883421371),(1250,7674566190327676371077),(1251,8892267485169968095374),(1252,13503584177088541343783),(1253,9194569798),(1254,9076811516241478590614),(1255,563017031214342189),(1256,311992929939422362203222278210),(1257,9335065929974743187652),(1258,32988100558865),(1259,67626274054214),(1260,990910679572062229),(1261,9002984003701568995476),(1262,1318972),(1263,59380406312996),(1264,68725315903508),(1265,68725315903541),(1266,7674638247921580048417),(1267,959359089606967336),(1268,7674638264415596716168),(1269,572024230469492830),(1270,68725181661204),(1271,8389492828),(1272,74357239914028594649227462),(1273,55531041751060),(1274,73752924596188818204934349),(1275,9445881521099733999806),(1276,9003074083391569952837),(1277,60480052568111),(1278,69827377668156),(1279,73752887558569537844977832),(1280,846777897162416149),(1281,5192920848324896149784143857320140),(1282,1144046262788087982),(1283,314470321470415540720478142508),(1284,56631157776422),(1285,73752444818694071368548485),(1286,69826572509254),(1287,9445872513900344090685),(1288,77380144799411771631329440),(1289,9445746394417134698656),(1290,77380144799408473029337248),(1291,563017031214735420),(1292,9076870067985174544455),(1293,563012082606833700),(1294,972878685320429701),(1295,62126970511368),(1296,62126970707985),(1297,68727060865041),(1298,56631627538470),(1299,131398552535110),(1300,56630687612935),(1301,34564065937773841473789417406864605316),(1302,6510313552),(1303,9445872513900143747260),(1304,8117540287059636330629),(1305,8855473099851636269140),(1306,56630687973398),(1307,9076843046387410083975),(1308,972894631594852533),(1309,1022420481855627428),(1310,1022418282630906004),(1311,8781690634858913120422),(1312,77380587570812985120686244),(1313,130303671771268),(1314,9408911461862038323366),(1315,9408852906269715513494),(1316,8892371100950437871782),(1317,8781690636508180562086),(1318,43985028849681),(1319,62129655119889),(1320,60480052453414),(1321,138551150108844),(1322,8449437547608159715461),(1323,968375085693042824),(1324,9408852906269715611798),(1325,572019282331623472),(1326,131951059410985),(1327,8523849813),(1328,8523849820),(1329,56631627399206),(1330,8389533737),(1331,9335151509363249086587),(1332,1080961229026295973),(1333,9445872497403912102053),(1334,9445872500154369015956),(1335,9445746396616224669791),(1336,9076870068535266418886),(1337,73752444949314401467441285),(1338,633902378211998707191070949538),(1339,138553900974141),(1340,633902378027499746207540281506),(1341,9261364533069014925476),(1342,1035926876180766772),(1343,633902378211967181993612247202),(1344,125355601207437),(1345,8855473082259450224692),(1346,1144039658134085701),(1347,7583563793),(1348,14832771169),(1349,66498890031610684440100996),(1350,631425893449098665299034153170),(1351,604181237950603191448507293794),(1352,454896551270432809),(1353,563012082606710825),(1354,16040059002),(1355,1130530513351917695),(1356,7047444454062500708488),(1357,9002857885867424759941),(1358,62128917086216),(1359,508960089911697440),(1360,56826302738913760392159300),(1361,633901773785977887723682726069),(1362,7674638256168252833801),(1363,572019281996062761),(1364,508967237811044429),(1365,60480052568105),(1366,626473226744986180251499757600),(1367,609139043659274608960014188710),(1368,62126433837088),(1369,7584178217),(1370,53332018855968),(1371,307042076661112988414421516332),(1372,712723),(1373,491537),(1374,53332421550148),(1375,69825498669088),(1376,633902378470248625024578281678),(1377,679958),(1378,8389304373),(1379,9445872510600199241915),(1380,7674777876553801015436),(1381,108313439215748),(1382,3020234784),(1383,604186376438680351033762660500),(1384,56631426072617),(1385,77380587633871627382005948),(1386,1007654),(1387,27490542338055),(1388,1144034165945630846),(1389,7584178256),(1390,508966137896763471),(1391,563012082741321813),(1392,1024032),(1393,16912310332),(1394,572025879736918076),(1395,8389484636),(1396,4169455106350230503456),(1397,67076786634811),(1398,972895730905170070),(1399,9408965508355497582782),(1400,69827176046639),(1401,6174711875),(1402,1040491),(1403,307042983687519092713074475052),(1404,37480722203630075017445425),(1405,307042983687532610109160570929),(1406,90712461066248),(1407,8523227183),(1408,27491079364645),(1409,307042983687456031321362907180),(1410,9408979023553701462238),(1411,9408979023553701404894),(1412,7181475876),(1413,9408979020803647135934),(1414,110621398472192530305212462),(1415,6912786470),(1416,3288719382),(1417,68725651152941),(1418,68726255427661),(1419,56631425687559),(1420,59380540940324),(1421,56631426277455),(1422,1135029716073300092),(1423,77380661380308928101482672),(1424,59380540940356),(1425,119687567288490562035482690),(1426,55531578957860),(1427,262471398990104467993778077702),(1428,8523702366),(1429,8523595835),(1430,436899746557763616),(1431,134702322122836),(1432,1548320),(1433,483360),(1434,4685909891720273322016),(1435,68726255132717),(1436,53331616120840),(1437,8634058124478226407589),(1438,53330877489160),(1439,22542538678277),(1440,1026940575633997924),(1441,77078319285472674971369662),(1442,74357129229057801099329671),(1443,972895727079120967),(1444,972895730300346391),(1445,8389533713),(1446,90716957876292),(1447,9076798002144061317270),(1448,55531042119757),(1449,9408947493956987895931),(1450,7181475908),(1451,8523726907),(1452,623995532539951399431013286036),(1453,77380661434359820882550991),(1454,631425893486019173394882666658),(1455,8892262985418631422092),(1456,1148557009039925461),(1457,9408979020803512697013),(1458,68725181653069),(1459,2271899778577775274351287710793772),(1460,15053047628335000698926),(1461,9445818460806795624557),(1462,1010191111985696372254583668802),(1463,8389091360),(1464,1819512527466668073),(1465,1148557009375109293),(1466,981902380337037398),(1467,2576128491365168170659189658861612),(1468,50583642480708),(1469,9335151509363249086651),(1470,8523595798),(1471,55530034888709),(1472,56631627472937),(1473,67103352950408151892246566),(1474,73752887684684622807072900),(1475,1026939476591943827),(1476,138553499295951),(1477,9445872508951535780027),(1478,5192923331761462141452026243301538),(1479,13221568582),(1480,73752444949314401466892296),(1481,68725987065888),(1482,8634103167071704154309),(1483,633902378211985201893505482950),(1484,8389607521),(1485,122408425186410819356295234),(1486,119688342092277903713206338),(1487,1004420928631717972),(1488,1135039063399170237),(1489,563012082606932016),(1490,1080987069898653895),(1491,1098981675520925859),(1492,9261364504478491115668),(1493,9076798001593969074199),(1494,74357461274957479163379847),(1495,6789217039383924539477),(1496,4612194980717128228932),(1497,1080983771162443888),(1498,9076770979996205965510),(1499,42041825443638678169279933591151755396),(1500,74357498236005667501834374),(1501,73752444949314404689027219),(1502,56628070391844),(1503,633902378359595187678180262094),(1504,999917878962077734),(1505,968389929234120836),(1506,52292129844532700460974216),(1507,9445881522748665798861),(1508,8892267488468502978700),(1509,9445881521099734130863),(1510,53331616104480),(1511,15089670863666976956420),(1512,311992929939422362203423604802),(1513,68726255534157),(1514,9076798003793396162695),(1515,14647174186978827886598),(1516,130307430326404),(1517,463924644199129120),(1518,8560081976655523119113),(1519,6912622639),(1520,56628204453895),(1521,56631426162767),(1522,13355319364),(1523,14462814868921438027822),(1524,959367887847833764),(1525,1148538315999994054),(1526,88255311515560969450618884),(1527,68727664902197),(1528,6510329941),(1529,515044718053547161498277707908),(1530,68010157747887788702957702),(1531,14966317178),(1532,76473782561672966145056988),(1533,9335065929974743072916),(1534,9445872513900143747292),(1535,563012082606833724),(1536,563012082606972988),(1537,55531042029576),(1538,135255031472338),(1539,1044961020786016365),(1540,8892375604549394137252),(1541,563012082606833717),(1542,130298906689604),(1543,62128917299232),(1544,7969822201690503389317),(1545,118759605018759),(1546,62129319985231),(1547,108308808261712),(1548,972878685320413319),(1549,604184865318294815096062640276),(1550,9003002020299101733012),(1551,68725987065936),(1552,7859159753297432559764),(1553,73753367372096930460377261),(1554,6936804533558808641621),(1555,9003074085041173471396),(1556,50781046356990708696547462),(1557,572019281391935567),(1558,307042983687519092713074475045),(1559,67103426624814250410000526),(1560,9445872506202488479932),(1561,55531511914516),(1562,436899747497435168),(1563,68725651120160),(1564,9003002018649834406021),(1565,68725986992195),(1566,972885833756622981),(1567,123315119501576697106964502),(1568,67076786634805),(1569,62129789599785),(1570,1153045214564942040),(1571,6510329948),(1572,9445881516150320775343),(1573,77380661294717441678770326),(1574,1450044),(1575,17114521813),(1576,55528894308372),(1577,1148557009711145135),(1578,972895727750643848),(1579,1024097),(1580,1013430876733325493),(1581,9408852908469007302810),(1582,8389042196),(1583,2213848007116476194855),(1584,88255274414892394825711620),(1585,9445746396616225054880),(1586,98967322140813),(1587,3557179412),(1588,434196),(1589,794684),(1590,794677),(1591,9335178535360133824544),(1592,1319037),(1593,1031427680908943508),(1594,9445881507354093682848),(1595,8389042208),(1596,8523849781),(1597,9445881521099398504670),(1598,981901280825409620),(1599,8302034753247283642513),(1600,1130525566757953671),(1601,69825498636355),(1602,427889798859579399),(1603,76473450434700800018350225),(1604,9194487876),(1605,99515802632276),(1606,69823657410009289765077124),(1607,14026326084),(1608,761877),(1609,8449455565305607004329),(1610,1139534415213011140),(1611,77380144857966262831538351),(1612,9003056070092773687460),(1613,5192923329947630627136762545610900),(1614,1148550411231887568),(1615,5704687666),(1616,696373),(1617,1153061708313141438),(1618,1153061708514320574),(1619,1062977070777794597),(1620,9335065929974743187604),(1621,8892371076208741654664),(1622,77379554490087314904318097),(1623,9076770979996205965462),(1624,9408839372927153651854),(1625,828755250236260497),(1626,9002984002601856114836),(1627,72846488539946319787458735),(1628,47834460635158),(1629,9408911461862038323398),(1630,72845455238512378637287560),(1631,77380661294717437517594704),(1632,71939646596776409689276550),(1633,62129655382033),(1634,8302007727800557535380),(1635,9076798002144061571207),(1636,999917878962151559),(1637,73752924434039987816964244),(1638,76473561187228334476247204),(1639,69823768117495883099472034),(1640,69827377766487),(1641,81917643235378),(1642,596742716017293198644078510214),(1643,794672),(1644,170161456337575601869779096912309474443270),(1645,4026925073),(1646,1139534415481462938),(1647,1153061706366836926),(1648,77380144848956864486310063),(1649,604186074354943536044875022504),(1650,15089819494550180372486),(1651,563003285440069692),(1652,959366236768223379),(1653,67103426629303556386209934),(1654,5192923331761572821935160869372066),(1655,67707742059747068282585236),(1656,418881499220639797),(1657,1080990362929848399),(1658,563000534513369133),(1659,131957436235919),(1660,47834259144711),(1661,7859141737249454235781),(1662,8389402718),(1663,8892344050210917433480),(1664,8389607532),(1665,1139534415213011125),(1666,9002961468658854166676),(1667,9335097462319832539309),(1668,1148557009375518910),(1669,59928753053766),(1670,130306356584580),(1671,68725986557969),(1672,815244451354149009),(1673,68727060832350),(1674,2555860942180513008015369606545454),(1675,609136625549358436973200851078),(1676,1819512527466602528),(1677,3557179428),(1678,7674633757517434462344),(1679,114905475432480),(1680,8634058124478226268212),(1681,9445818456959444779153),(1682,9194569796),(1683,9999654948),(1684,6912647209),(1685,454892702778163205),(1686,9408979023553500029150),(1687,56628204609558),(1688,8191327264454791561351),(1689,14026326024),(1690,121510263562405),(1691,4094124070),(1692,56628137549862),(1693,60480052543575),(1694,60480052568151),(1695,9445872508950931742893),(1696,9445881516150522306705),(1697,1144032512986611838),(1698,311992929976338370547801489474),(1699,76771438557433324471173196),(1700,121502545084448),(1701,62129185644621),(1702,5838782483),(1703,563017029335531597),(1704,13503584176538181550119),(1705,554661822953434477520529571988),(1706,55528894341140),(1707,7969961814929628725395),(1708,53332488618001),(1709,6510313489),(1710,8389402641),(1711,1080943081916432416),(1712,77078245480481981489201327),(1713,828750302299619463),(1714,123155436830816),(1715,110016824881920224040419396),(1716,563003286044188752),(1717,9408852905719624155286),(1718,62127776063527),(1719,9335065929974877429893),(1720,2515298598550835422096582739853378),(1721,68727664771117),(1722,152837888032786),(1723,62129655357488),(1724,69823657410009289765052548),(1725,1548336),(1726,69826371084375),(1727,8302034716959037333646),(1728,8523726870),(1729,2576128491667288936085707345477676),(1730,8634089656273022886021),(1731,1022438075987951764),(1732,53332622811168),(1733,1652857348336697348),(1734,1153061709319823535),(1735,172882053839365383047538598449724981919748),(1736,6789194545579406164113),(1737,1134986279256858705),(1738,1193490186344906756),(1739,2028404386586195586886435954900998),(1740,62129789739056),(1741,1008926177124515936),(1742,262470492037476332790507159556),(1743,53332153065540),(1744,56631627538473),(1745,549710667369995814319500083332),(1746,51682885648463),(1747,69824827506767),(1748,12685050031),(1749,69826572509271),(1750,8560329705974398263431),(1751,26391030702085),(1752,119687567288493311217205314),(1753,13503521126143398363185),(1754,77078319150305854760943632),(1755,8744770122914773704864),(1756,2150158272886700103058918511525892),(1757,8117526774614708363397),(1758,54407786769205916978675764),(1759,9003074083391570214949),(1760,9076870067985174806567),(1761,9076870068535266394151),(1762,563003286044237904),(1763,117661570228361),(1764,13356277840),(1765,43985028685829),(1766,1148550411634647206),(1767,135256373731543),(1768,9076870068535266394247),(1769,722987208006830026910370938884),(1770,609138438938087858917432672390),(1771,1112492474403037317),(1772,8389492795),(1773,310770916827136005),(1774,61029808365618),(1775,56628070391816),(1776,2150158273491163044391430826115076),(1777,7584096350),(1778,17614096576441723279861470218716069894),(1779,20771479616327491572077834781940203566),(1780,7181320242),(1781,9445881521099197178046),(1782,11073396786),(1783,250090185208489718103633182726),(1784,51682885648403),(1785,62129655373895),(1786,1819512527466602517),(1787,972878685320413331),(1788,7583735849),(1789,73751411787496994084560934),(1790,29140078370836),(1791,2854842515468085685204500072257362064537346100),(1792,69826572435503),(1793,1450109),(1794,6789217039383924580437),(1795,9371945897974813687943),(1796,7305658333200229924999),(1797,13355507753),(1798,1148550411634647238),(1799,262474119626695511910847709250),(1800,6510051376),(1801,483366),(1802,10773132750418941878293),(1803,1842030525804879918),(1804,68726255476821),(1805,68723033800724),(1806,8707908163813708046500),(1807,14832099453),(1808,6912786473),(1809,2535563670948496279326199804018734),(1810,3173137246292539392004),(1811,56631157776425),(1812,6912925737),(1813,1319612968828518444),(1814,68726725238869),(1815,1112492474403037348),(1816,14966317094),(1817,1643872141999194156),(1818,17614360274996717775038350706438455300),(1819,55528357437448),(1820,454917444138770437),(1821,454917444944371744),(1822,572025879736983633),(1823,2150098843603384418182525842767876),(1824,7583793193),(1825,262473515126851682402793218114),(1826,68726725271643),(1827,68726724976693),(1828,2292174755704786923710474099212332),(1829,119688342123810798424244268),(1830,189333885369363736581738509929876945588920767427805225),(1831,14610330271413866733609),(1832,13429788191944442880044),(1833,436895898468458528),(1834,2292174755704676234238832587186220),(1835,53331683287072),(1836,62128917159968),(1837,262474118076930293647676858374),(1838,262474117818675876615743135750),(1839,596755107654527193536763691024),(1840,6375989316),(1841,68726725247027),(1842,76473007717346079250292900),(1843,46732801286149),(1844,633894217187642256193265385572),(1845,76473081517833172970610852),(1846,262470492369558261266127536146),(1847,9372085538152712339582),(1848,47834460495913),(1849,47834259308563),(1850,9335097462319832662180),(1851,47833319546887),(1852,60480052314153),(1853,9482765963555997745204),(1854,335889),(1855,1000293939306824141793743487026),(1856,722987209298255238855416406020),(1857,144296340851476987808024374819925910691847),(1858,5132058750629512045026725770035252),(1859,9261364533069216522436),(1860,32039965697034236815646726),(1861,53332488593477),(1862,53332018872388),(1863,9408979015306290380975),(1864,42374274364985792362502625176234786912),(1865,73753367390112428683182276),(1866,76473561187227784720433348),(1867,42041338606382836480434322171730100320),(1868,42041297982137971790312715727739150377),(1869,123615875099849319499743238),(1870,77078319199903178646585456)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a063a18e810e25 0x3a043c28e4d0a25 0x14051802f01be 0xfb46904e4d888e) (w 0x1c9427884e91c9a 0x164403817d0a02 0x38a41aa88729a43 0x111c690850d1572)) (q (w 0x1abc179880d000a 0x16bc40848739ce2 0x70c30283bf0b4e 0xdd424182ef1b02) (w 0x3f4644812a9a43 0x38a44058d210912 0x21cc23084c50e4a 0x201c40482f302fa))) (q (q (w 0x28c06d8501088e 0x1922392c6af1ce2 0x28d474888738522 0x1a5436e85d1072e) (w 0x39ac43f4c898d66 0x39a40c98dff05c6 0x1d6c1df81f5046e 0xab415a81c516e2)) (q (w 0x1de43a0866f18c2 0x1438e870f0e36 0xbc1a9869501b6 0x322406f87030d66) (w 0x111c51a837f0e06 0x17446df4c898732 0x3486148864903ea 0x15b46908e951125)))) (q (q (q (w 0x29e26dfc88310f2 0x21244348dff96e6 0x1f54431856d1a42 0xe646df8c8910c2) (w 0x111c2418397146a 0xebc1a986950a02 0x3a42644c059095a 0x2f2c53f4dbf877e)) (q (w 0x19f40c8856d0b76 0x1b6c734858b0b0e 0x64c0d482e3046e 0xb9c5b883bf03de) (w 0x36fc33782ad056a 0x36c3818e210ef2 0x1c6c38e83530d2a 0x1405e870f0e82))) (q (q (w 0x393602c86b3005e 0x17e45b8893b0b15 0x13dc2b682b505ce 0x1de46df88630cde) (w 0x117472688611c42 0xd4c34a86af0a02 0x2f4738871b0e3a 0x1422384890202)) (q (w 0xefc74b493b805e 0x37ec0c98e649b7f 0xad41738b7103de 0x1de46df856d0cde) (w 0x24ec43c8e211106 0x2f4080871d0e36 0x128c2568c890912 0x14040028447075e))))) (q (q (q (q (w 0x1a5406d8e710d5e 0x351249dc02f06a6 0x3a040608de906aa 0x111c49d85130f0a) (w 0xbc73886af000a 0xefc6ff8bb29277 0x4c00e83c50f46 0x1c0c27884e90032)) (q (w 0x5ec0964c8980b2 0x2b626dfc4a10f72 0x36fc27884e91912 0x3f44b8806d00e6) (w 0xfec74c84891cf2 0xd4c49d83ed07ea 0x1404223847d08ba 0x1abc73880a301b6))) (q (q (w 0x13846a2493b8e4a 0x351a644c4a51566 0x32242d08e9109c2 0x131428083f50906) (w 0x39474045a1894a 0x2f425285130f0a 0x1423085a10912 0xe7a6a3c0a3088e)) (q (w 0x11842d08d4707e2 0x39c400284471276 0x1c722d0c7250d5e 0x2ae461f82ef0392) (w 0x21f42e386ee8e4b 0x8cc13d82851b66 0x1c9408083bf0e2a 0x111c0178e810f2e)))) (q (q (q (w 0x38a455c850f000a 0x21f4648846090fb 0x373243ec0a3088e 0x1d044488c610386) (w 0xe5c1cc870f1a42 0x204c34c889506fe 0xe6643b856d06a6 0x224430283971885)) (q (w 0x35340e18dcd0b5a 0x21dc34e856d0732 0x22021ccc375112a 0x111c2418399146a) (w 0x64c2d785888733 0x2dc41df81ef1122 0x15b433782b505ce 0x1a6444488810ef2))) (q (q (w 0x38841dfc81310ee 0x1c6c3c28513095a 0x2f40808e810e3a 0x1422383990912) (w 0xbc1a9887d0b42 0xe663578e710146 0x187c1df86a30de9 0x1c7438d869d0e0a)) (q (w 0x310c05e88811122 0xfec64284891cf2 0xbc1cc83f507e2 0x1404002844706a6) (w 0x168444a886b0146 0x28e3578e7110fa 0xf2c6448a4d1b69 0x131425281e10752)))))) (q (q (q (q (q (w 0x168444a80a308c2 0x39c4002844710fa 0x15b474940a38d5e 0x1254408869103c3) (w 0x8d21ccc8091016 0x16448f423580b2 0x144e02c894a877f 0x24222d0c05914f1)) (q (w 0x1644a6477980b2 0x242602c8a7e90fb 0x62009c0590025 0x16400e401980b2) (w 0x209602c8824803b 0x2e3248fc05916b9 0x1645ca493b80b2 0x253602c8cec9297))) (q (q (w 0x2cea53cc0591b09 0x1644c64a7f80b2 0x79435f80a280b3 0x140c2838db8931b) (w 0x1401786af131a 0x40473684889677 0x140c00284471676 0x39e259dc6af131a)) (q (w 0x2e362e18b5d86fa 0x1c740bb8b2d0761 0x2cea596c02f000a 0x1a745834b3b9572) (w 0x2234559887b110a 0xbde17b8d18960f 0x2c1c2238b3b1d19 0x1abc280898d0a12)))) (q (q (q (w 0x62417b83389677 0x118c29e84d30eea 0x142238b071676 0x140c28485070a02) (w 0x31820c4c98d0d5e 0x1d042308549073a 0x2cfc38784d702ee 0x2e341d842f7800a)) (q (w 0x118c23284d31d36 0x72c6a68a2905ee 0x263428385030312 0x1473886af088e) (w 0xbde57388888313 0x1f624c6c2410351 0x1f5c3f187df1b9a 0x9f43244a29831a))) (q (q (w 0x1222583c6410c3a 0x1e2a59dc10106fe 0x1aa45754b8d820a 0x2c9c38e8b6c95d7) (w 0x2db600987a6964f 0x199c67c871b1be9 0x138c188831d0d96 0x1422380df01ca)) (q (w 0x2e542718ae6972b 0x3a0c59649e193c2 0x118c23083c901be 0x111c0bb84d70a92) (w 0x141c44480051ce2 0x278405186af0a06 0x32ea051c18903ca 0x35c474e41898c3e))))) (q (q (q (q (w 0x70c0e58d511102 0x1dd43ce889510ee 0x260c05149e19112 0x138c3664ae7888e) (w 0x30fe2238982972b 0x1192642c4d715cd 0xfc44cf4c899d12 0x13840028d4507ea)) (q (w 0x321457380a3094a 0x743c54ae78d5e 0x7400c87a2990b 0x37843924ced8026) (w 0x28c002836506c2 0x2ae4357850f0a1a 0x3244232436595ce 0xd96223836508c2))) (q (q (w 0xd94357c35b16a9 0xdd424440a38146 0x1c961578cf886cb 0x1a6460d4ae799ca) (w 0x2db260dc1b10b6a 0x1612672c01d0032 0x2052690c1ad0be2 0x742b54d4781ce)) (q (w 0x2f2c4844d518026 0x31261988c489b0b 0x1a0416f8db590fa 0x1a543598b731b0a) (w 0x36fe19882349b0b 0xf9c2ff8c531211 0x239437086810356 0x1acc63982df05b6)))) (q (q (q (w 0x33ac0b64c538d2a 0x23aa04ec109013a 0x111c57348eb8ce2 0x1c540808b1095cf) (w 0x1d6a675cab9067a 0x33ac6f0c311186e 0x1bf26ffc7fb1beb 0x37fc60d8ceb1bc2)) (q (w 0x3936017835301b6 0x2b9c6758de11025 0x111c230802f15e6 0xec43ba8ceb916a) (w 0x141c1e4853f1b62 0x111c2308af30a06 0x5dc6ff4de1945a 0x140c2838db10eea))) (q (q (w 0x2bcc1788e8b005e 0x33aa6ffc44708c2 0x36c41d8877502ee 0x22d46ff85030a0e) (w 0x33ae74580a315e6 0x37d472684271121 0xbc57980a30a92 0x5dc45a844708c2)) (q (w 0x140c2838db10eea 0x111c230835515e6 0x37d633382c695e7 0x1182579caf31bc1) (w 0x2bce579844719d6 0xce40b9807512e1 0x40418e870f0e42 0x4ac036897099d7))))))) (q (q (q (q (q (q (w 0x2f46754de182fa 0xbc05183f50912 0x33ae45a844708c2 0x33ac6a2831d110d) (w 0x3782579c00515e6 0x111c1fa848901fa 0xae412b832c99d7 0x1a6451e82e10b16)) (q (w 0x1fec37e81b118e6 0xd4c06d80a315e6 0x378645a844708c2 0x111c23083d113dd) (w 0x111c1aa84609bff 0x37fc5794de19bc2 0x32662d88c9895e7 0x378405182f10ff5))) (q (q (w 0x646424de195e6 0x8e419b4c858026 0x1d6a6ffc2c71b2e 0x204a189c3070626) (w 0x37842318af301ce 0x37d43654af3888e 0x39360bb89729bc3 0x39a62da85ed0b0d)) (q (w 0x2cb2735c7011b09 0x140c28380df1676 0x39c645a844708c2 0x344410082950f71) (w 0x36144344e8190d2 0x63c0c582e09d07 0x3a0e34a8e831d17 0x32f60c0843d1979)))) (q (q (q (w 0x21f434083311291 0x3a2c6398e8d85c2 0x17aa748c1b10d2a 0x181432086470516) (w 0x1fcc3c8869d1a5a 0xe5c1bf837d0e2a 0x33dc0b64e938d7e 0x8d434e832f0df6)) (q (w 0xcc46254e959212 0x3a542fd86de9897 0x1a540be8c4b10fa 0x3f474bc7030d66) (w 0x111c3fc8e930912 0x28c3f887c7000a 0x36d45174e9386aa 0x1acc38180df1d26))) (q (q (w 0x1f1c3fe87ef0fe2 0x3a4e01785010146 0x3a4451e86d70b15 0xbc434a81b118e6) (w 0x1a7451a886e9d23 0xcc462589f701fa 0x1c0c629887d02fa 0x3a2c3598e9110c2)) (q (w 0x272a4fbc69505e2 0x3f42b0812b082e 0x220c51a837d02fa 0x39942c585b10dae) (w 0x6c46398a3d0b12 0xbc44fb886d10f2 0x1a5428084471d26 0x118c230835301b6))))) (q (q (q (q (w 0x2bcc2238e71187e 0x1a741988d609397 0xec4573871693ef 0x118c230800506c2) (w 0x140c28384471396 0xd843d9880886c3 0x40451a43619396 0x37c4b98b2d0732)) (q (w 0xd4c35f844702ee 0x140c1b0856f0f66 0x118c2308af30a0e 0x1c5a1b0c4471396) (w 0x272c231846101ce 0x5f440347b3888e 0x160a573c9cb06c2 0x204424a867d0b6a))) (q (q (w 0x1a442b786bf1d0a 0x25c414a8074965b 0x32fa61fc0a30402 0x36a420b85d1129a) (w 0x1acc47485610dba 0xa0430e4cbf8e06 0x28d41cb86490c82 0x312c74a4d618912)) (q (w 0x17ec6b080fd1ce3 0x2422742c6370ba2 0x29f42f5869d046e 0x35863e484891ac2) (w 0x159c4058a271a59 0x161c73285b10cfa 0x3f42418e95049e 0x3a144728da91ac2)))) (q (q (q (w 0x1c843c7879d187e 0x1afc223870f0e36 0x28c3f2856f06a6 0x1f2465f86370e06) (w 0xd54513c5010d22 0x37c5738b2d1676 0x2bcc05187e5100e 0x11840178353000a)) (q (w 0xd8422389cb08c6 0x111c23180e70f66 0x272c22384631a8e 0x1c046da8b6286c3) (w 0x272e26b83608f67 0x161a573cd530fdd 0x16d42b082170ca2 0x32c443e46518e0a))) (q (q (w 0x1b943d2817b0122 0x174407680f30f72 0x8043208e81052a 0x1a544348cb901fa) (w 0x1f5443587b30d66 0xfd428080a30fde 0x21f2579c3fb07e2 0x234c7384b2d9896)) (q (w 0x1f1c3fd87b30e06 0x234c1788cea91a7 0x111c1fa848901fa 0x22425b1c0a30a02) (w 0x1c4c3918c3f0ca2 0x1ec37e835d0362 0xbc407f81010f16 0xfd424480fd11a6)))))) (q (q (q (q (q (w 0x3cc07680a30a02 0x2d8c06d846506a6 0x19143ef4651888e 0x243c106864f04f2) (w 0x49459685d1031a 0x1b842b0855f05b2 0x1acc34a87030dba 0x234c1788b630ca2)) (q (w 0x2bcc0be848901fa 0x35141fa83f107f6 0x28c22384e309c2 0xd8425284c50a02) (w 0x3262092c0051396 0x193e34c86458362 0x201a328c4e306c1 0x234e092836109ae))) (q (q (w 0x1384579c4a51a89 0x3fc5138962965b 0xd4c1ad871706ba 0x2cb41fa8e610912) (w 0x14e459d87ff09c2 0x1944409870302fa 0x4944698361098a 0xa8411a4125888e)) (q (w 0x15cc0d348d38536 0x1c3c35887410cde 0x51c18f80c90e3a 0xb242328031061a) (w 0x1407384e311ba 0x111c0928725055e 0x4961b084a50146 0x13844e5883b15e5)))) (q (q (q (w 0x224a0a3c12506c2 0x6c43908e69187e 0xd4c0148a850e1e 0x3fc08089711cc2) (w 0x111c0a383f50912 0x225441d80a30ffa 0x20520a3c1250ca2 0x49609281471942)) (q (w 0x33ba0a3c40b0de9 0x22d406d854502e2 0x3f429c847d08ba 0x189c32e430d9132) (w 0xf6c193887d11a6 0x1acc2f986dd0dbe 0x4945f8431f8d2a 0xf443538de486c3))) (q (q (w 0x2f418e86cd0d96 0x154002846308c2 0x15ce44c8447090a 0x1fc3dd85ab003d) (w 0x15ca328c07b0102 0x14d46cd457389c6 0x3a0c18f86b18a5a 0xc7e3ea884910d2)) (q (w 0x34440b887b9150e 0x3f423180db15ce 0x1fbc43582f11132 0x28c223847d08ba) (w 0x1c962d885888e43 0x260c3f885ed1d2d 0x5f4625887d11ca 0x1fec34a87030a4e))))) (q (q (q (q (w 0x1c1444847bb8f8e 0x1c9444048b58e06 0x1a640d8837d147a 0x39c2392c3530dfa) (w 0x149c0be8c530652 0xbc434a8e8b0e06 0x1c0c74585271b0a 0x1eec17887250d2a)) (q (w 0x118c230848501b6 0x111c390889901fa 0x4941b085730146 0x15b453e84848e43) (w 0x6b434885fb0b16 0x111c23083530e2e 0x242440980a30fca 0x5f46258a7d0d3a))) (q (q (w 0x226407e84850a4e 0x1f2440388130e06 0xd842b984470e42 0x39b46444361824a) (w 0x15ce267844706ee 0x226407f8101090a 0x494223800506c2 0x21a44248bfc86c3)) (q (w 0x39c1b047218d66 0x118c18a8cf08e4b 0x35423ddc44708ca 0x1c943dd49638032) (w 0x1354186436186c2 0x16ac6f78878861b 0x4ac03f807b0f1a 0x2f4242805502fa)))) (q (q (q (w 0xc3444c886d01fa 0xbc441d8125088e 0x36c05183610ffa 0xd4c3228a84861b) (w 0xc3444a869508c2 0x28c3fe837d1106 0xd840928447090a 0x40424283771d12)) (q (w 0x20ec09284471132 0x193c441430d86c2 0x12141a9837d150a 0x1ff4092844708ca) (w 0xc3618680a306c2 0x2252322c3611a8e 0x23744f181931cea 0x2a1444185b10ada))) (q (q (w 0x1914232835306fa 0x1ff41868815090a 0x28c223812506c2 0xc3606587a6824b) (w 0x2c9a1b0c07b1ac5 0x15f2322c0e501be 0x1ec10647258ba2 0x15cc23047bb83aa)) (q (w 0x1d2c3ac871306c6 0x164c130805703a6 0x111c2448d8105de 0x25c61ae8db88ae7) (w 0x111c4b8864508c9 0x11942108dca8c8b 0x1c4c3cf83630c32 0x74c3a587510eb2)))))))) (q (q (q (q (q (q (q (w 0x1aac1fb859304c2 0x1bc407f86f31282 0x111c24280550146 0x25c21b1c1251132) (w 0x1d4623283438686 0x143c28680a30ae5 0x15ce0928ab9000a 0x84a44cc60f0ddd)) (q (w 0x19124b8c1d90b62 0x142b981011572 0x496092850d0a1e 0x494242834506c5) (w 0x23543d74125888e 0x15ce12082c686c7 0x19163778db3066d 0x272e38384310ac1))) (q (q (w 0x190a4f1caf1066d 0x1a447434a278c1e 0x2b9e5fe85b50bda 0x21c2579c3cb073d) (w 0x34ec43d835b0c9e 0x4943fa85c50b86 0x332a593c3530146 0x2d54232887101b6)) (q (w 0x2cb434c8870965b 0x19bc1568b2716aa 0x28c3fa85c50b8e 0xbc4092880d088e) (w 0x49405187f5101a 0x111c2e38c408147 0x28e09280a30b8a 0x16a2092c17d025d)))) (q (q (q (w 0x6b44d144479a2e 0x2c9e31185a4835b 0x2cb6383843d0ac9 0x2fd24e5c5251395) (w 0xf341cf4b63827a 0x30fe3838bfc97eb 0x31062f685b50b09 0x8d2625c26702d9)) (q (w 0x21f46498a3b1346 0x268e109821704ca 0x230a629ce8d05b5 0x1e32644c07b0212) (w 0x1ec3c54c9380f6 0x34342c24c9980fe 0x32e626b89829963 0x1692629ce8b18a5))) (q (q (w 0x268a65fc6ef0c0a 0x34324d1c1b1121e 0x332e2c48585008a 0x33ae33e868105c2) (w 0xb6c15c81ab0469 0x73c2cb4cf185be 0x379a68bc60b1a1b 0x6043d74d478bb2)) (q (w 0x354e08287a69aa3 0x2422318c6310dfd 0x105c5f24a7594ea 0x1fc03d835097cb) (w 0x16ac2da89a31882 0x1a746964d618362 0x1645934d638c56 0x361634186b7046a))))) (q (q (q (q (w 0x36ce27484f119c9 0x1d3a513c281144d 0x4245c64db58202 0x36e630285a6971b) (w 0x301a491c37d1245 0x18ac1c94c0786a6 0x5b467b86fe9b97 0x19c433e858899ef)) (q (w 0x424082878c8cfb 0x379e4e182349bcb 0xbb26f7c26503c5 0x133447e4e658386) (w 0x38cc2f344cd89be 0x39b621b85649cd3 0x39d60c5818d041d 0x8d26dcc3751b71))) (q (q (w 0x69a740c29f0532 0x1d0c3914e839c56 0x62c62087de9d0b 0x60e0cc81829883) (w 0x18bc207841312b9 0x3a262148a4c9d0f 0x3a362b4819b0af1 0x1acc37b840f1291)) (q (w 0x3a4e2598ce49d23 0x259274ac2510169 0x1942d44e978ba2 0x33363488ccc9d33) (w 0x239a74dc62d0b49 0x16474d4e9d898a 0x2b6202cc69d046a 0x8d274dc61f0c42)))) (q (q (q (w 0x92432c4e9f865e 0xa744f446598bea 0x338c127858493d3 0x36e60e18db89d43) (w 0x19ac15982b11c69 0x36fe1978dbe9c6b 0x26b2613c5af184d 0x1a0c67146338c66)) (q (w 0xf3455b4ea38dba 0x3a9e2968cec9d4b 0x18ca754c3dd105d 0xbec19546339d22) (w 0x3aa675486dc9d23 0x1c6a755c5d110e5 0x18240fe4ead86ba 0x3abe03781f283fb))) (q (q (w 0x3752758c38d0b51 0x26e050809b04ee 0x35ba13bc0411595 0x1c0c5ad4acb8932) (w 0x35063828d4096b7 0x310265ec0811979 0xd1c4a34c418322 0x247e299891e928f)) (q (w 0xe62581c23d1605 0xadc06443998d7e 0x2d8e00a8b628193 0x33c26b0c2f11ac1) (w 0x14846674cf1974e 0xd261a48e42999f 0x3a1a04ec0150139 0x19c46754d6f8c56)))))) (q (q (q (q (q (w 0x351e2e08d4699d7 0x7f24c5c5c11315 0x9bc04d41fd8b86 0x34e60e78d388137) (w 0x31024f0c83713c1 0x113c0644c418d22 0x35863488d608193 0xd22667c49d199d)) (q (w 0xef404e43498b8a 0x2524747894c813b 0x3756197893a9293 0x390e35987d70662) (w 0x3672537c17114dd 0xe7c1d1842100e2 0x3a3e29387b29d0f 0x1acc6c68dd51a11))) (q (q (w 0x2b4c4724eb38e02 0x1a5419389fe95a7 0x14d4198863093ff 0x3ad603e812c8c63) (w 0x257275bc09b02cd 0x745b64c4b9896 0x20962918519104a 0x2db614582810eb9)) (q (w 0x1bca75cc87d19e1 0x255c6dcc9411b72 0xf641b84ebb8a12 0x13a428d855e9d7b) (w 0x1f0452e882a9d7f 0x309c1278ce29d83 0x4fc261424f8ada 0x9e44c28660827f)))) (q (q (q (w 0x1a5475c4ec3867e 0x21f456382349d73 0x187c5224ac78d2a 0x29160c681910fc6) (w 0x3b1634186750dc1 0x20026a9c1091aa5 0x20066aa82cd0346 0x159463182731765)) (q (w 0x1ad44174d559d7e 0x3b1e219855c9d7f 0x3b2627584f312c5 0x22ca765c04308e5) (w 0x20a634986b31052 0xcf2766c2911031 0x1c044364ecf84f6 0x25c0b64ed18e0e))) (q (q (w 0x31f276ac5251da7 0x162a76bc4e909e2 0x3b6634985f906d2 0x3392133c2670469) (w 0x26d276dc5350a5a 0x20020d9c56d0366 0xc643ad49b58626 0x10841eb4edd8612)) (q (w 0x12c21ebc5d506ae 0x2412258c50d089a 0x24160d18d2b06be 0x1a7438185271291) (w 0x1e470449498d66 0xc1419a87b09a57 0x3b7e15882c88f63 0x3aea770c43318f9))))) (q (q (q (q (w 0x122a75dc509113a 0x15e08082ed00ae 0xdca245c3750745 0xf64200844314f2) (w 0x1a0c3518cbe9dc7 0x5fc6434cbf8cf6 0x3b9614781f4990f 0xf1400c801d0695)) (q (w 0x11e2773c36f06d2 0x4c4a5801d069e 0xd9a4a5c3c50032 0xc144bf4ee98ece) (w 0x3bae22a8ee692ff 0x14d4776c4f319c9 0x31ec5e5894d0a5a 0x1acc3e487011a12))) (q (q (w 0x13ac7764bcb8d3a 0xcae17e832a9ddb 0x3bbe020803b0161 0x40414882810e9d) (w 0x3bc6458833712b6 0xb1c57f81e703a5 0x1c4c3a583150466 0x79e4ad82af000a)) (q (w 0x192432385dd1c95 0x17763bb8e4f0842 0x2c8a6f8c44f1be1 0x2c8e6c48547157e) (w 0x21ca725c66d058d 0x1b742b285d1082e 0x2714208855c9c9f 0x1041b78a791296)))) (q (q (q (w 0x11d422a847306d6 0xa543d64411893e 0x29743fc4ef38522 0x5c40c088191de6) (w 0x3bc07a87a49deb 0x110c1ba8d2a9def 0x157420b83d9073e 0x2c277cc353013a)) (q (w 0x82c2234efb8122 0xd3c0c6817d025a 0x3bf6344867f08fa 0x3bfe24f807f11a1) (w 0x3bfc77e807b11a1 0x248424f8ca908ae 0x24840924efd85e6 0x11c277ec49f1dfa))) (q (q (w 0x5b477c82ff097e 0x3be6048849f1afe 0xdd477c85011201 0x204440a83631a56) (w 0x3d43d382f303b2 0x3bcc415436381de 0x304c03d87af1203 0x13bc34983630266)) (q (w 0x3d43d38811093e 0xd8e77e817d01de 0x4bc01d82210f4d 0x2fec22b817d025a) (w 0x127c77e83631952 0xd8e07e88b08443 0x88277cc17d0ab9 0x1ec419b4efd86c6))))))) (q (q (q (q (q (q (w 0x1ebc14a842b067a 0x3d461c84110d0a 0x5f408281090f4e 0x204424f84ef0d26) (w 0x3bc2110c2211dfa 0xc54778c83d01c6 0x3bc277ec8b101fe 0x3bf2778c8b101fe)) (q (w 0x3bfe43480050b1e 0x60e46e8ab90305 0x60c56bc10115ad 0x1c6c73f4183855e) (w 0xbac55c81c90902 0x60c69b8b571656 0xabc46e8c510332 0x88477f88069cff))) (q (q (w 0xd3c1a589d28443 0x64009801d078a 0x159463187ab086e 0x3bfe383849f09de) (w 0x3c0e1108f0182fa 0x277e0cd89df1521 0x66c3f489d90599 0x2da63ae8b6893b3)) (q (w 0x20f4163802d03cd 0x2ae40808315055e 0x1c6a782c58f1162 0x21b2783c0dd01c6) (w 0x201a784cf031e0a 0x8861108f091e02 0x1ed2784c37313a5 0x36bc0f34f0b82e6)))) (q (q (q (w 0x213c782880283cf 0xc4a782c0a30442 0x17444fc43139e0e 0x3c1e3488c2693f3) (w 0x256c6f881c903cd 0xa4459480051cfe 0x39fe18a8a9083cf 0xe4a786c2af1a5d)) (q (w 0x6340c885ad0812 0x16bc1274f0f802e 0x10d432e424f8bda 0x11bc2c54f118f8a) (w 0x3c4e1978ca488df 0x6441e284550d1d 0xcc44a64f15831e 0x283c5484f178d66))) (q (q (w 0x3b9a507c2af1d1a 0x2b9e5fe8ae70d6a 0x11ca746ce650b51 0x1a4c459882f07c6) (w 0x1a142384f198d66 0x3c7669488629e37 0x1a4c23c80db11cd 0x3c7e28c8c7a91cf)) (q (w 0x218a790c1811dfd 0x21843ea8da11d66 0x14d46244f238fde 0x3c9e21a87b89e4b) (w 0x3ca613c828f0cba 0x3cae0ce835f0af5 0x13bc5fe868518b1 0x3cbe22688969e5b))))) (q (q (q (q (w 0x2a3a798c6051a79 0x218c6cd856908aa 0x248478b8d09194a 0x17445e387d50d26) (w 0x2a3e43088071166 0xc7e07b82f1063d 0x34f2547c637151e 0x73c38987970c36)) (q (w 0x31ec4ad886303a2 0x20f407180dd0a6a 0xfb4359881f0c6e 0xc7c403831510da) (w 0x18dc54784eb1b36 0xc7e4368bc710c2 0x2a3e27584f31b35 0x6b44698ce10469))) (q (q (w 0x16d42f686830d6e 0x11ec2f9894a99c3 0x127c07b87ab0d26 0x1d343cc47ab89de) (w 0x3cd678b86fa9e67 0x2fec3468cfb06e5 0x127c62c80f705e2 0x30e47844f3789de)) (q (w 0x2b9a784c4ef0d26 0x19a469d4ae799c2 0x3dc78c4f39912e 0x274a78cc4ef093e) (w 0x31641954f3b869e 0x13bc474845518b6 0x3164748432b8d26 0x156c2028cdf1152)))) (q (q (q (w 0x16b262dc523093e 0xe3631781db071a 0x1acc754849f1235 0x3cf627786930c5f) (w 0x3c2279fc67f08f1 0x2cc3d64f098d0a 0x3aa41398f089e83 0xd3a7a1c4ef0d26)) (q (w 0x36a43194f45878a 0x1a4c47488291d22 0x148c6b1463389de 0x36a62fa865c9ac7) (w 0x3b5c46982350862 0x1bec3388f17065e 0x1f442938c491a5a 0x3d2669f8ac69e8f))) (q (q (w 0x3d2e36e85f918f9 0x3d3637185f318f9 0x26b2791cf23100d 0x15dc78b83531e7e) (w 0x26b634985d10db6 0x195c7648e9119bd 0x20f406d89ad1166 0x1f1c16083050cb2)) (q (w 0x32947928e9e8cb3 0x1b842fa8ec91167 0x34f4302865911ca 0x1a4c2b48a0f0f8e) (w 0x34a43f846598d66 0x19662c785b90cb2 0x26b629a852d1681 0x258a507ce7f0fe5)))))) (q (q (q (q (q (w 0x31ec29a852d1cfe 0x283e5e386b3141e 0x283c43789ad18f5 0x26b65e386b3055e) (w 0xbc5b8896d0e35 0xb3433682b10566 0x66c5848a910fd2 0x196632c89ac92db)) (q (w 0x1e5c3ac85031e5d 0x5dc5ed8e3b0c36 0x1fd45128d3d039e 0x18dc6d08569000a) (w 0x14d475349ad8dd2 0x24ec7898cec941f 0x283c3d98c4909d6 0x2f1c35987d91016))) (q (q (w 0x3c3c7598bca9277 0x24ec34e8c7b0c3e 0x1acc349847d135a 0x13ac29687b2935b) (w 0x20247218ca51682 0x3c8c5e389ad0fae 0x270415546598cb2 0x34a43f7847d0ffa)) (q (w 0xabc73f87fc935b 0xfdc1308b68941f 0x2cac44e86f312ae 0x283c2848b2912b6) (w 0x255e15789ad1362 0x26b620c877516e1 0x255e32c863712ad 0x1fbc18a896d066d)))) (q (q (q (w 0x26b24abc957103e 0x20642a38d89157e 0x21e42848b2b02ee 0x218443888230fe2) (w 0xca4abc65912ae 0xce0ce835f00e2 0x88c4b6c29d0069 0x9847958d8e935b)) (q (w 0x227437989410cc6 0x283e28486f11be2 0x2f5a584c7e5102a 0x2504591889704c2) (w 0x5dc080889d0de6 0x1fd43fe89c116fa 0x96c76e4b2388fa 0x1dd469f8ac70672))) (q (q (w 0x362420c84c50996 0x2f5e0bb85470a8a 0x395a66fcedd0671 0x3b3c66f4d3f883e) (w 0x34fc721c7751b1f 0x2f5c28385031caf 0x283c44687e302ee 0x1431b8b091646)) (q (w 0x2afc3ba8d18941f 0x19644ab8a0e9613 0x1d4c0388e36941f 0x98430c87970e26) (w 0x227437989411b4e 0x36845be8df10202 0x1cc7724bd79656 0x219440f8bd69a33))))) (q (q (q (q (w 0x7146fd4bd78fde 0x2dc419b83051dba 0xe9c57c81f49bf7 0x1c6c0ce80710afa) (w 0x15f63ba83571cee 0x1e746fd821d1619 0x368455c80f70afa 0x14342878865103e)) (q (w 0x201c436821d97ae 0x1a4c35f8a0f0fde 0x15f64ab86590c6e 0x2dc412d8edd067d) (w 0x106426287751e92 0x36242a38545157e 0x21e428481771656 0x1f5c41187f11012))) (q (q (w 0x255c2be886110e2 0x25c01a457d8cb2 0x32947928dd48cb3 0x2cd458449578d66) (w 0x1bc2507c5471b12 0x1a8c23e88c91382 0x225c0f48e4a961b 0x9e405b4bd79412)) (q (w 0x14fc19f817b012e 0x1f1420b806d17ae 0xdf4744839f0746 0x9e432e4bd79106) (w 0x32962a3833f082e 0x2c345eb85090de1 0x93c47383531dce 0x1a4c05186bf0582)))) (q (q (q (w 0x1a144be856f0c6e 0xc145fe86b50d46 0xb6423c4b0d91e6 0x3c4216cc6931482) (w 0x18a419f8279051e 0x3d240bb82d91dce 0x1afc46488150fc6 0x25f42f6856f0c6e)) (q (w 0xc145fe86b50d0a 0x5dc65248c991e6 0x1a8c2f686ed0c0a 0x1424479830517fa) (w 0x23260518b0d1192 0xd4c0bd8e950b15 0x1884314823517ae 0x105c3e2865d012e))) (q (q (w 0xcfc2a48279051e 0x1f8c56c8177062a 0x2e2c47286830ffa 0x17b434985cf145e) (w 0x232426284f309d6 0x2c362848c469483 0x290646484c51482 0xcfc13c89850cb9)) (q (w 0x140c20f88fc930b 0xc6418485450a92 0x18a441d888d130a 0xfb40db823504b6) (w 0x1f8c56c881508de 0x2e2c47286830d0e 0x1a4c0bb8b31145e 0x13cc27584c50bda))))))))) (q (q (q (q (q (q (q (q (w 0x13145868a411192 0x255a464c57d1192 0x93c78e49578faa 0x23945478957100e) (w 0x17b431b86930e42 0x1c8646487ef0afa 0x9244abc29d0469 0x1ee404b817b016e)) (q (w 0xe8c20b806d00e6 0xd4c773837d073e 0xb04127886311ce 0x23243f787d50d26) (w 0x2ff435a86b70d0a 0x3ca419b48e78afa 0x21f416c8ee70c52 0x1a1435a88e7100e))) (q (q (w 0x1f542be85ed17fa 0xb6618288c90fde 0x1fbc1278e2910c5 0x1ee421a89ac91cf) (w 0x28419f817102e6 0x239c43e86291e52 0xc1416c84f3151e 0x1f542be85ed0d26)) (q (w 0x317a16cc8c90fde 0xdf469d859b0cd6 0x3ca4302862110c6 0x2a5432e48e7867e) (w 0x25c4d682350546 0x5c40b987b9086a 0x1f542f6831511ce 0x1ee421a896c91cf)))) (q (q (q (w 0x28419e817102e6 0x6dc11a86291e52 0x2a3c473880708de 0x1a0c34386a309e6) (w 0xb645178b8b11e6 0x1f543f7872110da 0x1a4c2be85ed1192 0x25c0bd80b485b3)) (q (w 0xce41408edc8afb 0x23263ba8721867a 0x15142a485030846 0x131476483ed02ee) (w 0x1f9c34986b30dc2 0x378a473c7f90fea 0x11f43fc88e71382 0x105c2be8ec091cf))) (q (q (w 0x2ecc2a4824d04b2 0xf9c26284eb0bfe 0x224c35988e50dc2 0xcf22bec8e70d26) (w 0x239c2be88f38522 0x283c473457d82ee 0x14245958b291906 0xb642e781770afa)) (q (w 0xd141a384848afb 0x239e0bd8034868b 0x25b64f58665112d 0x26163498f1b0dc1) (w 0x239a4f5cba70f91 0xcf413c8a5d012e 0x1fe42a4841702ee 0x13ac5d984c50bf6))))) (q (q (q (q (w 0x1b840bb88e50bf2 0x239e34988930d66 0x2cac44288331611 0x14242a38b351b12) (w 0x15f42e788e70ff2 0x39322bec17705b2 0x1ff435986e1098a 0x1a4c64d48e78d26)) (q (w 0x173c43388e6941f 0x5dc15348e78afa 0x11e2153c57d11ce 0x39043f7457d81ee) (w 0xb64153886911cf 0xa446bd4a41860a 0x17442dd8ea2952b 0x2c36349858f14b6))) (q (q (w 0x1fba5d3c22110c5 0xa9c16c88691bf2 0x5cc56487b89767 0x105c19e8ac982e2) (w 0x93412c829110e6 0xb6443487ef0bfe 0x2a3c47283e70ba2 0x290434986b30dc2)) (q (w 0x9c0d44bd7854e 0x377c3ab81ef0e8a 0x2512305c60b0396 0x182c431869d0a6a) (w 0x181419b83190612 0x15bc14888650c86 0x21a43f78bb317ae 0x2a3c47285d105b2)))) (q (q (q (w 0x1a4c43686b30dc2 0x2e9a305c2a71482 0xac4159802f038e 0x2a443f482cd0bae) (w 0xb04432881f13be 0x2aba0e3c19b12ce 0x218a158c6830cf6 0x366c3d2838d14b6)) (q (w 0x1ad407880f9158e 0x17442fd85f90cf6 0x1b8c3708ec5141e 0x71a078c7d50d26) (w 0xa4430586e9062a 0xb6415387ef10d2 0x3dc1e488ec838f 0x1b8435186f11b06))) (q (q (w 0xc2451388730d26 0x1b8c47385d10632 0x182c5208865103e 0x201c16c87ef10d2) (w 0x239e1538861038e 0x93412c84171591 0x21a42e885ff10e6 0x7bc0e182b08bff)) (q (w 0xb8c37781930c0a 0x17fc36f86870d46 0x2a9c19e886301ee 0x1fbc43482910d26) (w 0x239c2798a8f10c2 0x290443081c7100e 0x71e15382d90c16 0xc240a184b11c91)))))) (q (q (q (q (q (w 0x207c19b833d0632 0x289c43983ed10ca 0x5b2158c5d10522 0x1ee454c80a1020a) (w 0x5cc03685010776 0x7d4378838d02e2 0x1f547148863067a 0x6dc0dc8235011a)) (q (w 0x1a8c35b846f0326 0x1b7c33d86830d0e 0x13142798a8f0562 0x1a4c5d9880701e2) (w 0xa443058a410faa 0xa9c3f782d910d2 0xa0447740a1838e 0x1dd419c83051dba))) (q (q (w 0x34fc283850301e3 0x1fd43f38427181e 0x71e3fc869302ee 0x2843fe86b30e02) (w 0x1f9c59142a78a72 0xa9e15386e90563 0x2a7216cc0770255 0xf0a305c07106be)) (q (w 0x15a1e1c3451be2 0xd1438e83c3115e 0x2cd42a343459be2 0x5440a980328787) (w 0x5dc2a28339068a 0x132c6c480338762 0x223400281770a8a 0x22be0bb85470832)))) (q (q (q (w 0xf0e59583c31611 0x239e0bb8d891652 0x14e40508701115d 0x22be153800511ce) (w 0x142a284cb0065 0x10640bb8d89110a 0x5dc2a382a7115e 0xce153817711e6)) (q (w 0x2212457cb291119 0x136c72148e79566 0x22340bb800511db 0x22340bb8e4291df) (w 0x23bc2a4841f000a 0x142429c80a10e02 0x5dc01985030a0e 0x23b42a448ef854e))) (q (q (w 0x23b64738177000a 0x5dc6c7841f0ee9 0x23bc47688e7000a 0xcc2818507054e) (w 0x23b604a89ac8067 0x23be55883051559 0xf0e0bb85090785 0x21e44118871054e)) (q (w 0xcc29c80a10e02 0x8a62848228935b 0x2843808879135a 0x23ba4d6c0330a72) (w 0x1c2c359869302ee 0x21d414885390142 0xce4d682a70066 0x263c1cf807106cd))))) (q (q (q (q (w 0x86455b42a7884e 0xa9c1be8b070c3a 0x1d543ac87670f2e 0x142138d710b86) (w 0x161c2b685ba854f 0xd4c2e881930b16 0x1cc526864903ea 0x1c3c3b3498f8526)) (q (w 0x277e4428e42935b 0xcc4be8a0f8ff2 0x132c6078d3f000a 0x289e2a384190a8a) (w 0x22bc3ba8d8f0561 0x151c2658419144e 0xac669f80050a8a 0xcc4be86b3038d))) (q (q (w 0x71c15389de838f 0x15bc05186bf12fa 0x142469f80050066 0xce15885030a0e) (w 0x71e4e0888d1c85 0x142428385030066 0x34fc002847d0562 0x143808a0e8067)) (q (w 0x10642848503038e 0x13142a48545084e 0x28423e8d3f0066 0x1512019c0050a72) (w 0x4fa0e3c5030996 0x5dc019413f88aa 0x8a611483c28067 0x113469d85c31a29)))) (q (q (q (w 0x282444b81cf0cd2 0xac60a78536854f 0x20621e1c0e31209 0x1d8410d821f052e) (w 0x37c41a287150762 0x151c21484191b12 0x151426582af00ae 0x86e0718c6880af)) (q (w 0xcc0f2805780ae 0x3d2210fc637000a 0x16cc6c68bcb148a 0x34721a2c6931276) (w 0x3d24040853782f6 0xd1440a87e30f8a 0x106421482a7043e 0x362431b80050066))) (q (q (w 0x15142628547082e 0xa9e1788eb8843f 0x347402b881511f2 0x10a43e2808102f6) (w 0x1401981e50146 0x18dc3f18547082e 0x87e0bb821f0e02 0x369c0e98f330c31)) (q (w 0x22740808261112e 0x7945be89410de6 0x87e10f86370066 0x1f7c40888fb054d) (w 0x5ec68e8057068b 0x303c21487c10102 0x1401981e50146 0x5dc2a38417043e))))))) (q (q (q (q (q (q (w 0xbc42d889a280af 0x364400f421f8102 0x4400b818b031a 0x3fc0b046198036) (w 0x1a4c59888ce82c3 0x233e18a8338915f 0x24162e18d3d10f5 0x269e2e085c3134d)) (q (w 0x2f9a153c0f7054d 0x28944e0c75904c2 0x2022482c9051a7a 0x24ec48287d7054e) (w 0x13142a4841f1892 0x1acc3808c7b115e 0x337a153c637000a 0x3ae412d8d3f0eea))) (q (q (w 0x205447c87e305e2 0x28c15388af911a 0x142428080050066 0x31b402b85030a0e) (w 0x21fc69f8904854f 0x14051834513ee 0x34fc078493b8d66 0x277e00280f1884e)) (q (w 0x109c56d85030a0e 0x142428086931276 0x141c2818c6d054e 0x24ee359803300ae) (w 0x24ec43880f110e9 0x141c00286930d66 0x22bc15380570a06 0x1401980a318da)))) (q (q (q (w 0x15c28185070a12 0x13141828ec2854f 0x25f438088af945e 0xd9a49dc5ed0d66) (w 0x28261d2839f0052 0x16d46b0893b1029 0x21fc60b894e941f 0x6c417889f718a6)) (q (w 0x28c40888fb068a 0x277a4a7c6b30d26 0x1a4c4a78adb0d66 0x142415388cf141e) (w 0x15c28385030a02 0x194429b494f8066 0x10a440883450f82 0x3c21a2c417084e))) (q (q (w 0x6c417882e10d0e 0x223440a88f91126 0x233c5078345129e 0x1a4c05182a70ade) (w 0x141c28480050066 0x24ea019c0570a06 0x1da46d840578b6a 0x113c73940f19412)) (q (w 0xa9e03a87230e26 0xd161ba84831d19 0xe7c1d28029054d 0xa9e002837d111e) (w 0x2322019c1770065 0x2443c645379cb2 0x17b4457897c9277 0xf642c148af8d66))))) (q (q (q (q (w 0xabc68d494f87ba 0x1fbc694880693bf 0x283e0198f0110c6 0xcc4318e290fdd) (w 0x29b40b8897e944f 0x3dc77f84310c52 0x283c51387070f56 0x289c27787071e92)) (q (w 0x36843ec47ab941e 0x16e43d587c70fae 0x1c1c7968a0e8f57 0x3b723d5c7ab144e) (w 0x1404622497f8e36 0x18bc3fe496d92da 0x1a4c3fc87f11246 0x18be51387ab09de))) (q (q (w 0x5c40c08a5d0679 0x13bc24f8f430aca 0x18be51387ab0c5e 0x20c607b849f1061) (w 0x17e462d832b12c5 0x1a4c5b088e91052 0x25b43fe482989de 0x13bc3fc849f1052)) (q (w 0x13bc0be8d5492db 0xc144974a0f893e 0x1acc4748e4f1483 0x9cc7374a4d8522) (w 0x1a4c63185651c9e 0x127c40a8ef509de 0x35f411b8ea484e7 0xff45868a5b1886)))) (q (q (q (w 0xa4452682730c0e 0x1a4c35f849f141e 0x144b6856f09de 0x9ce3d58a270c5e) (w 0x140407e8d7f1de5 0x5047738a5b013e 0xdbc1a58897146a 0x1ff4193887d0ba2)) (q (w 0x2fec222845708aa 0x31644148a6d08f6 0x1f1c3fc80f7093e 0x18bc1398e2909de) (w 0x1ff204fca270f56 0x274a139c7f91b56 0x17441a985830d12 0x18be3498873073e))) (q (q (w 0x9ca0c3c0f5030d 0x1eac04f87031c52 0xc543f4409f944e 0x36c628427390de) (w 0x21bc139835317f6 0x2b3c3724273893e 0x1a143468337060a 0x202c07b8c5917f6)) (q (w 0x13bc349849f04e6 0x27c3f9887f0522 0x31d2139c7ab144e 0x21cc19f841702e2) (w 0x1c0c47485d1060a 0xa44277869316c2 0x3bc424181e68fd3 0x220c24f862f1162)))))) (q (q (q (q (q (w 0x6ea0f3c8270fd2 0xfac0458587007e 0x146c6768ee70bf2 0x10ac2ae87bd0a4a) (w 0x202c0be81e7082e 0x21fc13984ef0b76 0x27c24f87ab0fe6 0x9a4154408b944e)) (q (w 0x1dc0c08433016e 0x288454587bd0126 0xd4c1b78d071dce 0x31645fd868908aa) (w 0x16ec24f808b01ee 0x21fc3ec87f309de 0x9cc3d58a27013e 0x3c6433f86328117))) (q (q (w 0x19ba049c703151a 0x34f415586eb0902 0x2b0c51a409f8ad2 0x79c173809e83cf) (w 0x218418f8269944a 0x9a476842738066 0xcc13988610066 0x18be31e82a684e7)) (q (w 0x34f41d68633852a 0xcc43088690f57 0x1ee23f4c27303ca 0xcf407e81731a22) (w 0x79469e863303ce 0x21a43f4880701ee 0x22c019827310c2 0x27c3d5889284e7)))) (q (q (q (w 0x3c040f282af05d6 0x3f45c78130813f 0xdf40f382f117f6 0x127c051881511f2) (w 0x3c04049809f04d2 0x27e139849f0116 0x24c43a8dab10f1 0x9cc24f809f1e02)) (q (w 0x27e0778c928127 0x31042778ae7187d 0xdbc3d242738c6e 0x1eae18a8dfe8c67) (w 0x7941578ab9111e 0x22c04980050ade 0xcac7738bfa8fd3 0x23a4381849f18b6))) (q (q (w 0x2d842fd84ef0d26 0x3b9c1e28f3a9053 0xcac07780f50032 0x1c0c24f882918b6) (w 0x17e4277869311d2 0x1eaa195cb610bf6 0x1c1c13947ab9572 0x1e9413587ba84e7)) (q (w 0x11e4296836f0dfe 0xcc43188a8f1b36 0x36ac43648298d26 0x1a04343868d1052) (w 0x28f476c82e11d72 0x6c407b82f110d2 0x1f5440385ab1ac2 0x22c04987e90d26))))) (q (q (q (q (w 0xbc468248298066 0x23e440a8ca90362 0x4924b6c49f0d26 0x36ac40888fb05e2) (w 0xcac4b681e701fa 0x9cc3f480a3093e 0x24e04580931052 0x218a3f4c7031e79)) (q (w 0x20a604980331e02 0x20a443f88271df9 0x313410a48278126 0xb7c03d81d5060a) (w 0x3ae4346836b076a 0xbc479b8b8717f6 0x209c40580f718b2 0x22c34988290b6e))) (q (q (w 0x218c24f84ef0fb2 0x2fa2414c0930066 0x6c462c82f10d1a 0x22c41488271016) (w 0xcc049886309de 0x21840cd89de8117 0x2a5442440938066 0x209e01987ef0142)) (q (w 0x168c2d280690725 0x14b44a583e31b0e 0x168a414c69d0a6a 0x2e42ff868b1b8e) (w 0x9642fe833d05c6 0x270c11a8253049a 0x1ee40bd882913ee 0x190c52784170c0a)))) (q (q (q (w 0x11f437285d110e6 0x1a7435987d50d26 0x21b442482910116 0x3b442de80f70fde) (w 0x2b222fec0330142 0xb8c5d28a8114d2 0x2740ee88a50b4e 0x14d4318833d02e2)) (q (w 0x17f42798a8f0c56 0x16f4045869d0d26 0x3dc4248291104e 0x3b443598093100e) (w 0xcc43687ef0142 0xd4c5a682e28127 0x231c23985d10d1a 0x17f607b86930dca))) (q (q (w 0x1ba40198f050115 0x1fbc10e88608bff 0x1c2c31b86930d7e 0x24c2ff80a10dd2) (w 0x1ba478240938066 0x1b5c65b887c843b 0xbac1408db48bff 0xc7c434895b066e)) (q (w 0x24c0f2881f0b1e 0xcc40382af0116 0x256c6da82ea863f 0xc7c42483ad0502) (w 0x79440f808b0b1e 0x86c157886d0126 0x201c18a883d01ba 0xcc045821d0066)))))))) (q (q (q (q (q (q (w 0xba427f82ea8437 0xb7c3ab82ad0e9a 0xce419e83050476 0x6bc3d2421d9666) (w 0x344414c820d020a 0x5cc1b087b90102 0x96c0eb821d02e2 0x1a4c07b82f11d72)) (q (w 0x1f54432808b0b1e 0x86c04981e50066 0x3c043f48f028127 0x86e049808b0066) (w 0x17f210ecf010125 0x21e444982911af6 0x13bc62c86850ffa 0x8744188703093e))) (q (q (w 0x157214cc0930436 0x3b8c204830513ba 0x11c5dc894b05c6 0x3dc24f800d06d6) (w 0x1154344868d0cfe 0x121218fc5bd18b2 0x5c42ae85011b72 0x1b941ec83050672)) (q (w 0xa6418f8bd906e6 0x3dc5fd808b0d26 0x31642228685093e 0x16f4049821b09de) (w 0x5c42ae421d843a 0x21f45358ac68533 0xed40be8c18863f 0x2e1c5fd8e8b06d6)))) (q (q (q (w 0x127c07b82f11e6e 0x87410d80930d26 0x86e18289dc8127 0x212210ec6d71d41) (w 0x28404582211bf2 0xd8601987ef100e 0xeb6372858105c5 0x25420b8d25015d)) (q (w 0x30a227fc87d0bfe 0xb7c11a81db0252 0x1a1c35b8cbf118e 0x5ec27f86e50d0a) (w 0x1a4c13c828f0f72 0x76e76887ef0faa 0xcdc0e2807112fd 0x76c27fc1ef03ea))) (q (q (w 0x64c1a982771cee 0x341c2c285831572 0x15b434985af0bda 0x219440f808b0126) (w 0xcc3f783610142 0xd3c084816483b7 0x11e40dc8457097e 0x14b46cd8ee71db2)) (q (w 0x18c44fb809b02e2 0xc9c43e833f0662 0x15b4349847d060a 0xcc1b087d50126) (w 0x26e045869d0d66 0x181435889f71bcd 0x17442fc85fb0c86 0x1acc34e809b0dca))))) (q (q (q (q (w 0x76c434870b0522 0x1f54049808b0d26 0x26e01987ef0142 0x9e41478f270cb5) (w 0x2ae41a98e7709fe 0x188461385830326 0x219440f856d0b5e 0x27415d863282cb)) (q (w 0x6dc0b8846f0b16 0x18c44e18235067a 0xa4434e862b0d62 0x1b3c0b288690e16) (w 0x13cc54786d50db2 0x24c2b686930136 0xd8405087d50116 0xd8407b80330fde))) (q (q (w 0x18ac09f8d9a8137 0x1ac448486ff0daa 0x15b43498ed90b0a 0x8b434e86b30faa) (w 0x22c1578ded065e 0x88402c80330126 0x6b401987d5100e 0x22c049856d0b62)) (q (w 0x268c03d87a48143 0x6cc05082f10b56 0x24c019809b0b62 0x28641d1409b8116) (w 0x4fe1b7858a8143 0x22c019832b0441 0xe3443e40338126 0x39043ef41658696)))) (q (q (q (w 0xeb418281650f8e 0x11541b78ee7187e 0x19fc342868d08ae 0x127c07b8c5917f6) (w 0x596277856d0d26 0xca09fc1b9027d 0x22c049809b02ca 0xce019809a82cb)) (q (w 0xd3c77381d91d61 0x2fec33f845708aa 0x16c40d9856d1952 0x127c17880f71d16) (w 0x26c0b280330d26 0x2a42019c08b0126 0x1d7a045c2cb0626 0x1092049c2970e32))) (q (q (w 0x15d40fa409b82f2 0x109c1488a9d10e6 0xec51b8a8a82cb 0x76e46386890cfe) (w 0x68c3a98307058d 0x26c40e9874f0e96 0x256c55c82eb0202 0xd6c5d84221855e)) (q (w 0x221421389a6858f 0xcae5f7880c8597 0xc14197c17913a9 0x17142e185968663) (w 0xe363108a7086c3 0x118a1d6c6770919 0xa447084425926a 0x13fe01381ee88df)))))) (q (q (q (q (w 0x1dda2cbc1c51c7d 0x1716002871509a2 0x17f628d84e70ab9 0x61e239818708e1) (w 0x2122ffc5251d8d 0xf442f343d587aa 0xfc433484848c63 0x1a40ee463397c6)) (q (w 0x2b02358c5a50b46 0x13a462246cf8e06 0x1d3666383948dab 0x34a4302880f1089) (w 0x34a4422475f9886 0x1d7e3af884b18f6 0x3d1c4218f311089 0x8823f4cc3f18f6))) (q (q (w 0x1a44421895b1ada 0x29415388451292 0x23343f4884b0886 0x14e41db83bd0ebe) (w 0x20fc3e88847000a 0x1ad436a849f093a 0x13a40be8561082e 0x1814320884a8ebf)) (q (w 0x1b7479a87b30ba2 0x1f443af88f71006 0x105c35a86d5093e 0x1d7e274817d0ac2) (w 0x1744439821f1199 0x3c1459786dd1d52 0x18dc6d58443108a 0x1ad435f83b7077a)))) (q (q (q (w 0x127441f853909d2 0x87e24f884f082e 0x2cbc37081731661 0x1ed413488451e0a) (w 0x212c61f8c871086 0x15843af884f043e 0x20fc29c86bf02fa 0x13a436a849f093a)) (q (w 0x644347421f8d6a 0x28c4024269831e 0x28c3c4475f9006 0x146c10f47e98066) (w 0x209e1ad8b20901f 0x31f2055c1530155 0x16b20a9cb750146 0x20a6350848d0d12))) (q (q (w 0x34b2418c6890919 0x641ca48498d3e 0x147465648a58802 0x230633888c091f7) (w 0xeb2484c5170da9 0x10044a143ad8ce2 0x142c30686f2926b 0x18ac1c48cba9297)) (q (w 0xc6c1858d8292db 0x268e188875692ff 0x16fe34f851f0b7d 0x1b8c37286b30e15) (w 0x38340348dcc934f 0x13a7 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(3,128108541542441),(4,9076798003793396162710),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(25,16980287575),(26,62871669684270893737582734),(27,846777897163235461),(30,7584096273),(36,10133848102),(43,77078356138427322540498976),(44,631419546256495266526410383522),(45,999917878961578119),(69,262473816140654823666065154054),(73,277330607474187983474303238160),(77,6510329873),(78,122059683528839),(79,76774648619694612699709566),(80,74357719596934549868150792),(81,712789),(85,28110477059837889536466952),(86,67103352923392055109140628),(100,47830500802579),(102,7969952807730374058131),(106,12081062043),(120,17614299425299583302709274226899599426),(125,116560313360519),(146,1013428675763421332),(159,73753182891143744342892677),(163,77380661420849020725223623),(169,981902380739707084),(170,1108005919353659542),(175,761904),(176,1787976885251268612),(178,508962289739964424),(180,32988905938981),(183,120960709206197),(193,32039744250525963392458772),(194,144296340689158281091032394228289358675972),(195,4949482416688356713115265617264808),(196,9408924972660920434886),(202,76473561133181838197891236),(210,10773132750418941878276),(211,10773348923201055662084),(212,10773348927599370608644),(214,9335097462319832473769),(217,8560329707623531487365),(221,810742502202318980),(222,633901773084911518939671339176),(223,1026919682362613892),(224,1026919682631049348),(227,53332421566496),(233,10847144907794660253702),(237,4706091022844227415662247502168201),(238,95668787273862),(239,126455515512999),(240,9003096605238333579460),(241,126455515504774),(243,6912925718),(251,90713736257586),(254,279808000370424893023302664236),(256,62128782958640),(258,9076770979996205637767),(259,69827377856572),(260,572013784035156009),(269,1548449),(270,5213205739551393018564695593222312),(271,9445872500154973249620),(272,262474119663534943666920865832),(276,4685950429614880342057),(279,37936372719621),(281,393237),(282,102266259734690),(295,626471413245770012427306827944),(305,980481760485000033621063688206),(307,860289795288826018),(308,1126035163149123747),(313,9335137994716412027049),(315,13221855373),(319,4026966057),(324,454910295165706260),(332,8302034753247350751265),(339,463918595744006160),(341,69825901346903),(344,6241558561),(350,77078097897519442973646995),(351,102266662445202),(353,67627347927078),(355,563012082607071317),(357,16107004001),(360,55531914371117),(364,6789122477538799657095),(365,846777897163456660),(370,8523849822),(379,16912310364),(384,118211795779765),(385,9445881518899099820187),(390,6641507992001781465140),(392,8389361723),(393,32038969464754120205443078),(399,77380587498728999716429986),(405,810716660591591531),(407,53330340814865),(408,103910358720529),(416,80273342496835),(417,32039855016569794759639046),(418,609136625549358371544742027314),(420,3689794720588882346055),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,124804368744580),(432,7181492262),(433,1237045),(434,109407246106646),(435,11953940565911115702276),(440,116561924366468),(441,125358017388676),(449,56631426146311),(450,463926292795170823),(451,12027736550504854511622),(454,74357830281905344760897734),(456,126458200178887),(457,117661570228358),(458,126457663250566),(460,76471790025011701868167220),(469,68726725247029),(470,1103503968993730758),(472,15053020595190753755202),(474,923326993851793540),(476,50583239294981),(477,932334193106534532),(479,77379554463061318557016224),(480,986377388634980484),(481,6778429445),(482,119860593524899),(490,9887945740058032709636),(491,508962289404715020),(496,1153060606586691772),(510,69826572378191),(511,55531914567716),(515,10000244789),(520,604182749366145644165545992325),(530,414377898989232148),(534,9335178535351878426641),(547,74357498236005668575559814),(552,14757800630218742456338),(564,609136020754362200886062203014),(567,62128917020713),(569,990910679573102740),(573,77380587570808037050065044),(581,13355221000),(583,999917878962077846),(586,8744567407048492089396),(596,441403896880578610),(597,52232909922324),(600,572007736318550042),(606,69827377897575),(607,14161494171),(608,139105066508434),(614,2535563671855448907461402672087084),(636,138553499295956),(639,216195324652363781),(649,623995533130310267332200071364),(650,12913288357382778961998),(667,34156065550755547723612192),(677,9039976579837755703462),(693,756685010740740136),(696,37782953708079925550268453),(697,490925348289396781),(702,9003002017000365523125),(703,604185167070210948325298184340),(707,1062977070777794724),(710,3355828265),(712,4501505510174120886311),(715,262463237744544753136515039236),(719,131407277514886),(720,77380661380308377741394082),(723,1071984270166769830),(725,125906229469331),(735,1148557008301646014),(738,309517049787010576661472133124),(740,53332622876752),(741,55531042136100),(742,454917444139106381),(743,1548385),(750,8032148673972105493696688343695401),(753,13429788193594314358860),(754,13429788193594314358828),(755,13429734148748914294828),(756,13429788193594314162220),(757,13429788191944442740780),(766,8302021240249244057760),(767,8302025743848468381841),(768,1135039063399170220),(769,77078319244940828349309135),(773,508962289739964421),(779,13503584177088541540398),(780,828759099802148880),(781,13503584177088541343790),(782,13503584176538181550126),(791,34156250045216231369539600),(792,13429734148748914237484),(793,463918595811434566),(794,1144046262788145326),(802,110621398517234025747824700),(807,1040457421158785193),(808,815244450481340432),(812,62871780490838325389951121),(815,77380661380308926557970608),(828,8389042224),(830,1112516666678870180),(855,7181475925),(856,74357719601440902301991080),(862,74357940935341591244529842),(871,631425893449107672498691563726),(874,9445872500154973249752),(881,1153060608667254972),(883,9408812373322977894598),(893,1153061708313116862),(894,1135032458745126981),(903,1751936540138848260),(904,53332018872340),(905,1769950938648330244),(906,1787965337157812228),(907,1026919676791791668),(908,1751958533056086060),(909,1823994134176776196),(910,1842008532686258180),(911,7748447747163028619411),(912,222108932980768),(914,130298906443812),(915,3318029),(916,3350797),(920,68010194893611054587854996),(921,3186967),(923,3252503),(924,3173137245742448033796),(925,3350807),(927,3350811),(929,3219749),(930,3252517),(932,3350821),(934,609136020754362200886062203079),(935,252559716987521837668862312452),(936,262470492295757778017409187846),(937,1769972931565568044),(938,14352044320389790793794),(939,1783483730447679532),(940,14499618272979467206722),(941,1819512527466643500),(942,1842030525603495980),(943,117661972725812),(946,6509895697),(948,3252549),(949,2990405),(953,14794766178158820032578),(954,14942340130748496445506),(955,14610298737421724516418),(956,105015844151461),(957,9002997515050206584980),(958,3318097),(959,2271892347914856037619194541916176),(960,3318111),(961,80273342496875),(963,1026900988382969956),(964,954843394345042004),(965,1134987379439861884),(966,1143994578694602878),(973,1080944183911415920),(976,963850593599782998),(977,1035908187637710950),(978,1008886589873487968),(979,810728206269186100),(980,9445872477612233072813),(981,30226355521101270649995270),(984,626473226745130295438434869281),(985,77078356138423477673042082),(989,6789194548878142374023),(991,572025878461669447),(997,8523849825),(999,567041827846159105529970335794),(1006,9999654962),(1012,1139490979067232343),(1019,9335115478367811158180),(1024,262473816140686350512724017158),(1031,1153060607929049172),(1036,3557163040),(1038,76171218997790647896055956),(1040,77380144857964065217847501),(1042,9408852910117267865652),(1043,59380540940373),(1044,71939609662750368669941926),(1045,393233),(1046,55531042127892),(1047,633901773896676373164203933900),(1048,9076820523440800456902),(1050,76171329484600306176508052),(1052,1148555906038276244),(1054,4026966036),(1060,9408979019154581078231),(1068,1148550411231920273),(1075,7584096297),(1081,62129655382057),(1086,1139514621721690274),(1091,68725584339004),(1093,3726679202636424126496),(1095,6912925703),(1099,56631157776466),(1100,69827176570927),(1101,563009333223923780),(1102,8523595859),(1103,633901771609009859601386586180),(1104,56629546762262),(1105,53330340872209),(1106,1035947775090065607),(1107,69827176570983),(1108,1153061708313116883),(1109,8523368657784919343254),(1110,1007638),(1111,633902378470253129724186075168),(1112,434198),(1113,9445881516149313994914),(1114,1157565307067269232),(1115,9408839395470833500310),(1116,140202229817554),(1117,69827377725500),(1118,116558367064148),(1119,8744711522236567945300),(1120,1153060609405583580),(1121,1013428675763421320),(1122,60480052568134),(1123,990910679573217461),(1124,34156065519223753128034336),(1125,12950091770787864870978),(1126,977373484559269928),(1127,434208),(1128,1013428673481703560),(1129,1085469776657326242),(1130,925713),(1131,65288635762665729982890036),(1132,68727664844845),(1133,69827377872990),(1134,3557064724),(1135,9076811512942943682710),(1136,9335137994716412084412),(1137,8523849838),(1138,9445881522748867313852),(1139,16107003945),(1140,9408979022453115945148),(1141,1112492474403037332),(1142,8892267504412428337297),(1143,626473226744648401480065556512),(1144,1148536666665304214),(1145,7583637536),(1146,3579051173861910544396),(1147,139104663273524),(1148,1143996227424780340),(1149,77379554463065167384281233),(1150,262470492037476332793191841836),(1151,9002970478057333629075),(1152,92368641335313),(1153,68727664943149),(1154,38217860739756093822885803305158148162),(1155,963872030854643752),(1156,9445872500154771898583),(1157,9445872508950931939516),(1158,56631627382820),(1159,1044936279962443912),(1160,1153060607593250925),(1161,1013428677844189334),(1162,8523620443),(1163,9335052421375286984858),(1164,46733808001044),(1165,1153061707440652496),(1166,69826572509278),(1167,9408979020803177095330),(1168,1220661),(1169,572019281996062807),(1170,69825498636310),(1171,10134519894),(1172,68727664771125),(1173,69827377766453),(1174,563012082607030332),(1175,10805018672),(1176,9003042551046480740485),(1177,68723033915428),(1178,999917878962168015),(1179,13540387581146570522690),(1180,2271904730338006202848682145497134),(1181,9371603594714238976126),(1182,13221101638),(1183,8523595827),(1184,8523595814),(1185,122060287959238),(1186,9445881522749001547998),(1187,32039670540121858879045636),(1188,77078356151939224693342370),(1189,69826572460111),(1190,633901773896676362166604251298),(1191,9003056068993060839629),(1192,8389607516),(1193,4026966052),(1194,4612194984565687156772),(1195,8892168410377017901201),(1196,9335097462319832735908),(1197,434214),(1198,9371945884229978734734),(1199,486444290798026772),(1200,486444291267928132),(1201,981897982156013608),(1202,9003074085041039228997),(1203,454892702644117542),(1204,69827377856604),(1205,76473634987712128990462130),(1206,9408884439714182652111),(1207,68726724984891),(1208,69823915520285844989608071),(1209,62128917282848),(1210,633898146676441616215547707565),(1211,9445818464106941382829),(1212,1148555905367113890),(1213,7584202769),(1214,1148557009375502556),(1215,2576175536713622981926657091674158),(1216,4686036011753440510001),(1217,55531511914578),(1218,77380587498748243787415740),(1219,130300517498972),(1220,563017029805252677),(1221,279807395833728110513388732462),(1222,10773389486384832880644),(1223,604187283169807904525403889681),(1224,53332488224785),(1225,68725651185684),(1226,62128917102660),(1227,7382818854),(1228,563009333827764284),(1229,68725651431484),(1230,563000536661000252),(1231,55531042111558),(1232,9002839869819446468756),(1233,14610384314611676856364),(1234,436895898602676292),(1235,76473561182726933536538812),(1236,1148553160883396798),(1237,122602056810528),(1238,1463706163987136516),(1239,9002984002601855197205),(1240,55528894382125),(1241,47833453740054),(1242,1000287592003346619396503273478),(1243,47833453846550),(1244,563017031214735452),(1245,68725651243059),(1246,563000534983155732),(1247,8449599696438547349637),(1248,2555860942180513008015369606545447),(1249,1148553160883421371),(1250,7674566190327676371077),(1251,8892267485169968095374),(1252,13503584177088541343783),(1253,9335137992517053178016),(1254,9076811516241478590614),(1255,563017031214342189),(1256,311992929939422362203222278210),(1257,1148550411634647175),(1259,67626274054214),(1260,66498890031566697129222185),(1261,9002984003701568995476),(1264,41873237757874266315982277780806377511),(1265,69827176136751),(1266,7674638247921580048417),(1267,959359089606967336),(1268,8892267488468502978696),(1269,1098981675520778292),(1270,68725181661204),(1271,8389492828),(1272,74357239914028594649227462),(1273,55531041751060),(1274,73752924596188818204934349),(1275,1148555359436914863),(1276,9003042556540749717573),(1277,60480052568111),(1278,69827377668156),(1279,9335079424828760301736),(1280,846777897162416149),(1281,5192920848324896149784143857320140),(1282,1144046262788087982),(1283,314470321470415540720478142508),(1284,11953940565911384195142),(1285,73752444818694071368548485),(1286,69826572509254),(1288,77380144799411771631329440),(1289,9445746394417134698656),(1290,77380144799408473029337248),(1291,563017031214735420),(1293,563012082606833700),(1294,972878685320429701),(1295,62126970511368),(1296,62126970707985),(1297,68727060865041),(1298,56631627538470),(1300,734156016010969188),(1301,34564065937773841473789417406864605316),(1302,6510313552),(1303,9445872513900143747260),(1304,8117540287059636330629),(1305,8855473099851636269140),(1306,56630687973398),(1308,972894631594852533),(1309,1022420481855627428),(1310,1022418282630906004),(1311,8781690634858913120422),(1312,12684894256),(1313,130303671771268),(1314,1085495069048594558),(1315,9408852906269715513494),(1316,8892371100950437871782),(1317,8781690636508180562086),(1320,60480052453414),(1321,138551150108844),(1322,8449437547608159715461),(1323,968375085693042824),(1324,9408852906269715611798),(1325,572019282331623472),(1327,8523849813),(1328,8523849820),(1329,56631627399206),(1330,8389533737),(1331,9335151509363249086587),(1335,9445746396616224137249),(1337,73752444949314401467441285),(1338,77380661402831873436385442),(1339,138553900974141),(1340,1013429776952729733),(1341,9261364533069014925476),(1342,1035926876180766772),(1343,981897982156251301),(1344,125355601207437),(1345,8855473082259450224692),(1346,1144039658134085701),(1347,7583563793),(1348,14832771169),(1349,66498890031610684440100996),(1351,9335061429123894853728),(1352,454896551270432809),(1353,563012082606710825),(1355,1130530513351917695),(1357,9002857885867424759941),(1358,62128917086216),(1359,508960089911697440),(1360,56826302738913760392159300),(1361,633901773785977887723682726069),(1362,7674638256168252833801),(1363,572019281996062761),(1364,508967237811044429),(1365,60480052568105),(1368,62126433837088),(1369,7584178217),(1370,53332018855968),(1371,307042076661112988414421516332),(1372,712723),(1373,491537),(1374,53332421550148),(1375,69825498669088),(1378,8389304373),(1381,1139534415213011077),(1382,3020234784),(1384,56631426072617),(1385,77380661434362020106969276),(1386,1007654),(1387,47832111587335),(1388,1144034165945630846),(1390,508966137896763471),(1391,563012082741321813),(1392,1024032),(1393,16912310332),(1394,572025879736918076),(1396,4169455106350230503456),(1397,68726054076475),(1398,972895730905170070),(1399,9408965508355497582782),(1400,69827176046639),(1401,51132458647620),(1402,1040491),(1403,307042983687519092713074475052),(1404,37480722203630075017445425),(1405,307042983687532610109160570929),(1406,90712461066248),(1407,8523227183),(1408,27491079364645),(1409,37480832969660160073408558),(1410,9408979023553701462238),(1413,9408979020803647135934),(1415,6912786470),(1416,3288719382),(1417,68725651152941),(1418,68726255427661),(1419,56631425687559),(1420,59380540940324),(1421,56631426277455),(1422,1135029716073300092),(1423,77380661380308928101482672),(1424,59380540940356),(1426,55531578957860),(1427,74357830281905344559308966),(1429,8523595835),(1430,76473450434699700238286993),(1431,134702322122836),(1432,1548320),(1435,68726255132717),(1436,53331616120840),(1437,5839142919),(1438,53330877489160),(1439,22542538678277),(1440,1026940575633997924),(1441,77078319285472674971369662),(1442,74357129229057801099329671),(1443,972895727079120967),(1444,972895730300346391),(1445,8389533713),(1447,9076798002144061317270),(1448,55531042119757),(1449,9408947493956987895931),(1450,7181475908),(1451,8523726907),(1452,623995532539951399431013286036),(1453,9408979023553701355727),(1454,60480052453417),(1455,8892262985418631422092),(1456,1148557009039925461),(1457,8302021209458690121872),(1458,68725181653069),(1459,2271899778577775274351287710793772),(1460,277332120402588641210264829996),(1461,9445818460806795624557),(1462,1842034377115516977),(1463,8389091360),(1464,1819512527466668073),(1465,1148557009375109293),(1466,981902380337037398),(1467,2576128491365168170659189658861612),(1468,50583642480708),(1469,9335151509363249086651),(1470,8523595798),(1471,55530034888709),(1472,56631627472937),(1473,67103352950408151892246566),(1474,73752887684684622807072900),(1475,1026939476591943827),(1476,138553499295951),(1477,9445872508951535780027),(1478,138548599619708),(1479,13221568582),(1480,73752444949314401466892296),(1481,68725987065888),(1482,68726725189692),(1483,633902378211985201893505482950),(1484,8389607521),(1485,122408425186410819356295234),(1486,119688342092277903713206338),(1487,1004420928631717972),(1488,1135039063399170237),(1489,563012082606932016),(1492,9261364504478491115668),(1493,9076798001593969074199),(1494,74357461274957479163379847),(1495,6789217039383924539477),(1498,9076770979996205965510),(1499,42041825443638678169279933591151755396),(1500,74357498236005667501834374),(1501,73752444949314404689027219),(1502,56628070391844),(1503,633902378359595187678180262094),(1504,999917878962077734),(1505,968389929234120836),(1506,52292129844532700460974216),(1507,9445881522748665798861),(1508,8892267488468502978700),(1510,53331616104480),(1511,15089670863666976956420),(1512,311992929939422362203423604802),(1513,68726255534157),(1514,9076798003793396162695),(1517,463924644199129120),(1518,8560081976655523119113),(1519,6912622639),(1520,56628204453895),(1521,56631426162767),(1522,14027382852),(1524,959367887847833764),(1525,1148538315999994054),(1526,88255311515560969450618884),(1527,68727664902197),(1528,6510329941),(1529,515044718053547161498277707908),(1530,59928551669828),(1531,14966317178),(1532,76473782561672966145056988),(1533,9335065929974743072916),(1534,9445872513900143747292),(1535,563012082606833724),(1536,563012082606972988),(1537,55531042029576),(1538,135255031472338),(1539,1044961018638082117),(1540,8892375604549394137252),(1541,563012082606833717),(1542,130298906689604),(1543,62128917299232),(1544,7969822201690503389317),(1545,118759605018759),(1546,62129319985231),(1548,972878685320413319),(1549,72846230123373860933148820),(1550,9003002020299101733012),(1551,68725987065936),(1552,7859159753297432559764),(1553,73753367372096930460377261),(1554,6936804533558808641621),(1555,9003096605238333579428),(1557,572019281391935567),(1558,307042983687519092713074475045),(1559,67103426624814250410000526),(1560,9445872506202488479932),(1561,55531511914516),(1562,436899747497435168),(1563,68725651120160),(1564,9003002018649834406021),(1565,68725986992195),(1566,972885833756622981),(1567,9335178533710396661980),(1569,62129789599785),(1571,6510329948),(1573,9371945885879246176398),(1574,1450044),(1575,17114521813),(1576,55528894308372),(1577,5192928284428424274104244937982100),(1578,972895727750643848),(1579,1024097),(1580,1013430876733325493),(1582,8389042196),(1584,88255274414892394825711620),(1585,9445746396616225054880),(1586,98967322140813),(1587,3557179412),(1588,434196),(1589,794684),(1590,794677),(1591,9335178535360133824544),(1592,1319037),(1593,1031427680908943508),(1595,8389042208),(1596,8523849781),(1597,9445881521099398504670),(1599,8302034753247283642513),(1600,1130525566757953671),(1602,1135026966690889852),(1604,1013428675763576967),(1605,99515802632276),(1606,69823657410009289765077124),(1607,14026326084),(1608,761877),(1610,1139534415213011140),(1611,77380144857966262831538351),(1612,1135000024628928636),(1614,1148550411231887568),(1615,5704687666),(1616,696373),(1617,1153061708313141438),(1619,1062977070777794597),(1620,9335065929974743187604),(1621,8892371076208741654664),(1623,9076770979996205965462),(1624,604184865318429938479120285828),(1625,828755250236260497),(1626,9002984002601856114836),(1628,55531847458898),(1630,1085491216597000332),(1631,1130531065322324095),(1632,71939646596776409689276550),(1633,62129655382033),(1634,8302007727800557535380),(1635,9076798002144061571207),(1636,999917878962151559),(1637,73753035317191154599231637),(1638,9335137996365948010660),(1639,1040455223410622626),(1640,69827377766487),(1641,81917643235378),(1642,596742716017293198644078510214),(1643,794672),(1644,170161456337575601869779096912309474443270),(1645,4026925073),(1646,1139534415481462938),(1648,633901773933556344464017268898),(1649,604186074354943536044875022504),(1650,981897982156111924),(1651,563003285440069692),(1652,959366236768223379),(1653,74659729681894428019957924),(1655,67707742059747068282585236),(1656,73751411801025943365296276),(1657,1080990362929848399),(1658,563000534513369133),(1659,5172633493308612027649046307143830),(1660,47834259144711),(1661,7859141737249454235781),(1662,8389402718),(1663,8892344050210917433480),(1664,8389607532),(1665,1139534415213011125),(1666,9002961468658854166676),(1668,1148557009375518910),(1669,59928753053766),(1670,60480052543535),(1671,68725986557969),(1672,815244451354149009),(1673,68727060832350),(1674,2555860942180513008015369606545454),(1675,62129319985199),(1676,2751758353),(1678,7674633757517434462344),(1679,114905475432480),(1680,73753367372096930460311721),(1681,9445818456959444779153),(1683,9999654948),(1684,6912647209),(1685,7305671852795540676743),(1687,56628204609558),(1688,8191327264454791561351),(1689,14026326024),(1690,121510263562405),(1691,4094124070),(1692,6912614447),(1693,60480052543575),(1694,60480052568151),(1695,6510190624),(1696,1148550411231879313),(1697,1144032512986611838),(1698,311992929976338370547801489474),(1699,309519165997544756919495245870),(1700,121502545084448),(1701,62129185644621),(1702,5838782483),(1703,563017029335531597),(1704,1013408883009814544),(1705,98966181019700),(1707,7969961814929628725395),(1708,53332488618001),(1709,6510313489),(1710,8389402641),(1711,1080943081916432416),(1712,1139543212245295273),(1713,1148557008704381135),(1714,123155436830816),(1715,110016824881920224040419396),(1716,563003286044188752),(1717,9408852905719624155286),(1718,62127776063527),(1719,1076487318427402390),(1720,2515298598550835422096582739853378),(1721,68727664771117),(1722,152837888032786),(1723,62129655357488),(1724,69823657410009289765052548),(1725,1548336),(1728,8523726870),(1729,2576128491667288936085707345477676),(1730,5132071149981424160061994871103650),(1733,1652857348336697348),(1735,222108462686240),(1737,1134986279256858705),(1738,1193490186344906756),(1739,2028404386586195586886435954900998),(1740,62129789739056),(1741,1008926177124515936),(1742,262470492037476332790507159556),(1743,53332153065540),(1744,56631627538473),(1745,549710667369995814319500083332),(1746,51682885648463),(1748,77380587593335930254393517),(1749,69826572509271),(1750,8560329705974398263431),(1751,26391030702085),(1752,119687567288493311217205314),(1753,9335065932723052249140),(1755,8744770122914773704864),(1757,8117526774614708363397),(1758,54407786769205916978675764),(1759,140200551743650),(1760,9076870067985174806567),(1761,9076870068535266394151),(1762,563003286044237904),(1764,13356277840),(1765,9408915964910768808070),(1766,1148550411634647206),(1767,135256373731543),(1768,9076870068535266394247),(1769,722987208006830026910370938884),(1771,1112492474403037317),(1772,8389492795),(1773,310770916827136005),(1774,61029808365618),(1775,56628070391816),(1776,563000534983155748),(1777,7584096350),(1778,139648111247486),(1780,7181320242),(1781,9445881521099197178046),(1783,126455716831366),(1784,6308945939),(1785,62129655373895),(1786,67623992074276),(1787,972878685320413331),(1790,29140078370836),(1791,247607957346947703477079523334),(1792,69826572435503),(1793,1450109),(1794,6789217039383924580437),(1795,9371945897974813687943),(1796,7305658333200229924999),(1797,13355507753),(1798,1148550411634647238),(1799,262474119626695511910847709250),(1801,483366),(1802,10773132750418941878293),(1803,1842030525804879918),(1804,68726255476821),(1805,68723033800724),(1806,8707908163813708046500),(1807,14832099453),(1808,6912786473),(1809,2535563670948496279326199804018734),(1810,3173137246292539392004),(1811,56631157776425),(1812,6912925737),(1813,1319612968828518444),(1814,68726725238869),(1815,1112492474403037348),(1816,14966317094),(1817,1643872141999194156),(1818,2150190454793806905467598824349700),(1820,454917444138770437),(1821,454917444944371744),(1822,572025879736983633),(1824,7583793193),(1825,32039854985043497655279648),(1826,68726725271643),(1827,68726724976693),(1828,2292174755704786923710474099212332),(1830,7584096348),(1832,13429788191944442880044),(1833,436895898468458528),(1834,2292174755704676234238832587186220),(1835,32040113293504824629076000),(1837,262474118076930293647676858374),(1838,262474117818675876615743135750),(1839,596755107654527193536763691024),(1840,6375989316),(1841,68726725247027),(1842,11207589910),(1843,46732801286149),(1844,277331515939669825596911108140),(1845,631425893485965109306351435924),(1846,77380144799410672119685280),(1848,633902377990552182424973082774),(1850,1044936280432255139),(1852,60480052314153),(1853,9482765963555997745204),(1854,335889),(1856,837766848812695697),(1857,262473513614020486333089488900),(1858,2400521),(1859,18777495598732707489532599266479063046),(1863,77078356138425126940483746),(1865,8228243265655498244148),(1867,9003056068993060020293),(1868,74357498236005667501695111),(1869,8892407130847169839230),(1870,633901773564567401644704571412),(1877,130299711848489),(1878,14942245543610643791878),(1879,26391030841351),(1881,9408979020804250837154),(1882,7969714098256210960517),(1883,4990044759108960896439840886964374),(1885,1044962115666583639),(1886,116562259910788),(1887,633901773675297423283573186764),(1890,1153060608063275196),(1892,9335047913926496157736),(1893,8117540287062857785477),(1894,62125964075040),(1895,3154452512),(1896,1157564208629399648),(1897,8191286718314249896081),(1898,8301967182756507205777),(1899,9335065932723455115348),(1901,1148540514217656372),(1902,222108462850094),(1903,32989308690452),(1904,68010121088617062100770900),(1907,1031444175731146949),(1908,14315123807345938309124),(1909,1031441426817859781),(1910,9335047913926496256052),(1911,7674732831760427630725),(1913,92368641335345),(1915,1008923424519667808),(1916,1013431976714764496),(1917,7674566190327542120583),(1919,1139543211977121952),(1920,139104395993301),(1922,9372085527155850346583),(1923,9335137998565105508516),(1924,76473819383094722090934476),(1925,116557896908833),(1926,56628405936150),(1930,75566940622994009411387555),(1934,1035951066040410153),(1935,77380661420846272550281435),(1936,1139543211977121937),(1938,1153061708514320559),(1941,55531914207237),(1948,60480052510807),(1952,515036255277526834930159779856),(1953,633901773527669425848832401617),(1954,65894242622850078675615876),(1956,77380587593326032837787810),(1957,42540427933790804372825411950757920852),(1958,5192923329040604212024716090114132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b9c4eac4ed08e1 0x1a8c5fb849093bb 0x36124efc67b0d0a 0x5d45c94a0f8b66) (w 0x289e2e886cc9433 0x414674813b0659 0x293617e832c946f 0x293e4ce83111c45)) (q (w 0x29761a6834f0919 0x13140f58d330ab9 0xbe2534c6cb066e 0xb946c18a6b828a) (w 0x187c377878c94db 0x10ac4c74a718c0a 0x1d743ca85ea931f 0x108e2118aa88bd7))) (q (q (w 0x2a3635486a71a8d 0x210254acbd311f9 0x339254cc0a30066 0x1d7a554c52f0a52) (w 0x1d4a556c8050066 0x63451f4aaf9c26 0x17b47834a3f8322 0x165c3318f2a9583)) (q (w 0x26c45388b57017a 0xabc4ad88b111ba 0x5c008801b0336 0x169430287db0f9a) (w 0x2b0e0c681910d42 0x1f441ff81e91805 0x199c331845305d2 0x6c65f8a7104d2)))) (q (q (q (w 0xdd42d280170022 0x6440c686a10b52 0x15ac56187c90d2a 0x281456087870fc6) (w 0x1a842d285a90456 0x6340c887e90f42 0x5c008801b0316 0x9e4415801e9587)) (q (w 0x444878e750102 0x9a2415c01b002e 0x1f42487c4530d26 0xbc43d3890f193e) (w 0x32fc53886671056 0x8ac3f18a051586 0x1e8435085a50b52 0x6c00887e10fd2))) (q (q (w 0x20ae0c68191002e 0x84c1788ca10f4d 0x7c0c6818b0102 0x5c008801b12f6) (w 0x1c0c24e856294e3 0x105c0b887d50a3e 0xa44621833d1b32 0x1fa43d08a710ad6)) (q (w 0x1f4400b801b0022 0x187c35987df121e 0x1a842d286051056 0x6343f087e90f42) (w 0x6c00b80110322 0x1f1c32787d69057 0x1f24148898306a6 0x2b1419b899b133a))))) (q (q (q (q (w 0x1f5a538c4c5063a 0x3af44cf86010b0e 0x29c42ae84170872 0x89428f849d0302) (w 0x28141ba86bf0316 0x25ec00f85a90456 0x169430287df0fa2 0x6c0c681910d42)) (q (w 0x1f5a502c0170022 0xb1c320839f180e 0x28143ea818b084e 0x29143ef85a906ea) (w 0x169430287d111c6 0xb1e0c681910d42 0x32d42738ee706e5 0x322c4638a390d36))) (q (q (w 0x3f417582af0f92 0x5c008851f139a 0x231e24d845308ba 0xe9413c8bdd0f8d) (w 0x62c2138d991886 0x231c3ea4a05831a 0x1e3452287df140a 0xe2430282c711c6)) (q (w 0x1a842d485a506ea 0x5c0088191031a 0xb1e3ec882b0036 0x6440c68017088d) (w 0x10340a0816a888f 0x5f466085a7077a 0x3aec30285010faa 0x6440c688e305ca)))) (q (q (q (w 0xccc00d80170462 0x1f4c223869d0fc6 0x8c4115882b058e 0x10cc00f41418fb2) (w 0x1f7c384898f0ac6 0x6c2d885af0ad6 0x11c2163c0170022 0x19fc16383731c3e)) (q (w 0xecc3f080110ce2 0x1572163c49f0dd2 0x16b420084479c3e 0x1f540be849f058e) (w 0x63417285010a12 0x1f8405187890322 0x5c008801b0fd2 0x351c5e98a28858f))) (q (q (w 0x8f4174825d11fa 0x199c33186a7066e 0x1f3418886cb0d9a 0x6c3f487e10fb6) (w 0x1212415c011002e 0x2bca463c44d094a 0x2cdc72a4a05879e 0x16c42d987870fbe)) (q (w 0x4400d8b710f8e 0x1f6c3e68775002e 0x174c31f8a08948b 0x1c140bb87d48c7f) (w 0x174431f879b0cba 0xce413c8a4512de 0x1da4051831d066e 0x231c3e68a050eee)))))) (q (q (q (q (q (w 0x1e3434e85ad06ea 0x1f840c681910fb2 0x4400d80170fd2 0x16b4200882b0fb6) (w 0x6440c6878d0d3a 0x1fa43f0831d0fb2 0xfb4008801b002e 0xb1e0a087d9058e)) (q (w 0xf4c52282b514d9 0x143419c8aff047a 0x1bc419b86c90a1e 0x1a743f186a51176) (w 0xc7416383930b5a 0x6343e987e90fc2 0x1f643ed87cd0322 0x50400d80170022))) (q (q (w 0x14044938490858f 0x126c229847d05ca 0x5c00d80110f12 0x36c63487a68c7f) (w 0x2edc2798cb502de 0x114c31f87e10d26 0x6c00887890936 0x1acc487463f802e)) (q (w 0x18fc627878c9057 0x5c00d80110f12 0x1f2409382e28c7f 0x1b2c182831713d6) (w 0x19cc34286a3116e 0x251a45bc18b031e 0xe7c038806f0832 0xd6c58a8c031306)))) (q (q (q (w 0x18dc2d98a290ad6 0x135445b86f50e1a 0x1e341ba87db0a72 0x1a8451f83890c7e) (w 0x5c00882c70fb2 0x22de35f81410036 0x3af44cf858b0fad 0x29c4514c55d082e)) (q (w 0xf143828db70fbe 0x5f400486771152 0x22dc3ea849d180a 0x11741ba81910316) (w 0x11f4493878d0a66 0x1a8451f83890c7e 0x5c00882c70fb2 0x3aac2b548b78036))) (q (q (w 0x1f5c2d886910b16 0x109c1cf899f06a6 0x212438087d50fbe 0x14cc45b87e1128a) (w 0xdd40c8818b0f1a 0x1a8451f83890c7e 0x6c00b81410fb2 0xe7a45bc2c70022)) (q (w 0xa44213864913f2 0x16bc348856b0fbe 0x5c008801b0b62 0x2dda4fcc1910316) (w 0xce419e8ecf0476 0x359c4c185410a76 0x1dd42d987930ad6 0x109c20c8b510f36))))) (q (q (q (q (w 0x27e43c3835b073e 0x5c008801b122a 0x15063f087db0f9a 0xf142788db71451) (w 0x30140be80090cee 0x15043ea849d0a42 0x6440c580110fc2 0x11741c483750d42)) (q (w 0x1c2475e83be8f27 0x62c00885af0b16 0x232c28843bf8322 0xefc3c38e191197) (w 0x11141e28d4f1b6e 0x30140be80090cee 0x5c00d87d5093a 0xe2435087db0f9a))) (q (q (w 0x11f4008892708ba 0xfec5cc85010d7e 0x1e4c35288e305ca 0x11f449388b70dd2) (w 0x1a8451f83890c7e 0x440a082c70fb2 0xefe28f8848858f 0x291a31fc4390ab9)) (q (w 0x127423e8011124e 0x174c2d887d68f27 0x212662186410f8e 0x1e4c3ef87d5084e) (w 0x6c471878d0c3e 0x1e4e30280170022 0x148424780fd1b01 0xf1c3ac48b7893a)))) (q (q (q (w 0x104c1c383c50ede 0xccc4568c2f00aa 0x1f6c3e682310456 0x150424b84590036) (w 0x243c28587d1124e 0x2a5c37786f3122a 0x22dc3ea847d031a 0x16743c987e10fc6)) (q (w 0x18140a0859f0fb2 0x140400b8011058e 0xb1c30287e30de6 0x157c1ed83c48457) (w 0x12740c089090ac6 0x39844e843c58e06 0x1f6c3e68de30827 0x1e1c2ea86e908fa))) (q (q (w 0x1f1c32087d90b62 0x4400b84271886 0x1e1c1ad8abd0036 0x109c62187c70b62) (w 0x7c29983c50faa 0x20ac3ef87d112f6 0x1f84115861f0c56 0x181400d80110f26)) (q (w 0xb1c2ce80170b3e 0x3c5200fc7d90282 0x162c77383690d72 0x15ac14886430ba2) (w 0x4400d85b10d2e 0x8ae0c8818b002e 0x190c4b786a71489 0x8ac3c385d3142e))))))) (q (q (q (q (q (q (w 0x1f7c42484210836 0x4400d861f0c56 0x8ae2ce8605002e 0xc7411588e30fc5) (w 0x1fa405187e10f12 0xb1c302801f0fa6 0x5c008801b0282 0x249c478401f8fb2)) (q (w 0x5c00d80110f42 0x8ae18e8ae48283 0xb1e23984c50d99 0xf160c8818b1c39) (w 0x127c0b98a69052d 0x1d8c3ea833702e2 0x1dd4280850916de 0x184c3088b77140e))) (q (q (w 0x34f44918a250bc2 0xf4c2e883c50f0e 0x1a9445d86c9118e 0xc741be87db0f9a) (w 0x1fa43f080a30f12 0x1506008801b002e 0x1b40f582110f8d 0x9e432d8417074a)) (q (w 0x1e6c19b818d0316 0xc741be85d10ba6 0x1f8469e8a250c0a 0x4400d80170fd2) (w 0xfec0b08776831b 0x19943538a35090a 0x63459086c906be 0x1f342b48d3d17a6)))) (q (q (q (w 0x1f8418e837d0fb6 0x4400d80170fd2 0x34ec4e08598831b 0x1a9c5028be30c6e) (w 0x1b341cf86010cc6 0x17441a983690d92 0x1f5c34b83c50b12 0x62c1128541031a)) (q (w 0xdf43ed87cd0322 0x1f84051831d0f12 0x4400d80170fd2 0x28242138d44831b) (w 0x1d543ce87670c36 0x121413083fb0eea 0x1a9c5028d3b0b32 0x1b3433186650d4a))) (q (q (w 0xdf43ed87cd0d92 0x5c3f487e10146 0x15aa1e2c0110036 0x18e43cd85b50396) (w 0x162c1a9839f031a 0x62c18e83c50ba2 0x1e243eb86970322 0x1f8400f837d0146)) (q (w 0x6c00b80110fd2 0x1f5424f8ef88a83 0x1214262853b0a02 0x165433186690d96) (w 0x162c1a9839f082e 0x62c18e83c50ba2 0x1e243eb86970322 0x5c3f487e10146))))) (q (q (q (q (w 0x16761be80110036 0x1cc463853b0efd 0x19a42b586cb090a 0x1e6c2cc85b50cc6) (w 0x18cc2ce86390a82 0xd4c1cf83a3079a 0x1a5c1e285d10b16 0x1f340c8818b0fae)) (q (w 0x1e2418e837d0fb6 0x6343f487e10146 0x5c008801b003e 0x127c14c8b6e8323) (w 0x178448287d5140e 0x1b2426288c70a76 0xc742c787cd0d96 0x2f4c69e80a30f12))) (q (q (w 0x1f8431984170ad2 0x4400d80170fd2 0x241214cc50106fa 0xf162c786a50d4e) (w 0x231c2f08b771209 0xf1436586c90532 0x163c3ed87cd0c66 0x15a45e9831d06fa)) (q (w 0x1f8469e8a2504c2 0x4400d80170fd2 0x63c1788be88533 0x25bc3ad43c58316) (w 0x3742ba81a10e36 0x20041cf802912a6 0x13c2dc83c50f4e 0x16dc31b8299074a)))) (q (q (q (w 0xdf40c6858f0ade 0x28c18e87db0f12 0x34f451282610f9a 0x1fa43f0801f0322) (w 0x63600b80110036 0x6461a98575058d 0x114400583830ee5 0x1f342b884a70186)) (q (w 0xe7a061c5690fb6 0x23f414ccbe306f2 0x30c18886cb0d4e 0x36c0c881a31642) (w 0x2f4c4a9883d0342 0x126c3ed87cd063a 0x1e241578bdf0ad2 0x6c00b80110f42))) (q (q (w 0x31a406d8b848187 0x114c06187e10d26 0x1e843c4856f0936 0x7c00b801b0022) (w 0x1a8c34f82688187 0x131445d86cb0f1a 0xc7441e80db08ea 0x443c4849b08a6)) (q (w 0x1f52134c0170036 0x36c65482c798d6 0x9a43f08c69062a 0x443c4849b08a6) (w 0x1f5c34b80170036 0x6c3d087890186 0xcb2061c0170022 0xb8c2e787d509de)))))) (q (q (q (q (q (w 0x1f24645869b02de 0x63c11287890186 0x6c3d082310316 0x123a061c0170022) (w 0x42c29082259c16 0xb1c00f8231893a 0xbc42b58269860a 0x62c0c782e305c2)) (q (w 0x443e4818d0f42 0x2c3a0c7c01b002e 0x50600f814106ea 0x72c7108b471281) (w 0xb1c0a0878c858f 0x9a44f581270226 0x443d0801f0396 0x1862093c01b002e))) (q (q (w 0xcdc19c827902e6 0x1f1c17889eb060a 0x2eba093c7c9024e 0x1f843c3814189c6) (w 0x49c34a869905ae 0x5c00887c90186 0x30143ea41278036 0xba2134c7e11c0a)) (q (w 0x1c5441680c18182 0x2f4c1c08777128e 0x15a43ed87cd1c32 0x72c71c8b8114c6) (w 0x15a413482f10ad6 0x1a5434c87e10f0e 0x49c0c786710cee 0x5c008801b0f42)))) (q (q (q (w 0x7c3e4818d0186 0x5e2fc858a8023 0x6e3598701145d 0x30a00fc6111195) (w 0x3a439c40c39942 0x42074c2af01c2 0xa5a008c18d0186 0x112c6ba40c38ec2)) (q (w 0x6362258462824f 0x22e20c7c4010729 0x13744b442698cee 0xe0e493849685af) (w 0x157a1e2c3230f4d 0xf6405c445187b6 0x157a2a0c37107ca 0xd4c5ff457189ce))) (q (q (w 0x167e4cd89ec8b3b 0x260419b461989c6 0x114c60247638d4a 0x131448885768eff) (w 0x42c48947938cd2 0x1f5e1a687cd893a 0x5dc6cd47d98022 0xed41dd83c10fb2)) (q (w 0x14cc24b47d98022 0xc543d347db924e 0xd343ed47df8602 0x4434f847d069e) (w 0x24745a48d808fb7 0x303c6cd48018c0e 0xeec1da87d9093a 0x1e32415c0110782))))) (q (q (q (q (w 0x124c07e87db16fa 0x20ac008834f069a 0x24743d148498a02 0x140442488b78d42) (w 0x1232424c7db0f1a 0xd3c1a6882b116e 0x21243ed878d0022 0x127454f8d9a9057)) (q (w 0xa2c24788fd0f12 0xcf407e83f50fbe 0x2f7c17585950672 0x2d5c3338663095a) (w 0xd043c18607114e 0xed43ec834d0696 0x212400883c10776 0x1f663ed878d1056))) (q (q (w 0x11f41a7834d0705 0x1a843ec87a28707 0x1f6600888490706 0xe0a3edc49b091d) (w 0x141c47e43838a02 0x151c12f84d90992 0x132632086490a92 0x273c19081a11be9)) (q (w 0x113472284848fbf 0x127c51c83c49057 0x109c2818542878b 0x134436583c51b36) (w 0x1e241a7834b0d4e 0x2dd43f4878b0146 0xf041da83bb0fb2 0x35b40f743c58022)))) (q (q (q (w 0xbd42b58d4704fa 0xd243d1866f0b62 0x64c504837d08fe 0x1a5c289858b0ed2) (w 0x17442ec85071b62 0x1b2c36385431682 0x1e0c1a886371372 0x28c3c4834b0682)) (q (w 0x1f645ba87e90f16 0x441e083b50776 0x1e2c26e8427078a 0xeec3ec8b750fd2) (w 0x9f600883c1076a 0x1a5c3c38323142d 0x1e9c3f4878b08e2 0x9f46cd849f1472))) (q (q (w 0x2dd40518789069e 0xf041da83bb0fb2 0x24a2424c0110696 0x28e43d38849098a) (w 0xd2c13e8d9b093e 0x1e2c0518789069e 0xeec3ec8b750fd2 0x9f600883c1076a)) (q (w 0x2d0434b81f70b15 0xc8c36685d10ba6 0x28c3c4834b06a2 0x1f645ba87e90f16) (w 0x441e083b50776 0x13ea0fbc27d0cce 0x3dc23c8849893e 0x7dc3d3869b1472)))))))) (q (q (q (q (q (q (q (w 0x28c3c4834f0696 0xeec3ec8b750fd2 0x7de00883c1076a 0x36922bec69b0af9) (w 0x97c26488fd0a7a 0x15e432086490342 0x366c3c3842709b2 0x11cc23c849f0d2e)) (q (w 0x198c1e283410f06 0x9f436086a90cca 0x15f43d387e90f16 0x28c3c481f7098a) (w 0xed41dd87d916ea 0x441a5834f0782 0x1b0c2be87a719a6 0x9f433381f7098a))) (q (q (w 0x1fa43c580a30f12 0xed41a787d916ea 0x441e0834b0776 0x14940be809c83ef) (w 0xf1628b8cc684fb 0x3072264c6650911 0x1c0c36a453d8d36 0x80430688da8af3)) (q (w 0x183420d8c428d83 0x351c19286c88d87 0x3cc3d046d58eba 0x3dc61048b781da) (w 0x127c1ad883e91b7 0x1f403b87a091e3 0x1ec03f87a0921f 0x327c07389189223)))) (q (q (q (w 0x24a64dd8a909233 0x25be219843915b1 0x1a5434386d105bd 0x172e2e584608da3) (w 0xe324c0c5070ee9 0x15fc23b438d8712 0x26ee0238eca8aff 0x4b405780ef1275)) (q (w 0xa4433c493b82f6 0x4cc04f812e8cf3 0xe409a409f9bca 0x27e0be809f01ea) (w 0xb324e0c2af1265 0x273e18b8de1135e 0x273c44a8d271951 0x275456c49cf893e))) (q (q (w 0x114c28e85171dce 0x237447c49d58d2e 0x27e60c989eb81b6 0x6dc09687791455) (w 0x5f40b6813b0362 0x22940c989cf102a 0x10343f18c8d196a 0x3b9c1c5878d01b2)) (q (w 0x1a04247847509ce 0x11c6a189d50922 0x1a5c4fc849b08ee 0x1f12206c84f08a6) (w 0x5c42a4842902f6 0x350c23a84c5025a 0x114c24d8477008e 0x21b442789f90d2e))))) (q (q (q (q (w 0x12cc53f4779881a 0xdd432d848f081e 0xe8c13c8893082e 0x1ff40fa8a9d074e) (w 0x15fc65a84750326 0x11c6a1858106a6 0x1a5c229849b08ee 0x1034436884f13f2)) (q (w 0x1f122bfc77900da 0xd4c2bf8081167a 0x1a5c229849b08ee 0x1034436884f13f2) (w 0x3b9a206c77900da 0x323424984b30812 0x123a204c6a108a6 0x362207c40b081e))) (q (q (w 0x3a645dc457f8d0e 0x1a841c489f08b03 0x273e1918de08ef3 0x126c23b49d5898a) (w 0x20544ea88950d26 0x10c02384530326 0x275424d89ba93ab 0x27566a180470602)) (q (w 0x1a6c47c849b1709 0x103422981bf0582 0xbcc09849f1909e 0xc0402180390936) (w 0x213c4ea89f1008e 0x114c33888de93ab 0x237e0238453170a 0x28643e280811275)))) (q (q (q (w 0x70444a8501048e 0x1a6c34983e50922 0x21b45c283730ce2 0x350c023845311be) (w 0x10344fc849b008e 0x2eea0e0c9d5109e 0x36c70d440d8d36 0x205246fc19311f2)) (q (w 0x11dc262869b139e 0x114c0c988df08e6 0x39b246fc84f0382 0x27ac23b493b89da) (w 0x64c46f88950d26 0x70642781c108a6 0x237e121823d067d 0x706427849b0381))) (q (q (w 0x186a206c4570819 0x176c36649cf9b16 0x127c04f4325864a 0x34443e28d0f10da) (w 0x23e417881af1bca 0x22540c989c1102a 0x213c0e0885f0066 0x36c16688f893ab)) (q (w 0x2ac444949eb8326 0xfc447e49f18ffa 0x34fc0e38cfd0622 0x12124fcc4dd0a92) (w 0xf3421783ef07e2 0xe945408aa49433 0x23f42f383770ade 0x2fca514c75d0f2a)))))) (q (q (q (q (q (w 0xe9c0dc81b700da 0xf1c5e983d110f2 0x2dc43be8a191452 0x1b3433186a7102a) (w 0x1b2c6f0899b0622 0x9e40c9883b111a 0xa3c3e2828504f6 0x94413b43d18ffa)) (q (w 0x9de4e0881484a3 0x94405c80771516 0xf4426289bb08e6 0x21b424f8181087a) (w 0xa143e289eb13f2 0xcfc13c828f04f6 0x27543fe89f10c6e 0x20ec44687e3063a))) (q (q (w 0x217c01988950326 0x6fa128c84f0382 0x6fe54584750d2e 0xf4213bc2f104ed) (w 0xa4426284e712de 0x115c07781f5037e 0x1b401c80770f1a 0xc743fe81930fc6)) (q (w 0x21b424f8033112a 0x91c01f808c837f 0x25bc04b80b70162 0x91e27684e715b2) (w 0x31940dd80911789 0x4b407780f70f1a 0x6fc12389bb1bca 0x5dc3e2886d093e)))) (q (q (q (w 0x70442f884f02e6 0x27a0dfc25102e2 0x5dc436849f04ee 0x6fc01988950326) (w 0x70442f884f04a2 0x6fe1e48366813f 0xa3c0e0c31d19b5 0x118c1a98e9c848f)) (q (w 0x145c004425188ca 0xf262908da284ef 0x15221e8c705163d 0x124a3f1c4d516ca) (w 0x33f4409496f820e 0x2124eac47d155a 0xc740ab86cd048a 0xec439f87290272))) (q (q (w 0x35744ea85030a7e 0x204c20c84dd0622 0x1ffc406847d155a 0x1cfc09c8158848b) (w 0x15ec1d8802d0056 0x28b2015c35f1b3e 0xac122415989ba 0x55a015c80d0ffe)) (q (w 0x37c205fc15b017e 0xc1ea80bf0a7e 0x10641d887290056 0x1a9c2ef85e102b2) (w 0xc4436586cd0cc6 0x202440687ff1aba 0xf6c672400389ba 0x3312015c4b30806))))) (q (q (q (q (w 0x139c67240bf86d2 0x10e42198ce482b3 0x43408387a682b7 0x4440878a5c848b) (w 0x39b46724111991a 0xf564848a151b66 0x1786218843719c9 0x1ca62af85650a2e)) (q (w 0x56239fc3750f99 0x12643948a151276 0x296c11c8b1882b3 0xad42cb47298bae) (w 0xa1e143864893ab 0x3a4a4f5c9b91011 0x161c6638caf0bde 0x9140dd87a70cfa))) (q (q (w 0x11dc0c380f501de 0x61e22986970936 0x19f634b89dd19c9 0x33c24884bb0d1d) (w 0x34c34740cb8196 0x11d423b84b70812 0x1a8434b84530196 0x1a841c640cb8ada)) (q (w 0x3b9c2f781e0819f 0x4f42bf84c281a7 0x11b42358ee70a56 0x174416b438d88a6) (w 0x1a5c1cc85831026 0x16615e805885af 0xf1423a8c390619 0x1de433e84e704ee)))) (q (q (q (w 0xaf6350869708a6 0xafa186c00f0195 0x16b43478635045a 0x331c1c784bb1552) (w 0xedc3508453040a 0x81449887a6840b 0x1a5c22987c9061a 0x91424942058ada)) (q (w 0xafe35087a7071e 0xf9c2c5804301de 0x33947738cb508e2 0x15b434b8453040a) (w 0x10c1c48bb48087 0x10e24d86a108a6 0x201c16b810f0719 0x18dc2c7856f0932))) (q (q (w 0x1a8402c8815019e 0x36b40d987a708a6 0x10c34b85af1a42 0xb5a087c7c90ada) (w 0xaf406588071dce 0x18dc2c7856f021e 0x1a8402c8815019e 0x36b40d987a708a6)) (q (w 0x10c34b85af1a42 0x11da02cc7c90ada 0x126c07780cb1dce 0xf02065c69708a6) (w 0x3b9c12280cb175a 0x1a8422987c906de 0x7842f881868197 0x32a087c5af0d2e))))))) (q (q (q (q (q (q (w 0x33c02c810f0936 0xe52021c0430b5e 0x1b9202ccbeb17aa 0x1ad440380cb8b9e) (w 0x43e34b82731dda 0x1d7a0c3c31d1575 0xdca102c49d093e 0x11cc23a83d90d2e)) (q (w 0xe942d38a7c84e7 0x1004041820b03fe 0x105c0ad8ce5080a 0x139c0368015001e) (w 0x4bc096827307b6 0x115c007817d1aa6 0x3e051880301de 0x9ce556802b1269))) (q (q (w 0xf6c139849b09ed 0x9ce5568539077a 0x100413987cd100d 0x2a244034273955a) (w 0x9ce1398db3057b 0xe4a16bc66d1cc9 0x20521c6ce0d13a6 0x2e2421f439394c2)) (q (w 0x112c2cb82ec872b 0x1a8460244098cda 0x12d440180a3100a 0x11b61ed8ce509ce) (w 0x20242b6854b131d 0x287c32481c30aea 0xa4c03981f303ea 0x2a52149c8110fca)))) (q (q (q (w 0x1a9c3548283051a 0x174c4dc86490cc6 0x3c0d983ba8507 0x1a8440280a31006) (w 0x16c42d385a303b2 0x1ffc14188090ada 0xfb420b87c9101a 0x10cc3d78401080a)) (q (w 0x100421987af0526 0x105c2a8846d080a 0x9cc4098811098a 0x6ce13983db072a) (w 0x178425b8c7b0725 0x204c01584c50aaa 0x6ce15e81b304e6 0x63c033809102cd))) (q (q (w 0x13e424d810b091e 0x14e40d982730056 0x10d467284b902e2 0x131420b854907b6) (w 0x13d408587da80cf 0x19c22083bd0802 0x9cc1ed802b0a72 0x63c07d80ac80cf)) (q (w 0x34c20b3c7cd0216 0x12e40b340fb81f6 0xac2a881590bc2 0x19c40385550aae) (w 0x3ec0c740678366 0x3ec5f5839281f7 0x6cc01584c509ce 0x3ee2ab82731026))))) (q (q (q (q (w 0x25ea0acc8a90dcd 0x1ebc0ac88151506 0x33940ad88a5080a 0xf6c015855501f6) (w 0xe540d980671022 0xae139806707b6 0x19c01585510729 0x1eba015c27307b6)) (q (w 0x3ee0ad80679696 0x204c544880709ce 0x2014051880304e6 0x139c2f041678056) (w 0x200c0b38811057a 0xae01588050146 0x566202840102b1 0x5aa0b3c5d310e5))) (q (q (w 0x14e421f416b9b7e 0x63e31b83b7077a 0xa043ab87691411 0x1ffc18881fd0c8e) (w 0x176c2518417101a 0x20520d9c5d30bb2 0x201424c8beb097a 0x201c0d9837514fa)) (q (w 0x63e2c78803031e 0xdd453e8beb1009 0x63e0c789ee8367 0xc41d8828b179d) (w 0x2f4c60a81670c92 0x15a42e98b191642 0x105c40687ff1012 0x6cc1cf41678946)))) (q (q (q (w 0x127c18e8763102a 0x163c4018353082e 0x6cc10284708367 0x115401581670d2e) (w 0x137440341679006 0x28320b3c18f02ce 0x2054122848f06ea 0x18dc1de85170d9e)) (q (w 0x10fa0c7caad0b1e 0x63a0d9c3b7077a 0x18dc0d98acb0932 0x59c409818f955a) (w 0x1c0c21f41679006 0x23dc5568043105e 0xedc1de88030056 0xc744cc41b38d72))) (q (q (w 0xf0407a847306a6 0x12644e683c501a2 0x202426185d3087e 0xac3e480431552) (w 0x18dc22a83b7077a 0x1d2021c6b90d3a 0xe7c1d280291b2a 0x3240ec8d2b06ea)) (q (w 0x36c19b82f30522 0x1dc0848c13025a 0x4dc3ff849f0302 0x105c025831d014a) (w 0xac35c84550986 0x18dc1de8443087e 0x2960218805076e 0x1a5c239859d1011)))))) (q (q (q (q (q (w 0x3c1e08c3901ea 0x10fc18e80a5093e 0x20141db83bd0f92 0x18dc0d988130086) (w 0x200c22a81671016 0x1f34402400f8056 0x1fc17940438146 0x42c6678111025a)) (q (w 0x27b406d87c902fa 0x147c102869f1336 0xc7427188bb102a 0x1652052c0a3100a) (w 0x1b2c33186a703fa 0x29440583250622 0xd543ff804306ea 0x138c18e899b08c2))) (q (q (w 0x10c72688068087 0x2ba4366404389c6 0x2960bb84dd063a 0x38ca064c5011285) (w 0x34657b85e90c2a 0x3444a5860f1315 0x3462bb857b0482 0x2ab4102817d07a9)) (q (w 0x2c5c5f041379026 0x6ce5548c7a82cf 0x7f6295853119c9 0x1acc2a484c518dd) (w 0x9ce28f86ce848b 0x123a141c2b505f1 0x1e9a146c10b03fa 0x1a7c582429381de)))) (q (q (q (w 0xbe6312852f057b 0x6a41ae802d08c9 0xe561aa89a48727 0x1722067c5af019d) (w 0x1ffc57b850b0832 0x34ba1e2c6bf0c6e 0x1cd41c381a50206 0x1c6c38987710e8e)) (q (w 0xe7c01680510e3a 0x19b42258467074e 0xea42e684d316a2 0xffc2bb8241078a) (w 0x2af4556847d0ffe 0x1bb41fb839e878b 0x32e2202c50b0832 0x202438b83c50cd2))) (q (q (w 0x1ebc03b8efa878b 0x2bdc55f817102ea 0x2c8414c857b0482 0xf641f2880b0ad2) (w 0xdcc15f87a7078e 0x11c461c80ef06a6 0x114c24d8eed08ea 0x1ffc1e2880311ee)) (q (w 0x1afc31b8aad1012 0x201c73d813682eb 0x4de31b86bf02ea 0x147c2bc85e10ab5) (w 0x1c0455682051b66 0x17cc13486dc82eb 0x205438086b3155a 0x2aa402c4269826e))))) (q (q (q (q (w 0x1a7c1348ce50366 0x205438086b3155a 0x2bdc4b041b3826e 0x5dc2a4841f0832) (w 0x245c1818235046e 0x1a7c31b87ff0946 0x1f24585894d0cee 0x1acc55682bd0c4e)) (q (w 0x8de26b86bf0e02 0x258419d8abd15f1 0xc140bb85490832 0x8dc67285f30dc6) (w 0x1afc38087ff09ae 0x126c40187170a66 0x5d44038aad0366 0x6ce4048137102a))) (q (q (w 0x25842e58abd1859 0x15142a483f1083e 0x3bb4401871702ee 0x5d440381b3098a) (w 0x20243ff8137102a 0xe1a09bc6370d7e 0x5d61cf83a700a2 0x6ce28584190a85)) (q (w 0x157a11bc2550119 0x23f212ac5630056 0x1ca468b842316ae 0x22aa134c6070ad2) (w 0x3d453942bf871e 0x11d470f88128607 0xc0c3d380ef1952 0x126c22984910ce2)))) (q (q (q (w 0x3d4518433b8216 0xcee290833a8847 0xafc3f282c71015 0x114c19d810d00f6) (w 0x313c40a42c78936 0x3bc5c842c7858e 0xa3402d83750f4e 0x3bb427983030a62)) (q (w 0x126c03684530d26 0x42c70f88d6851b 0x204c24d845d08fa 0x122c249428d851a) (w 0x11d4239867106a6 0x32404d433b88a6 0x1e9c609805f0f5e 0x108c19d80ef0246))) (q (q (w 0x126c1638807051a 0x4da146c10b00da 0xb1e34984f313ea 0x14c416382e51025) (w 0x126c229850103fa 0x397a0fecc4f102a 0xce419b817304f2 0x18c5cc831d100e)) (q (w 0x1dec0be84fa80c7 0x3640968cb508ea 0xcee340867101de 0xcec3d38e1f1871) (w 0x19c435f86a500c6 0x201c4c887ae80c7 0x32a40b8817b098a 0x43a19dc12d08ea))))))))) (q (q (q (q (q (q (q (q (w 0xb1c09b8ce50bda 0x3d407787a71992 0x1f9403188130676 0x313c40a828d1c42) (w 0x202c338848f06ea 0x114c0fe84910d42 0x952031c10b0936 0x294403852102fa)) (q (w 0x2044627849b0e12 0x1242087c6bf00c6 0x24f423841fd8d42 0x152406484c506ea) (w 0x114c0bb8427181e 0x1a4c03188110936 0x2292064c10f1026 0x157440583d9031e))) (q (q (w 0x3014290817d0d42 0x13bc24d84530f9a 0x204c0648807192a 0x18e0318811021e) (w 0xcf2064c4ed19c9 0x9a46b8410f8476 0x2a0c21384bd1296 0x202c40687ff1022)) (q (w 0x1c045e3418f922a 0x253413a89448477 0x322134c6b30df2 0xb0c37740c989ce) (w 0x16c40d6428d8c0e 0xf941b841ad8ada 0x174c4af40418082 0xfbc31942c786b6)))) (q (q (q (w 0xbec12482668677 0x18c43b581be84cf 0xbee01882410aea 0x151a1f2c58f1209) (w 0x26c1cd87c313ca 0x64c01f803903e2 0xdac04483ea8073 0xe6c29a8c848737)) (q (w 0x1f0c0bb8545098a 0xe41718305065e 0x1934280886b090a 0x70c45a86530caa) (w 0x187c2d68deb0dfe 0x3e42de85b90c6e 0x1a3c22a84450ff6 0x1a6461140398d36))) (q (q (w 0xe6e0fb879a81f3 0x5a1f5c45912d5 0x1a640dc801306da 0x6e41b6858a802f) (w 0xc742cf44418d32 0x1fb2236c4e308b3 0x12d63f5848b8146 0x65634c81b70329)) (q (w 0x12de36f85530dc9 0x2ce04b84330165 0x160a25cc7950c61 0x258225dc6971dce) (w 0x129449c44c386b6 0x1bbc12f863b07f6 0x1afc57183370de2 0x22ec3528bef07a6))))) (q (q (q (q (w 0x3d41dd44f5862e 0x13b44b144f781de 0x3bcc66d451789ce 0x26ca2a5c31d0f5a) (w 0x2b022a8c051009e 0x154e2f681e11a6a 0xbbc17581eb1cb9 0xe9c502848300a2)) (q (w 0x24da0f5c3cb079e 0x22ec364864507a6 0x1a9436584a50d4a 0xf2e47182e507f6) (w 0x2cea16cc10905b1 0x272446245558cda 0xe243e6455794c6 0x25a40f586488aff))) (q (q (w 0xc2c4bf8d470842 0x143430789030ec6 0x7ae35286f107f6 0x7ac2cec31d0795) (w 0x204c40287ff101a 0xd645fa41eb955a 0x1d6c502871b12d2 0x1b221acc613140e)) (q (w 0x167e18d8337047a 0x120415a8ddd15d5 0x2ae40f3850d06b2 0xdf400285c305ca) (w 0xf346854359911e 0x169e5028969079b 0x2a3a2dcc4ef1dad 0x1a6c47f45c989de)))) (q (q (q (w 0x15e628c85788b9b 0xc7a2f0c17f1da9 0x1a6409f431f8316 0x17a624e88f0827f) (w 0x56230ac45b12dd 0x4467041598a5e 0x93e348824e8c67 0x283a2f5c5c10bd5)) (q (w 0x1a84088463b8cf6 0x19162e18b688223 0x872326c0111ce1 0xd6c2e5421d8da6) (w 0x194e34a8c528b97 0x1022074c00501d1 0x5dc29b4347868e 0x14de0f2898e8813))) (q (q (w 0xeac6f085d1194d 0xeae18b835308be 0x1ac2195c5c10655 0x117e32d85a504ca) (w 0x195638286b91e3d 0x1a0c4bc82650b49 0x149c63d467d8d3a 0x1b4e21884148d9f)) (q (w 0x19ba394c0130735 0x32c23b5cde91c1e 0x15b434c864f0362 0x81c12089528ef3) (w 0x1a9436a477b8642 0x88c52946d58762 0x1a9c25286ca8f37 0x10dc2188b408fb7)))))) (q (q (q (q (q (w 0x22ae0518842905f 0x107c72948d790a6 0xbd617a82ea91e3 0x117a47bc7071861) (w 0x1a840dc81b11d7a 0x16bc0f08c270ada 0x167c2cb48ff8d32 0x240e15b82b50cce)) (q (w 0x114629084511425 0x2874099805f0791 0x42c3e6849d02fa 0x28c01988448793) (w 0x10cc28e855c920b 0x24c64828854922f 0x19ec1d98c8108d1 0xfd43df44698d0a))) (q (q (w 0xbac48182ee8f7f 0x8b41544903800a 0xcc3f54227844e 0x6fc1d1422d8ff6) (w 0x28c42e42a9874a 0x127c24e8935909a 0x15c628d8570926f 0x158a49cc1590ac5)) (q (w 0xeb249ec55f07b6 0x1bf41d3474d8e9a 0x253602d8da29287 0x22824afc1cb0519) (w 0x352429e48a18396 0x105c21d886b190a 0x4d405c8b5f126e 0xa3c44887c302f6)))) (q (q (q (w 0x213419e82790522 0x11c01f885d0146 0x4d201fc0f30ff6 0xfa05cc93702fa) (w 0x3cc0bd812b0216 0xfc68c87c2807f 0xfe40981930ff6 0x4d449b817710d5)) (q (w 0x204c079803f02e2 0x10ee15682ea807f 0x2174051884d17d2 0x5ec09580fd0216) (w 0xb6c182832f0f86 0x3cc16087fb007e 0xdc19887c2807f 0xde3fd803f00fa))) (q (q (w 0xfe07980ed0f15 0x1c42198c59705d1 0x136c464453d81b6 0x303c2a485070a06) (w 0x21ac388c177084e 0x25ae44888371112 0x24dc0668c990171 0x25ac17880a3109a)) (q (w 0x1e6c4698cd492d7 0x6bc67d82db0572 0x1f845c6810900fe 0x25ac17880a3109a) (w 0x32ac5988cf091a7 0x142428383e51102 0x152426584db0a8e 0x20dc05c886b1b26))))) (q (q (q (q (w 0x207443b8637165e 0x5cc05182f112d6 0x132e4698d110f86 0xaec2e689a1146d) (w 0x2cbc42684cb1932 0x8d2265c2f10146 0x17344d082fd0f36 0xbf622b82bb0e3e)) (q (w 0xc0e181868d1415 0x364c6ac481d971a 0x2ac2a448d38f86 0x364c055c28f065e) (w 0x1fec3c580770f86 0x1f8426582fd02ee 0x154217ec06d0d36 0xc4c46e4551809a))) (q (q (w 0x1dc3c5431392a6 0x41c3c5496b80fa 0xccc2f0496f821a 0x2fc642813b11da) (w 0x32742fe84570e3e 0x4b421e896b170e 0x39f43fd433382fa 0x6dc171497f85e2)) (q (w 0x1c2419b8dbf060a 0x10cc29285e10ac6 0x103438f813d1dce 0x25ac5c384570576) (w 0x2244148897f0f86 0x1a6c17887fb0fc2 0x3dc49b817d025a 0x3dc49b8332881b)))) (q (q (q (w 0xccc73e87c28667 0xd92199c2f10ff6 0xbac30286d30cda 0x32146c080970a4a) (w 0x32742fe84ed112a 0x25fc3e1843d0822 0x3f45c6810b10ba 0x24dc34d80f70666)) (q (w 0x15d443b433382fa 0x19240fa8a210a6e 0xd9644880730856 0x21c23b84bf02d5) (w 0x27147778709044e 0x149404b8563016e 0x13b42738c8514f2 0x46c1b287c30822))) (q (q (w 0x22442068291171a 0x1fec3f0817d0666 0x24dc34d80f705e2 0x11542738c58810f) (w 0x38841ba8bc082d7 0x21e043886a844f 0x5f405c881d025d 0x21ac24f869b01ee)) (q (w 0x33464c4087810e 0x2e607b82f1026a 0x3dc023843b05c5 0x33607e8b8d0d36) (w 0x22046df80390b01 0x28d40da81b906ea 0x111434482e30912 0x11dc33f86850d1a))))))) (q (q (q (q (q (q (w 0x1a6c07b87e1019a 0x21744928895171a 0x21c05c80fd0216 0x2d6201cc0870b9e) (w 0x1a6c22b871f027a 0x364c0bc80aa819b 0x1b4066896b0f86 0x14e407b8039025a)) (q (w 0xe605c80870ff6 0x42c42e84cb006d 0x21c07b8117171a 0x136c4c040ab8072) (w 0x2e62a48547094a 0x21a066c1c711f9 0x3dc26587fb0eca 0xe601c817b0f86))) (q (q (w 0x1f840988c3d1299 0x12cc5c483010156 0x21c29c845316b2 0x21740b7869b01ee) (w 0x38843fd413d8072 0xdd4440813d05e2 0x12cc0aa848f0d42 0x21740b7845316b2)) (q (w 0x1a6c07b80ab0072 0x33201cc0870a72 0xc2405c827b0832 0x2b346c78d3f067a) (w 0x20dc444817718d6 0x1fec043849b10ba 0x364a055c03905e2 0x4ac05c80cd82f6)))) (q (q (q (w 0xdc5c682fd1b1e 0x222426581770ff6 0x126c42e80f7106e 0xe601c80870156) (w 0x14f43c584451689 0xa543e18cb301e6 0x85c10685b51122 0x28c42e810b04f2)) (q (w 0x32640d88039109a 0x2f442a440878b56 0x135c0bb8bf11a7e 0x20dc444853d0892) (w 0x2ae01c884d0146 0x21c16d8a410255 0x42c2d581b11932 0xe442680a310ba))) (q (q (w 0x2af45e689d0810f 0x5e437e88f10a8e 0x32cc3e18d93010e 0x222458e810b0156) (w 0x2134051885d106e 0x2f3472140878072 0x20dc44486fd157a 0xe442688f10ff6)) (q (w 0x1c7c09d88348173 0xb6209dc2bb08b6 0xfe44f0413d82f6 0x7cc05483a5098e) (w 0x364c14780730a92 0x4ec3c5813d0f86 0x23c405c856f0d32 0x1a7c04380370ff6))))) (q (q (q (q (w 0x28c42e810b0dd2 0x2ac0bb8039109a 0x42c42e40378dd2 0x21e01c884d0146) (w 0x3412054c6731751 0x57424840ab8cee 0xaec38f82e10ce2 0x28c42e81311932)) (q (w 0xbc40558039109a 0x2134051885d0216 0x355c64c40b98072 0x28c42e80b9026a) (w 0x2e61788039109a 0x32646c985ab1285 0xe4426806d0102 0x2134051885d14ae))) (q (q (w 0x2ad209dc2f10072 0x21340b88cb31b26 0x5e6178813b0072 0x1274435813b0232) (w 0x2134051885d0172 0x25bc0bc40b98072 0xe442680a310ba 0x49208cc0b9035e)) (q (w 0x25bc08c886b093a 0x28c42e80b9035e 0x2e601c884d05e2 0x135c0b880cd0a91) (w 0x21aa066c039109a 0xbc409080cd1912 0x2e407980ed0f16 0x127401b886a819b)))) (q (q (q (w 0x3cc4b780cd0266 0x2e40768c9905e2 0xe442680a310ba 0x11242258342806f) (w 0x14f423381b30233 0x21ac26b8037112a 0x12c0668133093a 0x3b44b78c990f16)) (q (w 0xbc405c80db01e6 0x2134051885d1112 0x46423140378072 0x135c43540b988ce) (w 0x28c42e8133093a 0x442066c039109a 0x21ac440849d0a42 0x1cc14787651bbe))) (q (q (w 0xe3c70441198fc2 0x25040e181cb1102 0x232090c0a310ba 0x2dc057822307be) (w 0x14040488c4b12ba 0x1f0c4b5810d0242 0xdc3fd800d0232 0xe442680a310ba)) (q (w 0x110208cc895002a 0x10ac43b88910bde 0x1f41d28c030f86 0x1a24642812d00da) (w 0xe24248800901e6 0x388444086a1191a 0x21743f0848f06ea 0x213401b87fb0146)))))) (q (q (q (q (q (w 0x10ac3e141218072 0x16bc05d889112d6 0xe8c1f988770686 0x222403683a51806) (w 0x16942b68876824b 0x1a8430281251806 0x49603680a310ba 0xdd42d686890925)) (q (w 0x2204350812d024a 0x14c0e181cb0c0a 0x2df44a086f30d56 0x217409085010de2) (w 0x1fec08c803f0146 0x225401c884d006e 0x5dc2858e568233 0x21ac090c91517e2))) (q (q (w 0x20dc4448119093a 0xdc3fd80a310ba 0x42c44a8039109a 0xe442680a310ba) (w 0x49626b884c8233 0x3941ce859703e1 0x12ac55e839301be 0x1dd426187450892)) (q (w 0x109c13d8b030eae 0x2b346c783090832 0x31ac2a488f1067a 0x22245f884d702ee) (w 0xdc3fd82c1106e 0x4ee4358039109a 0x1274083845b14b1 0x1b41488dde820f)))) (q (q (q (w 0x1bd4440812d116a 0x33242078389007e 0x291c28f80370ff6 0x12740438a590d0a) (w 0x217408c813b0d3e 0x5e601c884d0146 0x20c601844110ed 0x4b4698806d12d6)) (q (w 0x29643448107006e 0x32146db8a4706ea 0x1a7c043827702f2 0x217424e81190a3e) (w 0x4ec01c884d0146 0x33416a858a806f 0x118c02f887706a6 0x36c01f882d08ca))) (q (q (w 0x111433b8a47006e 0x32146db8a590d12 0x1a7c043827702f2 0x217424e81190a3e) (w 0x4ec01c884d0146 0x21ac26b88d2806f 0x213401b817d02f6 0x136436340378072)) (q (w 0x20b41e989468073 0x35d201fc35b08ce 0x112422583b10e76 0x155c5b3405f8cda) (w 0x582041c7750f3a 0x107c1d2839f0052 0x20343cb87990eb2 0x21e28185070ffe))))) (q (q (q (q (w 0x1e446d886310071 0xe941cf802902c2 0x202c1be87ff101a 0x14ec04186c68053) (w 0x16643318029083e 0x155c30d821904c2 0xdf43ff880d010e 0x202c28185070a12)) (q (w 0x5f429382548053 0x24ec41282548073 0xa0419b40838e0a 0x1ffc36586cd151a) (w 0x21e26280c907da 0x267c1fb89471971 0x1bc2ea80631006 0x59430588731886))) (q (q (w 0x204c556880d084e 0x4660318aac819b 0x4ee55687c9199d 0x2aac40a8605077d) (w 0x201c09d880b154e 0x2ab40f280cd05e6 0x2ce2066ca651026 0x37040f8413b86ee)) (q (w 0x596795819d0ace 0x11ca0bcc9b705d5 0xa8c4ab41b586d6 0x86633b874c838f) (w 0x151a151c75d0971 0x179c71642d58832 0x309a16cc7950762 0x203409042fd8d2e)))) (q (q (q (w 0x2dfa090c8030ffe 0xdd40b2433380e2 0xa0b2c33300e2 0x2ab44098805063a) (w 0x97c2cd40038ade 0x1d7416c433384ba 0x17e02f898286cb 0x524233436b96ce)) (q (w 0xe4e26a87e306aa 0x19a41768bab0b31 0x28b21f9c66d088a 0xa8a1fcc4d5072e) (w 0x198c5ef86c71ae6 0x11841fc85990cd6 0x20340e583f31306 0xa8e40184d50622))) (q (q (w 0x19cc351898703c1 0x15b4358826d0dfe 0x20246de83530b5e 0x18dc401898308c2) (w 0xfe640a880b0c3e 0x117a206c35d0661 0x16bc2b68e0d17ca 0x594198443b8c3e)) (q (w 0x1744206843b1012 0x199422586c71ae6 0x202c30f83f90cda 0x205434f85330546) (w 0x1d7c31b87ff101a 0x1f9440184d50622 0xa8e40184d514c2 0x4da090c1210fc9)))))))) (q (q (q (q (q (w 0x1c046358305145e 0x48440a86b305f2 0x201c3af82a31026 0x17440bb82448243) (w 0x2024348842710e6 0x10c4094245819a 0x201c4088815048a 0x252c48a8408848b)) (q (w 0x200c3ff880d048a 0x1f9440381211022 0x49e33681268243 0xa1a122c6ad0505) (w 0xdf430e42838bb6 0x1dd43b4879d1412 0x307c28385031b62 0x2034324864104be))) (q (q (w 0xa1e213845d0ffe 0x15440388df11359 0xddc09d85071412 0x351c0e282ee8277) (w 0x11fc1a4848315d6 0x140c6d887691412 0x2034143813b1a26 0x109c3f2845d0ffe)) (q (w 0x13642ec89ee8277 0x383453e413b8276 0x18c001428786ea 0x3402001c8070242) (w 0x117c4fb85d10d46 0x15b470684010d62 0xa8e1c6869d0b5e 0xa640580291cf1)))) (q (q (q (w 0x18dc014861f0545 0x140440282870fca 0x122416b8dbc8053 0xa1c67e80291142) (w 0x18c40280031012 0x1f9440381210c6e 0x18c4024003902a 0xc40880cd0276)) (q (w 0xe09087e5100e 0xc0318cd11009 0x4644098121100e 0x20341b540038242) (w 0x6cc401847d0ffe 0x1b2c03189690486 0x200c31b83930d4a 0x201c03186a50d96))) (q (q (w 0x16c46e18d368053 0x183c6a386a10ada 0xa44088a8313d6 0x1b2c4b488e30c0a) (w 0x6cc00187ff0d4a 0x160a014c807122a 0x1a842b685a31b92 0xe52066c6051506)) (q (w 0x35c408cc6ef0cca 0x1ffc2b78691019a 0x204c48a80631006 0x17a066c811084e) (w 0x1ffc40688090baa 0x20440d9880308fa 0x4640c7405f80c6 0x17c06685b11506))))) (q (q (q (w 0x18c0d988030006 0x17e2e88029100e 0x49a08cc3c51025 0x4862f2878f0e66) (w 0x8f409dc243066d 0x15bc31b847d0242 0x200c014805f0232 0x178a090c80700c6)) (q (w 0x4841ca87550f1e 0x17c31b81190ade 0x6cc40187ff101a 0xa44038063122a) (w 0x2f458b834280bf 0x74415b83428233 0x159c08c82ef05d6 0x16d434883990b06))) (w 0x1184404849506a6 0xc406898308c6 0x46631b88131006 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,123157383282740),(2,67),(3,128108541542441),(4,9076798003793396162710),(5,1805979735667294212),(7,631416523499147807688284078132),(8,163),(9,119860593524869),(11,76473007717344430653874309),(12,119860593524871),(13,1148557009375502524),(14,119860593524883),(15,21103746043025966528323443807335579714),(20,67707778809088689195155508),(21,121510062096436),(25,16980287575),(26,62871669684270893737582734),(27,16912916604),(28,9445881507353825017908),(30,7584096273),(31,269902968825057839341090422788),(32,14228693133),(33,810716659987423284),(36,10133848102),(43,77078356138427322540498976),(44,631423777459952433327488295118),(45,999917878961578119),(47,67707778809088688121413684),(49,118211795648564),(51,810727106153422900),(65,631422266118183449405208920116),(67,557139818689078524026764623924),(69,262473816140654823666065154054),(73,277330607474187983474303238160),(77,6510329873),(78,122059683528839),(79,139649050722388),(80,74357719596934549868150792),(81,712789),(82,8389533793),(84,1130504673687797908),(85,950360688592978068),(86,67103352923392055109140628),(89,8301967175058919096456),(92,3911124121526621863942),(95,8449622214436684669076),(96,2550308883),(97,119687788433222472697184272),(100,8302030245798761365556),(101,9335178535360133824609),(102,326710289176062649514674732142624336625716),(103,1085494519158989007),(104,1416266118605875981992600955024808479214288954),(105,604187585475324561788092661965),(106,12081062043),(116,387356300754984966),(120,17614299425299583302709274226899599426),(124,8892375604550803300525),(125,68010121075090314998194228),(131,140202833797267),(135,4094009376),(136,8523395679932774629508),(140,40047537157712791539492957674537599028),(146,1135023662652203101),(147,152837888319571),(155,9335137994165380874292),(157,7315259437),(158,101165003055239),(159,8707894651364685815941),(160,828761845627920469),(163,77380661420849020725223623),(169,981902380739707084),(170,1108005919353659542),(172,9445881502405955821775),(173,8302016732799110881332),(175,761904),(176,1787976885251268612),(178,9076870067976784912389),(179,56631425908743),(180,32988905938981),(181,123709756711093),(183,120960709206197),(186,12027736550504988786756),(188,5839044630),(193,32039744250525963392458772),(194,144296340689158281091032394228289358675972),(195,1024017),(196,9408924972660920434886),(198,50583239294995),(200,534854477731978009061391564837),(202,9335083949869669720237),(210,10773132750418941878276),(211,10773348923201055662084),(212,10773348927599370608644),(214,1139537714687090857),(217,69825498677327),(218,8117540287063461625989),(221,810742502202318980),(222,633901773084911518939671339176),(223,11953940565911451246596),(224,8389001233),(227,1085469776657268881),(233,10847144907794660253702),(237,4706091022844227415662247502168201),(238,95668787273862),(239,126455515512999),(240,9003096605238333579460),(241,126455515504774),(243,6912925718),(245,7896017181307053064244),(251,80273342496881),(254,8523395679932775022742),(256,62128782958640),(258,123709622222900),(259,69827377856572),(260,572013784035156009),(268,74357977846845786507894990),(269,1548449),(270,636377653311096785366848798888),(271,9445872500154973249620),(272,262474119663534943666920865832),(274,8191327264454120103977),(275,8191327264450965479462),(276,4685950429614880342057),(277,69827377897573),(278,756672912958324776),(279,37936372719621),(280,123709487374377),(281,393237),(282,102266259734690),(283,112162870763652),(285,1148557009375371469),(290,69823015378970),(291,8388943889),(295,76473450461726243993059496),(296,633901773564567340621071032340),(298,77379554490087313092378676),(305,980481760485000033621063688206),(307,105016045478050),(308,633902378470275654318923940002),(313,77078356133924276428005582),(315,9076811514592278274198),(318,15101190279),(319,4026966057),(321,563012081197359145),(324,454910295165706260),(326,69826572509222),(329,7859123705255805616180),(332,56631426146372),(339,463918595744006160),(340,11953940565910712549380),(341,69825901346903),(344,6241558561),(350,9408979020804720935127),(351,8523368657784918950023),(353,67627347927078),(355,563012082606972948),(357,16107004001),(360,55531914371117),(362,53332622827552),(364,67793163363561775000773786327532978220),(365,846777897163456660),(370,8523849822),(378,4094124054),(379,16912310364),(380,1148557009375387855),(381,4132561611055247695909),(382,8892393620049025999012),(384,118211795779765),(385,604180029024666501374452768901),(390,571997517233665424539738456211),(392,8389361723),(393,3911007010341976834054),(399,9445872497403442348197),(402,68727060791341),(405,98964436107371),(407,53330340814865),(409,56629546852399),(413,56630687965263),(416,80273342496835),(417,32039855016569794759639046),(418,609136625549358371544742027314),(419,262468981064588178354757353476),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,124804368744580),(428,4686036005705455689772),(432,7181492262),(433,1237045),(434,170159794802593252241393799204344600838188),(435,11953940565911115702276),(440,116561924366468),(441,125358017388676),(449,74356870735914802328141919),(450,463926292795170823),(451,12027736550504854511622),(456,126458200178887),(458,53332018872397),(461,131951194325124),(469,70126146709430938404036629),(470,1103503968993730758),(472,15053020595190753755202),(474,923326993851793540),(476,50583239294981),(477,932334193106534532),(479,1148557009174143191),(480,986377388634980484),(481,6778429445),(484,1013428127484280994),(485,38388006963244342912237628),(486,7315497030),(488,77077913376038260135559344),(490,5192923329040788670459901453271092),(491,508962289404715020),(496,1153060606586691772),(498,2555860939762476901350322098241602),(501,76473634987712128990503090),(505,9076798001586788524070),(510,69826572378191),(511,55531914567716),(514,572024229395554372),(515,10000244789),(518,2150145888650161199391493543239698),(519,1076479072627450006),(520,604182749366145644165545992325),(521,311992929939422362203087994946),(529,990910679572619397),(530,414377898989232148),(534,9335178535351878426641),(544,8707894651364148945029),(547,68010268680583497577914493),(552,9445746394417134674080),(556,68725651447828),(559,4990069521537040652818874308886696),(564,9261301474976778084557),(566,8389304340),(567,62128917020713),(569,990910679573102740),(573,77380587570808037050065044),(581,117659019157544),(583,999917878962077846),(596,441403896880578610),(597,52232909922324),(600,572007736318550042),(602,117661972627496),(603,76473782561670216627724476),(605,71335183677961896652873934),(606,69827377897575),(608,139105066508434),(609,59380406648917),(612,67625804152854),(614,2535563671855448907461402672087084),(634,572025878998433845),(635,959380530956247174),(636,138553499295956),(639,216195324652363781),(649,623995533130310267332200071364),(650,12913288357382778961998),(651,8302030245798761267240),(667,9003092097782495125521),(672,64080337249461892902092932),(677,756683910624976936),(681,76473561187227784720392404),(682,5838888967),(693,756685010740740136),(696,9445746396066469290144),(697,490925348289396781),(700,1148557008301678808),(702,990909030104334517),(703,127008694264015),(704,74357498236005667501834391),(707,1062977070777794724),(710,3355828265),(712,4501505510174120886311),(715,262463237744544753136515039236),(718,4686036006255412953154),(719,8389607469),(720,77380661380308377741394082),(723,69827377602630),(725,125906229469331),(732,1139534415615606868),(735,1148557008301646014),(738,309517049787010576661472133124),(740,1139532216055480416),(741,55531511914532),(742,959370087072440467),(743,1548385),(750,8032148673972105493696688343695401),(753,13429788193594314358860),(756,1013429219948675141),(757,37480722248663321169739820),(766,8302021240249244057760),(767,8302025743848468381841),(768,1135039063399170220),(769,77078319244940828349309135),(778,1108004270018969747),(779,13503584177088541540398),(780,68725181480980),(781,13503584177088541343790),(791,34156250045216231369539600),(792,13429734148748914237484),(793,77380587638373577205080233),(794,1144046262788145326),(797,76473819441644812828483746),(799,68010268698602297154076817),(802,33854018585804027250196524),(806,77380661375799826956157078),(807,1040457421158785193),(808,815244450481340432),(809,633902378470167534939766292628),(810,1148550411634614491),(812,62871780490838325389951121),(815,77380661380308926557970608),(828,68727060471849),(830,631425288912419899384035377314),(855,7181475925),(856,74357719601440902301991080),(862,74357940935341591244529842),(864,572025879736737840),(865,69826572312617),(871,9445881521099398504673),(872,9482766002593493065876),(873,72846562295392469364818062),(874,21104030014092484674631916113218715694),(881,1153060608667254972),(883,9408812373322977894598),(893,1153061708313116862),(903,1751936540138848260),(904,508965038519410754),(905,1769950938648330244),(906,1787965337157812228),(907,1026919676791791668),(908,1751958533056086060),(909,1823994134176776196),(910,1842008532686258180),(911,7748447747163028619411),(912,222108932980768),(914,130298906443812),(915,3318029),(916,8855419053362740609158),(920,68010194893611054587854996),(921,3186967),(923,3252503),(924,3173137245742448033796),(927,15101255751),(929,3219749),(930,3252517),(932,3350821),(935,252559716987521837668862312452),(936,262470492295757778017409187846),(937,1769972931565568044),(938,14352044320389790793794),(939,1783483730447679532),(940,14499618272979467206722),(941,1819512527466643500),(942,1842030525603495980),(945,69827377897532),(946,6509895697),(949,2474706541639984282934696663859250),(953,14794766178158820032578),(954,14942340130748496445506),(955,14610298737421724516418),(956,70126220964851420994281604),(957,69827377405997),(958,3318097),(959,135255031472341),(960,3318111),(961,80273342496875),(963,1026900988382969956),(964,954843394345042004),(965,1134987379439861884),(966,1143994578694602878),(969,77380587354569825738973252),(973,16912982191),(976,963850593599782998),(977,1035908187637710950),(978,1008886589873487968),(979,810728206269186100),(980,9445872477612233072813),(981,30226355521101270649995270),(984,626473226745130295438434869281),(985,77078356138423477673042082),(989,6789194548878142374023),(991,69827377619015),(997,8523849825),(998,15101255878),(999,567041827846159105529970335794),(1003,8302003196159423725700),(1004,968354193227153521),(1005,68725852823612),(1006,9999654962),(1007,563012082606710829),(1009,563003285440143392),(1012,1139490979067232343),(1019,9335115478367811158180),(1024,7969961822622585856103),(1031,1153060607929049172),(1036,3557163040),(1040,77380144857964065217847501),(1043,59380540940373),(1044,71939609662750368669941926),(1045,563009333156831302),(1046,55531042127892),(1047,8892357587952733921380),(1048,9076820523440800456902),(1052,1148555906038276244),(1054,4026966036),(1060,9298154428528594690252),(1068,1148550411231920273),(1075,7584096297),(1081,62129655382057),(1086,1139514621721690274),(1091,68725584339004),(1093,3726679202636424126496),(1095,6912925703),(1099,56631157776466),(1100,69827176570927),(1101,563009333223923780),(1102,8523595859),(1103,633901771609009859601386586180),(1104,56629546786838),(1105,53330340872209),(1106,1035947775090065607),(1107,69827176570983),(1108,1153061708313116883),(1109,125358553464919),(1110,1007638),(1111,633902378470253129724186075168),(1112,434198),(1113,9445881516149313994914),(1115,963869836059918422),(1116,140202229817554),(1117,69827377725500),(1118,116558367064148),(1119,8744711522236567945300),(1120,1153060609405583580),(1121,1013428675763421320),(1122,60480052568134),(1123,51133398310982),(1124,34156065519223753128034336),(1125,262472306053458114634320543810),(1126,977373484559269928),(1127,434208),(1128,1013428673481703560),(1130,925713),(1131,125358688600164),(1132,68727664844845),(1133,959370087072440498),(1134,3557064724),(1135,7315234848),(1136,9335137994716412084412),(1137,8523849838),(1138,9445881522748867313852),(1139,16107003945),(1140,9408979022453115945148),(1141,1112492474403037332),(1142,8892267504412428337297),(1143,626473226744648401480065556512),(1144,53332018831392),(1145,7583637536),(1146,3579051173861910544396),(1147,9335137998564702724284),(1148,1143996227424780340),(1149,77379554463065167384281233),(1150,262470492037476332793191841836),(1151,596759038729724023150615363765),(1152,92368641335313),(1153,563008230289227780),(1154,139103656788055),(1155,963872030854643752),(1156,9445872500154771898583),(1157,9445872508950931939516),(1158,56631627382820),(1159,963850594338021462),(1160,963863238788849750),(1161,1013428677844189334),(1162,8523620443),(1163,68010194893611054184792209),(1164,5704810549),(1165,1153061707440652496),(1166,69826572509278),(1167,9408979020803177095330),(1168,1220661),(1169,572019281996062807),(1171,10134519894),(1172,4612140932571314167849),(1173,69827377766453),(1174,563012082607030332),(1175,10805018672),(1176,139103657705574),(1177,68723033915428),(1178,138552828133500),(1180,633902377437149884406499500192),(1181,77380144799408472895103136),(1182,9445746397715736666272),(1183,8523595827),(1184,8523595814),(1186,9445881522749001547998),(1187,32039670540121858879045636),(1188,77078356151939224693342370),(1189,69826572460111),(1191,9003056068993060839629),(1192,8389607516),(1193,4026966052),(1194,4612194984565687156772),(1196,9335097462319832735908),(1197,434214),(1198,9371945884229978734734),(1199,69826572509225),(1200,486444291267928132),(1201,981897982156013608),(1202,9003074085041039228997),(1203,454892702644117542),(1204,69827377856604),(1206,9408884439714182652111),(1208,69823915520285844989608071),(1209,62128917282848),(1210,633898146676441616215547707565),(1211,9445818464106941382829),(1212,1148555905367113890),(1213,7584202769),(1214,1148557009375502556),(1217,55531511914578),(1218,77380587498748243787415740),(1219,130300517498972),(1220,563017029805252677),(1221,279807395833728110513388732462),(1222,10773389486384832880644),(1224,53332488224785),(1225,68725651185684),(1226,62128917102660),(1227,7382818854),(1228,563009333827764284),(1229,68725651431484),(1230,563000536661000252),(1231,55531042111558),(1233,14610384314611676856364),(1235,76473561182726933536538812),(1236,1148553160883396798),(1237,122602056810528),(1239,9002984002601855197205),(1240,55528894382125),(1242,1000287592003346619396503273478),(1245,990910679572848773),(1246,563000534983155732),(1247,8449599696438547349637),(1248,8389042212),(1249,1148553160883421371),(1251,8892267485169968095374),(1253,9335137992517053178016),(1255,2555860942179479882243254735912964),(1256,311992929939422362203222278210),(1257,1148550411634647175),(1258,262463237486290336104581316612),(1259,67626274054214),(1260,66498890031566697129222185),(1261,9002984003701568995476),(1263,1130522268155428991),(1265,69827176136751),(1267,959359089606967336),(1268,8892267488468502978696),(1271,8389492828),(1273,55531041751060),(1275,1148555359436914863),(1277,60480052568111),(1278,69827377668156),(1279,9335079424828760301736),(1280,846777897162416149),(1281,5192920848324896149784143857320140),(1282,6241755206),(1286,69826572509254),(1288,77380144799411771631329440),(1289,9445746394417134698656),(1290,77380144799408473029337248),(1291,563017031214735420),(1293,563012082606833700),(1294,972878685320429701),(1296,62126970707985),(1297,68727060865041),(1298,56631627538470),(1299,130300517253180),(1302,6510313552),(1303,9445872513900143747260),(1305,8855473099851636269140),(1306,56630687973398),(1308,972894631594852533),(1309,1022420481855627428),(1310,1022418282630906004),(1312,12684894256),(1313,130303671771268),(1316,8892371100950437871782),(1317,8781690636508180562086),(1318,138551150084251),(1319,20771337597365468786936038550950920238),(1320,60480052453414),(1322,8449437547608159715461),(1327,8523849813),(1328,8523849820),(1330,8389533737),(1331,9335151509363249086587),(1333,4501424421739784716321),(1335,9445746396616224137249),(1338,77380661402831873436385442),(1339,138553900974141),(1340,1013429776952729733),(1341,9261364533069014925476),(1345,8855473082259450224692),(1346,1144039658134085701),(1347,7583563793),(1349,66498890031610684440100996),(1353,563012082606710825),(1356,139103254085719),(1357,9002857885867424759941),(1358,62128917086216),(1359,508960089911697440),(1360,56826302738913760392159300),(1361,633901773785977887723682726069),(1365,60480052568105),(1366,139102583685172),(1367,1769972930760245286),(1369,7584178217),(1370,53332018855968),(1371,307042076661112988414421516332),(1372,712723),(1373,491537),(1374,53332421550148),(1375,69825498669088),(1376,1139543212379906212),(1378,8389304373),(1382,3020234784),(1384,56631426072617),(1385,77380661434362020106969276),(1386,1007654),(1387,47832111587335),(1388,1144034165945630846),(1390,508966137896763471),(1391,563012082741321813),(1392,1024032),(1397,68726054076475),(1398,972895730905170070),(1399,9408965508355497582782),(1400,69827176046639),(1402,1040491),(1403,307042983687519092713074475052),(1405,307042983687532610109160570929),(1406,90712461066248),(1407,8523227183),(1408,27491079364645),(1409,37480832969660160073408558),(1416,3288719382),(1417,68725651152941),(1418,68726255427661),(1419,56631425687559),(1421,56631426277455),(1422,1135029716073300092),(1424,59380540940356),(1426,55531578957860),(1427,74357830281905344559308966),(1429,8523595835),(1430,76473450434699700238286993),(1431,134702322122836),(1432,1548320),(1437,5839142919),(1439,22542538678277),(1440,1026940575633997924),(1441,77078319285472674971369662),(1443,972895727079120967),(1445,8389533713),(1447,9076798002144061317270),(1448,55531042119757),(1449,9408947493956987895931),(1450,7181475908),(1451,8523726907),(1453,9408979023553701355727),(1454,60480052453417),(1456,1148557009039925461),(1457,8302021209458690121872),(1459,2271899778577775274351287710793772),(1461,9445818460806795624557),(1462,1842034377115516977),(1463,8389091360),(1464,1819512527466668073),(1465,1148557009375109293),(1466,981902380337037398),(1468,50583642480708),(1469,9335151509363249086651),(1470,8523595798),(1472,56631627472937),(1473,67103352950408151892246566),(1474,73752887684684622807072900),(1475,1026939476591943827),(1477,9445872508951535780027),(1479,13221568582),(1482,68726725189692),(1483,633902378211985201893505482950),(1485,122408425186410819356295234),(1486,119688342092277903713206338),(1487,1004420928631717972),(1488,1135039063399170237),(1489,563012082606932016),(1495,6789217039383924539477),(1502,56628070391844),(1503,633902378359595187678180262094),(1505,968389929234120836),(1508,8892267488468502978700),(1510,53331616104480),(1513,68726255534157),(1514,9076798003793396162695),(1517,463924644199129120),(1519,6912622639),(1526,88255311515560969450618884),(1527,68727664902197),(1528,6510329941),(1531,14966317178),(1532,76473782561672966145056988),(1533,9335065929974743072916),(1534,9445872513900143747292),(1535,563012082606833724),(1536,563012082606972988),(1537,55531042029576),(1538,135255031472338),(1540,8892375604549394137252),(1541,563012082606833717),(1542,130298906689604),(1543,62128917299232),(1544,7969822201690503389317),(1545,118759605018759),(1546,62129319985231),(1548,972878685320413319),(1549,72846230123373860933148820),(1554,6936804533558808641621),(1555,9003096605238333579428),(1557,572019281391935567),(1558,307042983687519092713074475045),(1561,55531511914516),(1562,436899747497435168),(1563,68725651120160),(1565,68725986992195),(1566,972885833756622981),(1567,9335178533710396661980),(1571,6510329948),(1574,1450044),(1575,17114521813),(1576,55528894308372),(1578,972895727750643848),(1579,1024097),(1580,1013430876733325493),(1582,8389042196),(1584,88255274414892394825711620),(1585,9445746396616225054880),(1587,3557179412),(1589,794684),(1590,794677),(1592,1319037),(1593,1031427680908943508),(1595,8389042208),(1596,8523849781),(1597,9445881521099398504670),(1599,8302034753247283642513),(1602,1135026966690889852),(1604,1013428675763576967),(1605,99515802632276),(1606,69823657410009289765077124),(1607,14026326084),(1608,761877),(1611,77380144857966262831538351),(1614,1148550411231887568),(1615,5704687666),(1616,696373),(1617,1153061708313141438),(1620,9335065929974743187604),(1623,9076770979996205965462),(1625,828755250236260497),(1626,9002984002601856114836),(1630,1085491216597000332),(1631,1130531065322324095),(1633,62129655382033),(1636,999917878962151559),(1637,73753035317191154599231637),(1638,9335137996365948010660),(1639,1040455223410622626),(1640,69827377766487),(1643,794672),(1644,170161456337575601869779096912309474443270),(1645,4026925073),(1646,1139534415481462938),(1649,604186074354943536044875022504),(1650,981897982156111924),(1651,563003285440069692),(1653,74659729681894428019957924),(1655,67707742059747068282585236),(1657,1080990362929848399),(1658,563000534513369133),(1659,5172633493308612027649046307143830),(1660,47834259144711),(1662,8389402718),(1663,8892344050210917433480),(1665,1139534415213011125),(1668,1148557009375518910),(1670,60480052543535),(1672,815244451354149009),(1674,2555860942180513008015369606545454),(1676,2751758353),(1678,7674633757517434462344),(1679,114905475432480),(1681,9445818456959444779153),(1684,6912647209),(1685,7305671852795540676743),(1688,8191327264454791561351),(1691,4094124070),(1692,6912614447),(1693,60480052543575),(1694,60480052568151),(1695,6510190624),(1696,1148550411231879313),(1697,1144032512986611838),(1698,311992929976338370547801489474),(1699,309519165997544756919495245870),(1701,62129185644621),(1702,5838782483),(1703,563017029335531597),(1704,1013408883009814544),(1707,7969961814929628725395),(1709,6510313489),(1710,8389402641),(1711,1080943081916432416),(1712,1139543212245295273),(1713,1148557008704381135),(1714,123155436830816),(1716,563003286044188752),(1717,9408852905719624155286),(1718,62127776063527),(1719,1076487318427402390),(1720,2515298598550835422096582739853378),(1722,152837888032786),(1723,62129655357488),(1724,69823657410009289765052548),(1725,1548336),(1728,8523726870),(1729,2576128491667288936085707345477676),(1735,222108462686240),(1739,2028404386586195586886435954900998),(1740,62129789739056),(1741,1008926177124515936),(1742,262470492037476332790507159556),(1743,53332153065540),(1744,56631627538473),(1745,549710667369995814319500083332),(1748,77380587593335930254393517),(1749,69826572509271),(1751,26391030702085),(1752,119687567288493311217205314),(1753,9335065932723052249140),(1757,8117526774614708363397),(1759,140200551743650),(1762,563003286044237904),(1765,9408915964910768808070),(1766,1148550411634647206),(1767,135256373731543),(1768,9076870068535266394247),(1769,722987208006830026910370938884),(1771,1112492474403037317),(1772,8389492795),(1773,310770916827136005),(1775,56628070391816),(1778,139648111247486),(1783,126455716831366),(1784,6308945939),(1785,62129655373895),(1787,972878685320413331),(1790,29140078370836),(1791,247607957346947703477079523334),(1792,69826572435503),(1793,1450109),(1794,6789217039383924580437),(1795,9371945897974813687943),(1796,7305658333200229924999),(1798,1148550411634647238),(1801,483366),(1802,10773132750418941878293),(1803,1842030525804879918),(1804,68726255476821),(1808,6912786473),(1810,3173137246292539392004),(1811,56631157776425),(1812,6912925737),(1813,1319612968828518444),(1814,68726725238869),(1815,1112492474403037348),(1816,14966317094),(1818,2150190454793806905467598824349700),(1821,454917444944371744),(1822,572025879736983633),(1824,7583793193),(1827,68726724976693),(1828,2292174755704786923710474099212332),(1830,7584096348),(1832,13429788191944442880044),(1837,262474118076930293647676858374),(1840,6375989316),(1841,68726725247027),(1842,11207589910),(1843,46732801286149),(1844,277331515939669825596911108140),(1845,631425893485965109306351435924),(1846,77380144799410672119685280),(1854,335889),(1856,837766848812695697),(1857,262473513614020486333089488900),(1858,2400521),(1859,18777495598732707489532599266479063046),(1863,77078356138425126940483746),(1867,9003056068993060020293),(1869,8892407130847169839230),(1878,14942245543610643791878),(1879,26391030841351),(1881,9408979020804250837154),(1882,7969714098256210960517),(1883,4990044759108960896439840886964374),(1885,1044962115666583639),(1886,116562259910788),(1887,633901773675297423283573186764),(1890,1153060608063275196),(1892,9335047913926496157736),(1894,62125964075040),(1895,3154452512),(1896,1157564208629399648),(1897,8191286718314249896081),(1901,1148540514217656372),(1902,222108462850094),(1903,32989308690452),(1904,68010121088617062100770900),(1907,1031444175731146949),(1908,14315123807345938309124),(1909,1031441426817859781),(1913,92368641335345),(1915,1008923424519667808),(1919,1139543211977121952),(1920,139104395993301),(1922,9372085527155850346583),(1924,76473819383094722090934476),(1925,116557896908833),(1926,56628405936150),(1934,1035951066040410153),(1936,1139543211977121937),(1938,1153061708514320559),(1941,55531914207237),(1948,60480052510807),(1952,515036255277526834930159779856),(1953,633901773527669425848832401617),(1954,65894242622850078675615876),(1956,77380587593326032837787810),(1957,42540427933790804372825411950757920852),(1958,5192923329040604212024716090114132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8c20f8025128d 0x29244054121873e 0x20240e183750b26 0xd0c05c84c30242) (w 0xba417586ef00a6 0x46433686650896 0x24540d98803101a 0x17c014880700c6)) (q (w 0xba415683ea8233 0xe240e18ce50243 0x3342d185a50bf2 0x1a842b685b10d22) (w 0x130c3028a831012 0x46440884270c82 0xc014881300be 0x201c03181b31006))) (q (q (w 0x17e2f7865a8053 0x18c40184d70051 0x33444094029900e 0x201c0148805155a) (w 0x107428385428053 0x2ab462b8812819b 0x4da08cc80708fa 0x205400182f900ae)) (q (w 0x201c08c88050052 0xa612c8a428007 0xe0018ae11025 0x135c00189731021) (w 0x20140318803100e 0xe40381770232 0x15e001849f0105 0x201428f849d04a9)))) (q (q (q (w 0x1c1402b88030146 0x15e001817d0006 0x4b2041c17d0005 0x33940b180890526) (w 0x127c06485fd0aba 0x22604b80910006 0x271c04489fd1005 0x1ebc21e8cbd0102)) (q (w 0xc18e8ae102e6 0xf52044c057102a 0xc5568707093a 0x32404488128193) (w 0x81400140898106 0xdd4710880a8193 0xc3e487cd199e 0x1f9440180a3100a))) (q (q (w 0x1bbc1ac81ea8233 0x2ab440986a50b3e 0xbcc08c8063100a 0x15e02b88150112) (w 0x78a044c1cb044d 0x3c408411980ba 0x11cc1ec8edb00ae 0x201405188030056)) (q (w 0x2ab4409800301f6 0xa015c0571022 0x3c67240fb84fa 0x15c4088edb01f6) (w 0xac07a80ef0f4e 0x3e40280a31006 0xc007843900cd 0x15c4088aad1026))))) (q (q (q (q (w 0x5fc043855c801f 0x2ab44098811063a 0xc40280a31006 0xc2938057001e) (w 0x2ab45a58812801f 0x3c3d780571022 0x20140518803093e 0xe2007c8150006)) (q (w 0x10c401402b8192 0x15c408800f00c6 0x204c381802a801f 0x3e40a8003001e) (w 0xc07e80c91225 0x20a2015c813155a 0x181454182ef0386 0xc0648d810a42))) (q (q (w 0xac02b800f155a 0x8ac408402b9026 0x1d8a01cc00f00ae 0x3c0158043863a) (w 0x1daa015c0571022 0x1b5424082b50072 0x201428685a702f2 0xac1ba87ff101a)) (q (w 0x183430786a50b1e 0x3c17280571022 0x19e0be8c548073 0x36c1d2806d0192) (w 0x232c71684ab0c72 0xc29c87ff101a 0xb9402b88110c1a 0x18c40185a708fa)))) (q (q (q (w 0xe40158375001e 0xe4471800e8073 0x10ac6a8855c8073 0xac1c48db3082e) (w 0x15c40885210192 0xc01c8813155a 0x1f942d88582810f 0x1ebc221853707ba)) (q (w 0x1c5c2b6869106a6 0x15741ba8087073e 0x18c40185210106 0xe246d980571022) (w 0xe4409802b155a 0xfaa07dc0c90006 0x3ec0ad8cdd01aa 0x1a442b680830aba))) (q (q (w 0x1484043839f0e2e 0xe244018db30192 0x204c55680630d42 0xac1ba80030072) (w 0x165433186ee8007 0xdd4001880b1506 0xe02b800f0056 0xf7c21f84030139)) (q (w 0x24403b80b7015e 0xae2918a10801f 0x10c437d82670cb9 0x13c45ba85230c4a) (w 0x30fc2f68a2f09d2 0x215201cc6b30fa6 0x13c45ba40579a12 0x146410f406389d2)))))) (q (q (q (q (q (w 0x21e1e789888107 0x32628c852316e9 0x3560e58ad50ddd 0x3e62b685af01f1) (w 0xbca07dc55515ad 0x4de096812f0102 0x2d9a0adc0331155 0x35a20b1c8fd0502)) (q (w 0x13b40da418f884e 0x6d608682be8367 0xc0a0f5c8390005 0x45634d811d022a) (w 0x212a102c2b713a9 0x24a210fc0330146 0x14a40044227898a 0xfc42a440098d3e))) (q (q (w 0x90e10f88908457 0x213a12ac74717d9 0x99e42f82598146 0xa1e42a80a31089) (w 0x2142149c0a31081 0x347c32e42a39532 0xb5e0ad8852857f 0x6b431d855317f9)) (q (w 0xc0e1b68012835b 0x1d72198c66717dd 0xcc416443438636 0xdae21c89628693) (w 0x2552113c22713b1 0x17640b1436d8ba6 0xa2c36683110ba6 0xe3612e822082c7)))) (q (q (q (w 0xbac174805301d1 0x4341cd40e9855e 0xbac10282ee8727 0x262c6bb4205800a) (w 0x183c30682d111fa 0x1bc437986630d56 0x1592168c0051656 0x54a1ccc4ef1e86)) (q (w 0x4c00c801d0fb2 0x32321e2c4f109de 0x14641b543938726 0x6042af856518c6) (w 0x163456b808a86d7 0xe4a045c2af000a 0x42c57643939af2 0xf76550800287ab))) (q (q (w 0x174c4cc819106d9 0xfe612e833687d7 0x3d12201c35b0fd5 0xc743fd44098026) (w 0x2c4125808c883b 0x6439440b1816e 0x1604247424b803a 0xe242c0840e8877)) (q (w 0x10ee418843a887f 0xb1c50d83051401 0x3d22163c35b1802 0x116e31086230b72) (w 0x11fe315852f1289 0xbac102866b1e55 0x124e2818dc48923 0x3ba2204c0190811))))) (q (q (q (q (w 0x15cc36444958eaa 0x51c10c44b98642 0x280a0a3c673075a 0x3afa10cc3bd0766) (w 0x102c4a243ad876e 0xede34f852f0dce 0x1c546cb85df0eed 0x1a9c06e80e319f2)) (q (w 0x1b2c41e86cd0cca 0x102e157832319ea 0x102c36583ef13ad 0x1a8c4c344bf8646) (w 0x1faa265c6f50cba 0x2a6c00144d9958a 0x19cc342847689cf 0x1594291851689db))) (q (q (w 0x14642af452f8ac6 0x14bc218851712c6 0xf1c4b145199276 0xcf41998edc8a5f) (w 0x14ec378433398d6 0x2dbc46f8d828a7b 0x1cc22a3c3d302e6 0x22ea2a8c49b08a6)) (q (w 0x22e43fe8555883a 0x32a43fd8551098a 0x15464f3849b08a6 0x39b22abc6bf0839) (w 0x15ce50a896309e2 0x1a5c2f68ee703c1 0x189c64b86f68aeb 0x16562998a748b03)))) (q (q (q (w 0x3ad22ccc50705a9 0x14a402c459b82f6 0xaec0014059877a 0x58e0b187f88577) (w 0x34a1dec67314f5 0x3d40d940d38d2e 0x2bc432341b3893e 0xcc42345db8c1e)) (q (w 0x10e477045e19112 0x179e35288988bcb 0x25a455984e50da9 0x141fe85e71a8e) (w 0x179c28682e48bcf 0x32a4481885c8bcf 0xb8c17945fd893e 0x26ec7208135060a))) (q (q (w 0x3bfc277885b0846 0x108e07a849f03ca 0x108c305ca6110b9 0x3d42fe86770d1a) (w 0xebc07e89270042 0xebe286817d094a 0x4b401d8bfb0c15 0x2b2211c49f01ea)) (q (w 0x13dc1dd8ca901ae 0x127c277855d04fa 0x206400140ad82fa 0x1edc5fd817301ee) (w 0x35e24f843907b2 0x2dd41d784230159 0x1f4c25284a301ae 0x127c28084ef0aba))))))) (q (q (q (q (q (q (w 0x5f477f885b0522 0xc7442e40ad8a1a 0x2b4286885d0fb6 0x35e0d58002815b) (w 0xa0d5c2dd0005 0xb7c00142dd85c2 0x3de07b800285bf 0xa170c2e30005)) (q (w 0x3b400142db85b6 0x3ce079800281db 0xa171c6950005 0x1a6400143af8d36) (w 0xbc617880028847 0xa0d7c1af0005 0xae400142cf859e 0xc9e19380028573))) (q (q (w 0xa0d8c1b10005 0x6e400141b7836e 0xbce16082f28373 0xa0ddc2c10375) (w 0xca400142d385a6 0x128e51c80028653 0xa180c3010005 0x1ea400144f7913e)) (q (w 0x182e43e80028bfb 0xa30eca550005 0x28f400146219476 0x18ee55180028c4b) (w 0xa32dca8b0005 0x2dcc0014677965e 0x1a5648f80028cff 0xa34ccb870005)))) (q (q (q (w 0x31cc00141bd837a 0x1ab662c80028d37 0xa373cd030005 0x1c7c00146fd9916) (w 0x5be0b780028dff 0xa2d5c5ab0005 0x355c00147179a22 0x1ca660880028e3f)) (q (w 0xa398cbaf0005 0x38bc001473b9b76 0x1d7e6eb80028e9b 0xa3b4ce050005) (w 0x39ac00147918f66 0x193e32780028f33 0xa3cecc1b0005 0x23ac00146518ca2))) (q (q (w 0x1ea667580028f4f 0xa329c6530005 0xb0467147af9ac2 0x1f2674780028f67) (w 0xa3ecc9ff0005 0xb0412747db9d66 0x1f861608f04849f 0x87218fc31f0005)) (q (w 0x4fc001421d8582 0x1f967a48002827f 0xa0edc1db0005 0x15f400147ff91b6) (w 0x1b4636880028afb 0xcaa2e6c5cd0005 0x1104001432b8582 0x5e00b80028883))))) (q (q (q (q (w 0xa3bcc7790005 0x5ac0014195832a 0x200e47f800282d7 0xa01bc0370005) (w 0x2ac00140a98152 0x5060a080028157 0x4da402c8b70005 0x45400141378582)) (q (w 0x3e607c8002822b 0xa160cc250005 0x116c00142c7858e 0x116e24e80588007) (w 0x161c21181931265 0xfec46548078b06 0x1a9437782e51013 0x19841ec85869017))) (q (q (w 0x1374205480d8bde 0x141c25f85429023 0x137436585c71022 0x256a25fc323000a) (w 0xae434743f987f2 0xf9c2c545438d76 0xda434682cf08f2 0xd0e1858342859f)) (q (w 0xf9e2cb8eaf0e35 0x7a07ac0f5137d 0x22ec47182e509a2 0x7c27288ba803f) (w 0xbc416d401f863a 0x1bf4097468f81e6 0x1ae429486f48d77 0xa7432e46f58d3e)))) (q (q (q (w 0x20460c08728853b 0x204e338868105b9 0x284a40ac51f1271 0x14dc42d44018802) (w 0xbb407e88d09033 0x1314537481d855e 0x20a622b8b84904b 0x264c18b83ab19cd)) (q (w 0x64c16e43ab89aa 0x20d6130895a9063 0x1b3435485d31d05 0x1eda41bc6cb19ea) (w 0x20e63d0813d1a32 0xb6c2e681930372 0xcbc3db487d81ee 0x4bc0be817b10a2))) (q (q (w 0xcbe43e830501ee 0xcbc24f8c6b10a1 0x21f418281b9124e 0x127c4518850865f) (w 0x13144c88850913f 0x4bc23a817102fa 0x4f43db828f113e 0xcb2451c9270f42)) (q (w 0x4fc39d82570db6 0xae415d88a306de 0xcbc31280ab05ba 0x3dc211887d060a) (w 0x95c36d8600865f 0xdbc09f873b0f3a 0x189416e82cf0156 0x182a167c4230362)))))) (q (q (q (q (q (w 0x227c42e82790f76 0x1edc0be88511aba 0x1e84659812b0262 0xc1448882cf124e) (w 0x1fb40d8869b0b56 0xb3e07b87d3065e 0x249a197c2bb05bd 0xaec41c46db8372)) (q (w 0xb6c16f81930372 0x118a39dc3050846 0x165c19e80c7029e 0x7d40f78071040a) (w 0x20fc40d88570326 0x31e18c830901b6 0x1b842fc85590161 0x128413e8063096e))) (q (q (w 0x5ec48780911826 0x377c56088548163 0x2c43db80731032 0x108c06381ab0d0e) (w 0x3b440282cf060a 0x1cec18e885d01e6 0x304c67f84a0818f 0x216c3db890f0122)) (q (w 0x31c13c8291051e 0xb3c39d880501da 0x1e5472880b8818f 0xa543ae86490c12) (w 0x1edc5ef842b12f6 0xc2418c885d0162 0xc74025885510b6 0xab434385b10b6a)))) (q (q (q (w 0x1a3c66580db100a 0x1a6c2d586210356 0xc1406387ed0362 0x20fc211856f10ae) (w 0x16d442d40b1859e 0x31e13c8295042e 0xef44ae874d177d 0x10e421982370052)) (q (w 0x3c2a085590a9a 0x5ec60980b7015e 0x85c3db80610b6a 0x9e406387bb041a) (w 0x20144938971066e 0x6c405882cf01e6 0x1c5a030c5ab1222 0x8343db81c30092))) (q (q (w 0x16ac4888279018e 0x108c03082dd055a 0x399410640498362 0x336c3db40c79d02) (w 0x2c43e980fd018e 0xae415685ab1222 0x6c4211806105ba 0x24bc09540c78092)) (q (w 0x2c40308049018e 0x249a024c5ab1222 0x3f41754061801a 0x18440282dd055a) (w 0x20c2030c6db0846 0x1b448781f10576 0x2c419c40c78256 0x5b42a680b6877b))))) (q (q (q (q (w 0x1ac0ef826d04ca 0x162a035c0910722 0xf7c014808d036e 0x108c05780b70a82) (w 0x9f4035856d189a 0x304c03b817710a2 0x2c4167800d0122 0xa60b880610092)) (q (w 0x32fc42e8553187d 0x16bc6e6885f0796 0x7d442a829110b6 0x31c0c981c30396) (w 0x1b448782bb05ba 0x206c42b812b19de 0x2c402487ed0846 0x126167806102e2))) (q (q (w 0xef402480291009 0xa40b987b68053 0xadc0814029877a 0x388417482ef00aa) (w 0x1d5c32287370396 0x18620e83388093 0x1022035c4ef0545 0x161a046c45708aa)) (q (w 0x161a058c5f1036e 0x5dc03040c7944e 0x5b6051822c80c3 0x5f428c41df85ca) (w 0x77c116c7fd0e0a 0x5b467e87ef119a 0xbcc07b41df88ba 0x154402d8d311186)))) (q (q (q (w 0x12640be85210216 0x1a9c64e816280b7 0x22ec19b86cb0ffa 0x1fd42ff84c5083a) (w 0x5b41f680330fce 0x604219805b0fda 0xb3e20e8aba82c7 0x1eb402d87ed0066)) (q (w 0x151c3d6416382c6 0x157410389e3087a 0x77c28086cb02fa 0x1f9c3fa86a5083a) (w 0x16c3f6816d0066 0x77e11681630a2e 0xe9c1bb80271b39 0x2342388353073e))) (q (q (w 0x1eb43f884390d2e 0x139426885d30566 0xd2416682c91696 0x279c07b804b137a) (w 0x1f9c3fa80db0aae 0x1fc2116c4170a2e 0x5ac23a8c0b0d2e 0xd4c1ec824b011a)) (q (w 0x1fe428b822d08e6 0x1fb40b681df02c6 0x149c384408d80b6 0x145c0c085650aba) (w 0x1eb4019808d02c6 0x16c3f6816d1696 0x16e24f81df0ff2 0x16c3f7803300c1)))))))) (q (q (q (q (q (q (q (w 0x58e62787fc811b 0x137435f841d1176 0x2343f6805b0fde 0xdd419987f282db) (w 0x32bc1ea87750d42 0x5bc1a98ec9179a 0x5b43fd84530602 0x5dc55f8d3f0936)) (q (w 0x16c3f787f50216 0x233c04687ed0fce 0x58c02d87ef02ee 0x37fa02dc08d0fda) (w 0x4ec321408d9572 0x2fc43f5413b8516 0x1a14602416380b6 0x1c1c5fc88c102db))) (q (q (w 0x1a442f681630fde 0xb9405187fb0fda 0x1fe40efc05b0fd6 0x147c134422d923a) (w 0x12d434887030d3e 0x2542145c05b0f8e 0xcce35182b389c6 0xb3c24e836b0f59)) (q (w 0x245c4b142cf8516 0x1a7c24e818100b2 0x1eb424e81810c7e 0x1fe428f87fb1696) (w 0x163c02cc2cf0e0a 0x1fbc11687fd0516 0x16c26c422d82c6 0x1fac116848a859f)))) (q (q (q (w 0x1c1c2b0422d80b6 0x1c14410896286d7 0x33c2d7861f0caa 0x16c3f580a30fda) (w 0x1fac26a8c468723 0xe443fd87ef00b6 0x1fcc0ef87fd12fa 0x42c00441df845a)) (q (w 0x147c1c9855d14f2 0x12743e382e50ffa 0x63c3f78181096a 0x8b43f981df0ff2) (w 0x1fe42a5805b0fd6 0x14bc3ac400983be 0x9dc2d6874b0712 0x181430681c303a6))) (q (q (w 0x250407e80530d56 0x2df470086f10de6 0x1fbc145849d0ffa 0x15b43f387f502c6) (w 0x77c3fc84b50d42 0x1fec11687f300b6 0x238c3fe40098012 0x17444b28ce682c7)) (q (w 0x36642a48641066a 0x58c30f87f9084e 0x13542b683ab0846 0x181402d87eb0ff6) (w 0x1b1c5a987fc831f 0x26543fc41d392d2 0x160c401835303bf 0xeac21181d30ba2))))) (q (q (q (q (w 0x16941ba86b104da 0x24280818f0b46 0x1fec26a86a10ada 0x178a0c7c05b0fd6) (w 0x2adc3c7823d1b32 0x11c1b883c70eaa 0x15bc2e885830b0a 0x8b6213864083a7)) (q (w 0xe1c24b804b1785 0x1a842c7847d06ea 0xeae0268d808723 0x8c012817711e9) (w 0x1f9c05d81390e2a 0x40a011c05b0fd6 0x11146c08465017a 0x8c2b5838f092e))) (q (q (w 0x1a8423e83a10756 0x1cd43bb835316ae 0x1dbc1c887730e7a 0x42c1b883c70eb2) (w 0x17b42c18ac1008e 0x14140e9822d0ff2 0x1fac3fa87e70d7e 0x63c348856d00b6)) (q (w 0x1f1c00485010a16 0x118433286ee8047 0x160c1a980230a76 0x74c11687f90bda) (w 0x1f9c3fa85050a16 0x1afc02d87eb0012 0x15b40c786050d22 0x269c10e860a8047)))) (q (q (q (w 0x1fe421386410ba2 0x1ff430f862d04d2 0x14043e386050046 0x14e4350856d0012) (w 0x77a011c18f0d22 0x135c23380e71006 0xdd4348858306a6 0x63c011856d0b46)) (q (w 0x4e602d87eb0d42 0x4862fc812112c5 0x16941c481c30272 0x63c34880230b46) (w 0x482011c6a10ada 0x2022090c6a10ada 0x1fec2d388e31c5a 0x243f387f50242))) (q (q (w 0x16c3f585d108fa 0x1ff40b689f68243 0x1a8400485010242 0x8c0e181dd0fde) (w 0xe241ba85a51ba2 0x486350856d0b46 0xe8c215806d1e81 0x99413787f9073e)) (q (w 0x16946e881dd08be 0x11c75e85a306ea 0x160c2c283530082 0x1a842b6805b0242) (w 0x1a4456287fa8243 0x1fac09081398846 0x4e43f5412180b6 0x93c470413980b6)))))) (q (q (q (q (q (w 0x19042e887b282db 0x157431a84170446 0x25ec3d68181122e 0xa2c0b687f9093a) (w 0x2428082cf0ff6 0x181401187ef0ada 0x5a0b6c1390242 0x360407e8da304ee)) (q (w 0x127421d843f071e 0x1814350856d0f8e 0x24280828b0ffa 0x5b409080230fde) (w 0x18143748162831f 0x58e0c787fb0242 0x16242ae8353191d 0x1eb41ba81b90302))) (q (q (w 0x12744bd843b0726 0x58c3fe861f0ff2 0x484302813902da 0x14043e380230fde) (w 0x8e350856d0012 0x1faa090c10d1c11 0x1fe4213805b156a 0x4e60bb80230b5e)) (q (w 0xe4c079807d18a9 0x5ec09c87ef093a 0x16bc00485010f8e 0x1104221407d8046) (w 0x5f41c9855d0712 0xf43f7849d0f9a 0x3bcc21586490ba2 0x14043e3807d0f5a)))) (q (q (q (w 0x16bc3fc856d0012 0x16c3f58ca10046 0x1f63b781748047 0x94053838100e9) (w 0x1c8c2338a9d073e 0x1d4c269835511e2 0x36646a3823d1ae2 0x109c282850b045a)) (q (w 0x16c3f587e70fea 0x1d4a053c7f30c0e 0x1e143238641047a 0x1fd446585110842) (w 0x4e6303847d0fce 0x105c2158c7f0f59 0x1bba0b1c0090a02 0x29c3038139095a))) (q (q (w 0x8c3f9856f0012 0x174440385ea814f 0x19ac2b38641047a 0x2c6c20d820106a6) (w 0x16ec05383a91cc2 0x181c31b80090ade 0x2d5a053c0230fe6 0xb0a09cc7f30c0e)) (q (w 0x109c0b6c5db1ada 0x5b20c7c7f30c0e 0x1fbc3f981630c0e 0x8c09c80a7031e) (w 0x1b9412e8d7a814f 0x1a8c16186910bda 0x1fe447186ef0ff6 0x8c3f98613014e))))) (q (q (q (q (w 0x1bbc35180ca8273 0xd5420f839e82c7 0x5dc087833882db 0x125c1ba816d11fa) (w 0x14043f387f50216 0x142c282805b0fd6 0xba2087c6850cf6 0x43c15a81270b22)) (q (w 0xdd40b68b9d0e6e 0x19ec342810b092e 0x11f428087e70fea 0x1bac02d87eb0fe6) (w 0x1092065c1630196 0x32c004410f81ce 0x17b434880230272 0x942065c0a70ff2))) (q (q (w 0x49e0738c9f0cda 0x12342ad84691149 0x230435a849d0d0a 0x32c3f78707187e) (w 0x1fe400485010bda 0x1552053c023014e 0x1fec02d87eb09c6 0xfec5ab40a7814e)) (q (w 0x2742065cb671cd2 0x1fe209cc4c709a6 0x1ff4030897d1c9a 0x1f9c3fa8139014e) (w 0x1fac053847d0012 0x159c74b406180b6 0x16ec60a8e610c82 0x1fcc348897d0ff2)))) (q (q (q (w 0xfec05387fd0046 0x2603084190012 0x243fd84d51459 0x16c3f580610832) (w 0x1fbc14580588013 0x8c05387fd0012 0x2602d87eb0916 0x131402d84590fd5)) (q (w 0x6e41a740238012 0x1a2469885d10b16 0x22e40be86cd06a6 0x1ff428f8107133a) (w 0x36c24e85571176 0x1f1c56284230046 0x28c3f68009098a 0x2052011c05b0fd6))) (q (q (w 0x1c0c19c8171093a 0x16c3f580a30fda 0x1c1c50687f880b3 0x1eb43e688fb06ea) (w 0x1fb424e833902e6 0x1fcc02d87eb0146 0x1664b180590ffa 0x1fac051857f0fd9)) (q (w 0x13c4274896300b6 0x18600480230ff6 0x13a4030817d00b1 0x8c3fd800909e2) (w 0x1a3408b84e680b3 0xedc20788150ad6 0x33241df8703020e 0x1eb2030c51d093a))))))) (q (q (q (q (q (q (w 0x15cc47d87f91202 0x13c4274896302fa 0x28c3f6849d0012 0x292a053c05b0fd6) (w 0xbbc3f986050386 0x123c07e88011b02 0x1ff405187ed093a 0x1fca08bc05b0fd6)) (q (w 0x45c1ba8389141a 0x1ff405387070ff2 0x164182831500c2 0x13c427489630a3a) (w 0x1fb401187fb0d22 0x2402d87eb0146 0x16630988e28047 0x14e4ad80531161))) (q (q (w 0x8c00486bf09f1 0x160430540a780b6 0x1fe43808a2f0bda 0x5dc2a48417084e) (w 0x1fbc00484c50f8e 0x1a7c3fd86b30046 0x1fac05380a30fda 0xc5421240a780b6)) (q (w 0x29c02d87eb01ce 0x23c2004c009098a 0x1fac01187ef02ee 0x2bfc76e40a780b6) (w 0x31ac5cd8117867a 0x1fd4053817717e2 0x1ff401187ef0fce 0x2602d87eb0012)))) (q (q (q (w 0x1f2011c0db05c1 0x1294376407d8eb2 0xa044c586ab16f2 0x29e5ab86410c8e) (w 0xfc5f680e10e39 0x159c1ff8577004e 0x1dbc3b885a30e86 0x181c3f981750d42)) (q (w 0x1441ba80a70c0a 0x1f9c3fa83a7073e 0x1fc423e805b0fd6 0x148463f403f8012) (w 0x198c60686e480a3 0x14f403e40a78d46 0x130c33184d3080a 0x1f655e88270aee))) (q (q (w 0x300a09cc9090ae5 0x2fb40008027070e 0xec43ac87490ede 0x58e33483ff0892) (w 0x5b61d383ef1805 0x5d623e805b0969 0x10740c7c4e31339 0x1ff448c86950ff6)) (q (w 0x100c0ba87ed0f8e 0x16c3f580090fe2 0x12740be813883a7 0x1fac0e98a5f0ff6) (w 0x4e60ba87ed00b6 0x2af41208c5715ed 0x152420c841f0b96 0x1fc43f384030986))))) (q (q (q (q (w 0x16c3f584d70012 0x77e31b81d382ee 0x18dc09c81d30fdd 0x74e0ef87ee8273) (w 0x1fec20e89fd0ff9 0x16c3f587070e0a 0x393209cc1d30272 0x16c3f581d389ae)) (q (w 0x24b20efc1390ff2 0x243f887fb083a 0x1fec27181390ff2 0xf1210ec05b0fd6) (w 0x9d4134860b00c2 0xefc2df87030af2 0x1fe43e3869f0a3e 0x246424e821d05c6))) (q (q (w 0x243f881390806 0x77c3f7805b0fd6 0x1bba030c1750fda 0x118426186650c72) (w 0x10ac3d68c7f098a 0xfb428e803f082e 0x4e420185bd0ff2 0x16c3f580090fe2)) (q (w 0x5d43f681df0fde 0xf12116c0610ffa 0x183401f423d89d2 0x5d43f6842b12f6) (w 0x16f43f884030ff2 0x1ff409c805b0012 0x1cfc1cf403f80c2 0x77c3f781750fda)))) (q (q (q (w 0x16c00487f10806 0x2420b80508013 0x8b411e803f0f5a 0x1fb40ef87ef043a) (w 0x2609c87f902ea 0x21c201fc4f11215 0x26411a40518d5e 0x1d6a01ac3b3006a)) (q (w 0xeea02dc00507ce 0x17cc274815304fa 0x18ec37086df01da 0xb8c33d87a70ebe) (w 0xaec0d787e880c3 0xb8c37e82df05b6 0x3d3204cc0a305e2 0x264407827d0b72))) (q (q (w 0x1e4c27b41398146 0x3ada0bac35b07ba 0x24c4280831f02fa 0x248c37881ab117a) (w 0x213c34386a30982 0xb8c76288e90dc2 0x9f411e41df907e 0x54006884b03be)) (q (w 0x5d441f80990272 0x4446b82f100c2 0x1b8434286ac801b 0x36171800d09de) (w 0x566958d1d1c0d 0x156400a88d50f69 0x42464481d90a9e 0xbc404c817d00f6)))))) (q (q (q (q (q (w 0x1c1c10f80a30e06 0x1c1c10f89231262 0x58a00ac70304ce 0x20b437788a70c1a) (w 0x13142708c91014e 0x216c1ad82f10582 0x99c00a883f10ae 0xb8c0f2800511ae)) (q (w 0x3600687030e0e 0xbc43ff868d0d59 0x1ca2006c00d09de 0x5611b83ad0ab2) (w 0x10e442d823d0496 0x2bc68e8cff0866 0x9e43db8081012a 0x5f419c833702e6))) (q (q (w 0x182c178830505c6 0x52030c00d0022 0x10e42f2821f047a 0x2bc68e8cff0866) (w 0x1ed40408e81012a 0xbc419382e30066 0x5c40b980a30c16 0x3403080111662)) (q (w 0x20fc3ee8bfa801b 0x561a9835b0bd2 0x9e448885b70421 0x11ec19b84570e0e) (w 0x186277849f1952 0x70c03080e9107d 0x319c06d82e9058a 0x2c8448685d10326)))) (q (q (q (w 0x34157858f002a 0x1c94372406185ae 0x1d3a04ac305058a 0x1419b825d00a6) (w 0x29e05e88b08133 0x254c05381a30131 0x115c488881d012a 0x1a4c24f8ca90d0a)) (q (w 0x36c650883f09de 0x319c157801503ca 0x18416b800d055e 0x5cc3178296802b) (w 0xce419b81610ec2 0x2f7c1be8d3d02f2 0xfe41104061800a 0x144a981a300c2))) (q (q (w 0x1afc2f082af1362 0xb5c00a83150146 0x3c22006c1e5001a 0x13bc4c286e107c2) (w 0x16e447440158d26 0x35bc0b240959ac6 0x1bf407e81610f4e 0xc2404e84910bba)) (q (w 0x28c00285b90632 0xe747434099860a 0xd143d88ad703ea 0x1b44156868b0326) (w 0x1416f82db0f4e 0x276182829105c6 0x120c0b0835f1d0d 0x12c24885dd015f))))) (q (q (q (q (w 0x27437e83190612 0x14042868099037a 0x25442783fd05a2 0x390419e830502e2) (w 0x142de884b0522 0x28c55c86bf0bc2 0x23b204cc2e30012 0x10f45e4865d07d2)) (q (w 0x5c413c828f0f6a 0x1f941828339066e 0x1c1c0518009037a 0x71c6d48034813b) (w 0x39f421887b50302 0x1c1c001809d0b72 0x24c400887d90132 0x3400482d71b42))) (q (q (w 0x47c4ae40358146 0x60438388ed1a46 0x3f412d895c8133 0x12c41eb849111fa) (w 0x50c0a683190612 0x212c1488e41067a 0x179429280970132 0x358c3da884f0302)) (q (w 0x13a42dc8e7d07da 0x178400284c509e2 0x26605180090d7e 0x12442ee8101015d) (w 0x2ae400283190612 0x213c1fe82d10a1a 0xa447208305012a 0x368449886bf0bc2)))) (q (q (q (w 0x28c006800905ae 0x4a44f4409d85c6 0x1ed40c08b2d087a 0x87c38387e51cfa) (w 0x4401a8099013a 0x2416b8da11262 0x178404580a3001a 0xb5c00486bf0146)) (q (w 0x1546014035801a 0xf9c38d81ed068e 0x5446c785cb1306 0x1418c81490612) (w 0x10ba02ac0e501be 0x1bc1d3816d16a2 0x22e1ad877d0e36 0x52c15a8b010b95))) (q (q (w 0xa3c0458d8f16e2 0xcdc07280df000a 0xb5c42b80550a72 0x154720800d0012) (w 0x215c00682d70012 0x22e0f6816c80ab 0x15dc0af829115f6 0x119c334844907fe)) (q (w 0x20fc1ad8055105a 0xb5c35f8005006a 0x1eda01ac00d0012 0xa44147885b1e42) (w 0x3bfc520801480ab 0x232a00ac49f0e0e 0x8040a7814d07ae 0x217c168833d015a))))))))) (q (q (q (q (q (q (q (q (w 0x5f41cc8703066e 0x215c02a801510b6 0x1401a849f0066 0x3400482d70a72) (w 0x19740018930801b 0x22fc7148707087a 0x1afc13c8291043e 0xe05180330fa2)) (q (w 0x1bf408981231c11 0xab41ba81ab05c2 0xcdc1758179060a 0x7d40f981930386) (w 0x5cc3da80a30006 0x34348856f1162 0xe9a00ac0330146 0xc41fe84b11c92))) (q (q (w 0xc2404a871b109e 0x3b740a781430632 0x2b0419b884b060a 0x7cc0c98931038a) (w 0x1a4400281f51bbe 0x1afc2f08033001a 0x5408080ff0146 0xc0b48312806b)) (q (w 0x1401a827b066a 0x1afc2f0800d0ade 0x3c2c00a81010146 0x24c2001c0a30066) (w 0x198430285af16ba 0x1ed4383843d0cba 0xa44147821f117e 0x342b786bf04f2)))) (q (q (q (w 0x374a00ac0a30066 0x1d1c76e8319038a 0x1bc04a871b0fc2 0xc182893100e2) (w 0x2ae419e83371c52 0x15bc29c8005002a 0x1afc2f0800d0d22 0x1a3c3bc40038146)) (q (w 0x25400ac7e10362 0x14e42d88337060a 0xd605180330d22 0x238451786330b71) (w 0x17ec32640558e0e 0x99c381852711ca 0x1544258a0d012b 0xcdc0f3830501fa))) (q (q (w 0xd4498837d0d22 0x28c00680030012 0x16e47a540998066 0x1a4435980831ac6) (w 0x203c05981528107 0x1de44ac80410076 0x20c3f081b10c9e 0x6b442582950f6a)) (q (w 0x1a4429c856d0b62 0x9e405180330fa2 0x141578dfe8107 0x24604886fc813b) (w 0x194465985e5016e 0xbc442582950f6a 0x3f4407809d0f5e 0x20c498888f03ce))))) (q (q (q (q (w 0xcd413c80330ade 0x240b880991572 0x276051800d0006 0x193c01d82f1042d) (w 0x16c43f087790362 0x212c4278dab1262 0x9e404e87070e06 0xcc29c81710132)) (q (w 0x28c00680030012 0x1c0c18280148133 0x16c401a80830672 0x25200ac0330a72) (w 0x1540be884b1b56 0xce40f3830501fa 0x2404c80151262 0x3434880330006))) (q (q (w 0x5ec00740038146 0x564d786ca801f 0x16a201ac4dd0249 0x302202ac5a51b96) (w 0x1ed2041c0130606 0x10ac66140959696 0x1f61ad807c8133 0x27635987030db9)) (q (w 0x197409386290c15 0x18c218833f04f2 0xc1438385ed0fa6 0x10dc5fb836a815b) (w 0x1ad44e58b75015f 0x20fc0568bfd0d46 0x3bfc383803910be 0xe4057885e815b)))) (q (q (q (w 0xe63838bfd0d46 0x1ad401c89cb16e9 0x182a01cc70717fa 0x5cc3db88ed021e) (w 0x131427880630862 0x2b477f883f0072 0xe60be83050fa6 0x2b60048e7d0f6d)) (q (w 0x8d405a80410329 0x2b44768097038e 0x2e2c3e9817d024e 0x18cc218868309e2) (w 0x1c1c51788e100c6 0x17b401c88f7107e 0x1061ad89188073 0x3b4a056c0390019))) (q (q (w 0x85c00440af82f6 0x2d60a088608167 0x1d6a05bcd4f06c9 0x37c38d8311064a) (w 0x44e0d88008821f 0xaec16e411f90c2 0x3b4197412381da 0x23c44e88544824b)) (q (w 0x1ee03d80088273 0x2200ac0151079 0xb140c141438426 0x21b42e882071c8e) (w 0xdf44318e0d184e 0x64c432800506ea 0x256a0a6c19b10c2 0x5463b382a903d2)))))) (q (q (q (q (q (w 0x53424480ff0e1e 0x6640cd88610d2e 0xabc56b8841000a 0x142c6831282cb) (w 0x5a61578ad710ca 0x1a5c387814d02a1 0x66c0b28861089e 0x210456b81690332)) (q (w 0x53615780050146 0x366a0a8c38d12b5 0x19120b2c5310a56 0x24fc377816987f6) (w 0x5dc3d241758cce 0x1edc05187b48307 0x131471e8968832b 0x6b60b884170ac2))) (q (q (w 0x2b4a01fc707007d 0x441a541b18d66 0x77e26e87a4837b 0x6f424d892113b5) (w 0x1e820f3c78b0d26 0x1e2c0f381e98066 0x79c18081e883cf 0x1e220f3c78b037a)) (q (w 0x17820f4c1e71942 0x147c06441ed8146 0x59629081648193 0x452109c5c70655) (w 0xecc06941158236 0x46e34e847e81a7 0x154a0bfc17f0bfd 0x1a7c22d42178d22)))) (q (q (q (w 0x8b60088392843b 0x39a211bc69f0b29 0x604208424f8b82 0x97630989fa84a3) (w 0xd220a3c671028d 0x1a7402a4265862e 0x9be14f800880ab 0x2213ac2a10011)) (q (w 0x16d400440d781ae 0xa2e2d880088503 0x2214bc5b30011 0xa6c004429f854a) (w 0x7ee0fd80088537 0x22040c0810011 0x1e4004407f80fe 0x6be0d7800880f3))) (q (q (w 0x22105c20b0011 0x75c00441d583aa 0x7660ec800883af 0x220ffc1ff0011) (w 0x7e400442038406 0xa86178800883f3 0x22107c20f0011 0x854004420d841a)) (q (w 0x261088008842b 0x6ea0eec1e503b9 0x7942dd41bb83ca 0x7960f282f28423) (w 0x342152c6370a6d 0x1f5c0a940d196aa 0x441da83bb0782 0xe5406842a983ce))))) (q (q (q (q (w 0x227459586f30cc6 0x23c2068c35b0de2 0x24341208af70306 0x39841c186a10f46) (w 0x1e3455e807d01a2 0xd6c1548d9b0d2a 0xe6c0fb83410f06 0xf040a980a303d2)) (q (w 0x1e2c00883b50776 0x1f60f387890f0e 0xfd4068c2b50091 0x388406a82e91282) (w 0xa1469c86950f1a 0x7dc3c181cb03de 0xeec1e081530146 0x162c0c98011076a))) (q (q (w 0x1e240f087a30502 0xe6c2f6858303ce 0x1e2c1718351037a 0x8a03ec07d03d2) (w 0x315c6cd40238326 0xf041da834d0f9a 0x1e320a9c07d0776 0x44c2c441839256)) (q (w 0x94c0dd41e78846 0x16220ddc5890b06 0x15f20f4c2810d2e 0x127c4e081f789f6) (w 0x270425142538d7e 0x64c0de807d04a6 0x62c1e083b5069e 0x174419889328317)))) (q (q (q (w 0x137438a89a284a7 0x20f40d181a1017a 0x64414c40bd92a6 0x1e84353849b11fa) (w 0xd0451a866f15d6 0x1f42b48bd30f06 0xaa626e899a8347 0x1e0c1a080bd0345)) (q (w 0x254c15480db0342 0x15a41578167107a 0x20d468640bd80fa 0x15a43d28315017a) (w 0xd3c35f81bd03ee 0x2f603e83c1076a 0x3534283831719b1 0x2b440e58e270cc6))) (q (q (w 0x686157888f06fa 0x7a42c1819304a5 0x6f41cd86970502 0x1e8a0d1c07d06a2) (w 0xd441cd80bd0312 0x2f43d14189869a 0x2f60d187870a72 0x2f414b81890305)) (q (w 0x14e40d187870736 0x31ec3d140bd80fa 0x149c382806109da 0x317456c89b101b6) (w 0x6f41cd8c79055e 0x1f5c3d0807d0646 0x2f43d2849f0786 0x441da83c10776))))))) (q (q (q (q (q (q (w 0x54a05ec1a30f0e 0x77a0c1c7a10022 0x1f41138929093e 0x1e0c1a081a08313) (w 0x1a5c0dd85af0f46 0x2f41cd8351037a 0x38d20d0c18300fa 0xb341648dfd0332)) (q (w 0x127c23b832301b6 0xd3c1be81a10f4a 0x6ec2d780110f46 0xe6c3c183410d2e) (w 0x2f403e8351037a 0x9b40ee41838306 0x1f419181888333 0x2f605e81830f0e))) (q (q (w 0xf0423b88490af9 0x3dc008834f076a 0x1afc0de80bd075e 0xc74673407d80fa) (w 0x28c3d040bd86b6 0x1f43c4801102a6 0x24e578809280fb 0xbbc15a826102e9)) (q (w 0x1a9437788d905d6 0x11f400182a282a7 0x60e1d782e082eb 0x168c2d681dd052d) (w 0x62663d861f0d06 0x68613a829b0469 0x68e42e820710bd 0x1f20ddc0ab08f1)))) (q (q (q (w 0xb40d341bd80f6 0x77e0408132834f 0x7a64308bff10d1 0x426084810500f9) (w 0x7de41e80db07d5 0x89e48e8b471419 0x222129c36f0601 0x1872130c1cb1c62)) (q (w 0x6bc16d427581e6 0x44c16e42a981e6 0xebc15086990576 0x2cc6f781428583) (w 0x1bbc2cf83588587 0x11f4151886b0d4a 0xb2603881f0858b 0xb3e18e87630795))) (q (q (w 0x21ac1628865103e 0x4aa162c47d0546 0x1ee407e82a10102 0x5c40b98b1104f6) (w 0x21ac18e8339066e 0xa4a0b8c47d0546 0x5c60b882d181ee 0x2ae45ef81511bfd)) (q (w 0xabc13f8053066e 0x207c0b8831702a3 0x11f4151886b10ca 0xb7e1878ede82e3) (w 0xbc62ec8a050d8d 0x373402a86751709 0x6fa179c07d08ae 0xe941d1876d0322))))) (q (q (q (q (w 0x218c447837d0e3a 0x4a403e80bb05e6 0x24036807b00fe 0xc5c162886d103e) (w 0x28c42082af0fba 0x270462e802d0326 0x11f4151886b0542 0x218c4d880608253)) (q (w 0x4a4140829710c2 0xabc4e08c5d005a 0xa8c43582a1062e 0x20ac1f2412988fa) (w 0xe941d1833b05f6 0xdf40c9820d00da 0x80c091807c837f 0x4aa101c07b00fe))) (q (q (w 0x8340d78d6518e2 0x270416883af0406 0x218c2b48bd3037e 0x207c140829710c2) (w 0xa8c4358637058a 0x4a4051884108fa 0x47452680d8837f 0xb0415d85cd01ae)) (q (w 0x3bdc03e89c108ae 0x83c03d807f0326 0x210409481bf042a 0x11f4151886b0146) (w 0x48c1d7829281b3 0x1ec03f81f900fa 0x21845128862823b 0x1bfa094c281052e)))) (q (q (q (w 0x2d0c0c5815d08ae 0x1284512886303b2 0x44c43081af1aca 0x7ac3ea80d71b7e) (w 0x64c4e082d10386 0x21b423e82a310d6 0x3594098812b058a 0x64c4e082d1035e)) (q (w 0x11f4151886b0166 0x5744ad811c82bb 0x256c150411d8386 0x3640e18129023a) (w 0xa8c0e0886a81b3 0xa7c13c87b908fa 0x21ac0a680d981b2 0x1cba08ec47d0546))) (q (q (w 0x3ec005c0eb0016 0x70c094cd4d167e 0xb14436881f1b9a 0x53608e80a301b2) (w 0x53443181cb0251 0x47405180d9103e 0x353459f89ce8253 0xe140e58aab1702)) (q (w 0x18dc0b882c5103e 0x536094886101b2 0x1cb4387810105dd 0x2a075cd4d01d6) (w 0x2e07581c91572 0x15ec050c5670141 0x2cfc01780250386 0x1a7430f800b033a)))))) (q (q (q (q (q (w 0x4a4430814d10c6 0x21b440f811d0146 0x165a005c0d9058a 0x19ac15a88d91e56) (w 0x2ae417582ef115a 0x21ac06c8865103e 0x282012c47d0546 0x1a74795835f00e2)) (q (w 0x70c164402f8c3e 0xba2017c19d005e 0x2860f7819704c6 0x23a075ce1316e1) (w 0x3ac0f980a100e6 0x1cac38a871b10ca 0x165a047c81f0e26 0xc42050c30b0636))) (q (q (w 0xcdc5b886a914d6 0x23c17380a10672 0x1c7438d879f0c2e 0x9407f8101005e) (w 0x21b4432881f10c6 0x36431b8171058a 0x368423e82a310d6 0x3984242402581b2)) (q (w 0x13943bb836706ee 0x1b2436686650d4e 0x7bc0d4898d0636 0x1c543b6874101d6) (w 0x207c38e870f0e36 0x353405180fb10ca 0xbe23e82a310d6 0xdd41be8e0d10c5)))) (q (q (q (w 0x70c57e8588811f 0x3ee6e6856d0b5e 0x218c0e58ddb005d 0x3641d1835301f6) (w 0x28c420808f075e 0xb14436802510c2 0x72c6e68862811f 0x23c038802f0386)) (q (w 0xb14436802510c2 0xf4c127402581b2 0x9944de82df0336 0x9418b82cd1bfa) (w 0x5c431b80d90016 0x2e23e82a310d6 0x11f4151867910d5 0x232012c00b10d2))) (q (q (w 0xc5c40f82af00a6 0x9423e82a310d6 0x83409e81e2804b 0x2d2c14582030f72) (w 0x88c12482570b0a 0xa8416d86250846 0x80c107402f8226 0x1bdc1358271041a)) (q (w 0x150c0178dbf046a 0x2ac40980a90c4a 0x21b43ea81130542 0x1c34434886b058a) (w 0xb4423e82a30016 0x9643080250846 0x11f41518a6510d5 0x96012800b10d2))))) (q (q (q (q (w 0x13140dd8e410541 0x7a4366819306a6 0x21a42e9856f06da 0x28c42082d1075e) (w 0xa8c435800b004a 0x18472d408d88fa 0x234549895b0fbe 0x199c332803119f2)) (q (w 0x219450b836d03d2 0x174c6ec856f02e2 0x21ac0058869004a 0x21ac18e847d0546) (w 0x366a012c47d0546 0x8c1ff40318a52 0x1f5434a4023905a 0x1602030c86b0546))) (q (q (w 0x6c436e860b07b6 0x23617186b30be6 0xa8c2948c7b1e39 0x49c430408f8d66) (w 0x210407388dd0336 0xbe40478d9b0476 0x18643580610546 0x8ec2e4803104d1)) (q (w 0x1a7c17c87d50d26 0x210402088608063 0x49c43582a30062 0x21ac15180311082) (w 0x243414c8c2c8063 0x2ca020c569104e 0x75402e823501ae 0xa5c0eb8b2680bb)))) (q (q (q (w 0x2a60e58996811f 0x4c00c801d00f9 0x6627884e90027 0x76039828f1bbd) (w 0x46c00c8dcf04d1 0x36628f80110d3e 0x86207dc5ed1005 0x44c2c341018862)) (q (w 0x2084642411b8502 0x213208ec5af019e 0x39e426828901ce 0x187c1e889770cf9) (w 0x3f44548d6a824f 0x2a417783750c0a 0x4a628f81cb1c42 0x35aa02ec05d041d))) (q (q (w 0x1a740c485ad00ca 0x31ec341861f1152 0x17dc32e414d8a3e 0xe24009815d886e) (w 0x1494009414d829a 0x1fc03e41718ae2 0x94428418980f6 0x65e5b683b08317)) (q (w 0x66e6368ca11081 0x83410a81130b6d 0x6c626b8d5e8353 0x42c34f8cf702f6) (w 0x3c0d841bb8a66 0x9e4154812500fa 0x6ec6df833d0652 0xb8c35982a10022)))))))) (q (q (q (q (q (q (w 0x39320d8c03702ee 0x36c23641bb89aa 0x2040bd812b037f 0x356c0dd87c10216) (w 0x6c615081b109aa 0x2a743ba802704a9 0xffc2ea8c15157a 0x214c2b4882706b6)) (q (w 0x6c442a885b0052 0x28c16582a1000a 0x36fc137800e8363 0x5ec0958cf70dfa) (w 0x1acc21687b50102 0xa84008884d0cee 0x2e7c08580a51096 0x6c442586e90d3e))) (q (q (w 0xf4153400f8336 0x212c213800f107e 0x3e0cd81b1108a 0x19b4011811f0355) (w 0x70c17482ad0cd6 0xcf418282790352 0x2043dc40238672 0x21a41508a870046)) (q (w 0x18144bd87b88047 0x21a467b8aef02f6 0x2144299810b0d3e 0x9bc106403d804a) (w 0xba40b981c30f72 0x6ac03e82ad00f6 0xca406b82a9024a 0xb8c01e8dbf0046)))) (q (q (q (w 0x8e15080110d66 0x14cc34f83330df1 0xba01ec02510a2 0x218401e8dbf037e) (w 0x8c3868037058e 0xa84007884110d2 0x1a52007c0110336 0x2af402040238022)) (q (w 0xf65708036805f 0x1063808281115d 0x214c478835b005d 0x104650802310aa) (w 0x28c00286370d7e 0xbc650803c805f 0x84c444402f801e 0x2963988852807b))) (q (q (w 0x4a017c177005d 0x192c57740d7811a 0x2c434182371b7e 0xa0429981e70236) (w 0x47e25384a88163 0x47c3ba8c911369 0x2c0c590411f855e 0xce419e8397060e)) (q (w 0x140415e8605118a 0x59c08f85490a8a 0x210c2b48bdb1c76 0x205c42386370082) (w 0x5dc1578bdf0d7e 0xbc422800f0046 0x66e62b884c824b 0x30d2092c02f024a))))) (q (q (q (q (w 0x15a471d83e5118e 0x1ba4020859902b6 0x205c0bb837d0c6e 0x3c092819b107e) (w 0xc2017c02f108a 0xc6562886b0e02 0x138c4ce83530161 0xdc05a87d5063a)) (q (w 0x214401882a10046 0x3c01788410146 0x9cc0ac891a801f 0x8e01b849d0e06) (w 0x34017c2a10051 0x3c0518023126a 0x1fc49340239942 0x5f406d8135025e))) (q (q (w 0xa8424e80a30c32 0x3c0118ca1063a 0x10614a83368063 0x198c5ef8167021d) (w 0x214a058c0e50cce 0xa1c56f80b5805e 0x28c011803110b6 0x36c03340239942)) (q (w 0x41c24e8189107a 0x1aea033c3150063 0x5f408583c90716 0x4424e82a10f9a) (w 0x19e007802300ce 0x1712072c003107d 0xa9c19d8d451be2 0x20dc4638a050082)))) (q (q (q (w 0x20f44a98151005a 0x39442682af111e 0x205c42385390dd2 0x212c422883f06fa) (w 0xc5c001884c8083 0x2942020c83f0082 0x20431e81a90386 0x9e414a87b5054e)) (q (w 0x211442582a1066e 0x19c41f800f0082 0x394426831d0046 0x8e007802300ce) (w 0x1061348b5b0031 0x1b8a033c0ad1269 0x1c1417c85f50032 0x8d417f8cdc820f))) (q (q (w 0xfc08386270026 0x41e2df83bf05f2 0x44087c695006d 0x24f2092cca10046) (w 0x874080801318e2 0x147c0118705093a 0x40609286bf001e 0x203400984310cbd)) (q (w 0x49638282810226 0x2b442981411269 0x40405182a1005e 0x406011800f1942) (w 0x1020acc01904d1 0x10634f851f0e0a 0x1ed402081871099 0x1c1424e8d41028e)))))) (q (q (q (w 0x3c011851f0fa2 0xcec15340418202 0x31dc15881730816 0xc4268817108e) (w 0x2440954147907e 0x9e43da808119fe 0x5f419c833702e6 0x5e407e831d0542)) (q (w 0xdf4001884d028e 0x4044228041107e 0x92a007c00f0046 0x2c430c40238a52) (w 0x10627182b3063a 0x174c048c31d1729 0x26741a980c68163 0x31a080c31d018f))) (q (q (w 0x1a416140c789c6 0x14b400940698286 0x36638180d8828f 0x49c4b684370025) (w 0x1c1428f8c7b0d06 0x4140c441278caa 0x332c36b82da82b7 0xb8c2b681130b0a)) (q (w 0xf8c5d082da82cf 0x108c2c285891996 0x5e62b6828b0226 0x16242e883531135) (w 0x15b408984230b0a 0x30f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,139103322161239),(2,67),(3,128108541542441),(4,8560081975006121230376),(5,132506184319063),(6,139103523578070),(7,140203169316904),(8,163),(9,14631420108),(10,604180029024783564175888056373),(11,76473007717344430653481012),(12,139103322218702),(13,1148557009375502524),(14,6912548881),(15,38388006936221095478083650),(17,9408920464112416833740),(18,15033172055),(20,1031441974760751156),(21,77380661380305078804144288),(23,1031441968183803944),(24,9408852905709556637736),(25,16980287575),(26,138552692973661),(27,16912449588),(28,9335137994716412035158),(30,16912310325),(31,1139543211977056444),(32,4612194983466309951554),(33,8523849841),(36,2271904730337415852984130781675561),(40,15301697621),(41,434183),(42,77077581330138584218648710),(43,77078356138419077612617814),(44,69827377815599),(45,262460819523979651252630994948),(46,4705979597358883394684320961953832),(47,72846562326921515114274992),(48,77380661380304522873405481),(49,9335065932723589333078),(51,8892344071106134507606),(52,70126183936239890450153512),(53,1139532216122646624),(60,79723788034088),(61,9195020328),(62,9798992004),(63,9195003944),(64,9731907624),(65,72846340952475784269037701),(67,68727664648261),(68,999917878961299497),(69,30528513247583674531389477),(70,633902378470275652668515172404),(71,9076883578784056729640),(72,8389492821),(73,2576168110887181696817338991837200),(74,954842294229278804),(76,7584186385),(77,6510329873),(78,9408979022453854183644),(79,139649050722388),(80,309517048790809816247446945796),(81,712789),(82,564565342234447607676690669620),(83,3556941843),(84,7382818857),(85,950360687451996212),(86,1139543211977130070),(87,999912929481638033),(88,68727060865109),(89,8560118009300698333224),(90,963825301610463272),(91,1393962651314563488336662372927397546437230636),(92,3911124121526621863942),(94,68726255525973),(95,8449622214436684669076),(96,2550308883),(97,119687788433222472697184272),(99,8560320664684242575420),(100,1148541615004549206),(101,172882053798822848574626307808197697978412),(102,508960090381541455),(103,1085494519158989007),(104,2271904730337415852980282490978345),(105,8892371100950639321293),(106,69826371182633),(107,5192928284428498146667626071605300),(108,1148557008704381143),(114,1139534415145893972),(115,9298113844447115911209),(116,47284704682005),(117,1819512526862622758),(118,10000425012),(120,17614299425299583302709274226899599426),(121,10000310324),(122,1031445275444158597),(123,14295408692),(124,1085494519158644788),(125,626470506440724837014913581108),(128,8560320664684242632789),(131,77078356138425126604996770),(132,1237124),(135,9408924963310440251444),(136,8523395679932774629508),(137,125905154768936),(138,959349742952816692),(139,1819524075560083488),(140,126455515504777),(141,8892393618947298459688),(142,42540407629096466699116233651738304636),(143,17614319710184462237963221587445792774),(144,7932991755690523558023),(145,1098979475155214388),(146,631422266265797937140041416744),(147,77077913376038260135616674),(148,9445881507353757278249),(155,7969714098256210960437),(156,20937491109218588311316098979652452384),(157,7584202797),(158,101165003055239),(159,8707894651364685422644),(160,828731057691598900),(161,8560118003803140194344),(163,140202699505868),(166,348491517758056674542464919523248844423341),(168,3911101593081916858415),(169,4686036006255144509462),(170,1108005919353659542),(172,5192928284428498160182274318516386),(173,10134560808),(174,77380144857960215316136109),(175,761904),(176,1787976885251268612),(177,1182078347511074713879857831663255667318620200),(178,122609976574048),(179,5213205735924578666224963732013096),(180,33854018585813373099032620),(181,123709756710964),(182,454910296910757896),(183,120960709206068),(184,77379554494590914934702240),(186,16979329111),(188,623994323872435739228702670888),(191,1013430876934627473),(193,7859159749997756579892),(194,144296340689158281091032394228289358675972),(195,574474002143670978683668430888),(196,9799016488),(197,15034138720),(198,50583239294995),(199,68725181546556),(200,534854477731978009061391564837),(202,117661972430864),(203,279806488733480985624857493553),(204,105014568730665),(205,138552692973652),(208,1085469776657268776),(209,9372081014205542219836),(210,10773132750418941878276),(211,10773348923201055662101),(213,9002857885867223318580),(214,633893310382394418246206496801),(215,90718635196456),(217,123709353992325),(218,1040450275608510599),(219,125905692565556),(220,125905155432500),(222,80273543823400),(227,1085469776657268881),(233,7584096341),(234,96218475716648),(235,127005338427432),(236,127004801294376),(237,4706091022844227415662246226894900),(238,95668719894569),(239,7969822190144960208936),(240,9003096605238333579460),(242,12415574057),(246,8322375767),(251,65289853135177458309890101),(253,101716705206312),(254,8523395679932775022742),(255,101716033871912),(256,62128782958640),(257,9003060547847702609960),(258,477405752508727300),(259,69827377856572),(260,572013784035156009),(261,128105520898088),(262,6789194543930004275240),(263,8560118009300832780328),(264,131957033582633),(267,9335137995816192155860),(269,1548449),(271,139104327958615),(272,262474119663534943666920865832),(274,8191327264454120103977),(275,7969961796234306789479),(276,4685950429614880342057),(277,436901396831920160),(278,8855477608954795319428),(279,37936372719621),(280,123709487374377),(281,393237),(282,102266259734690),(285,1148557009375371469),(286,1139534415615606897),(289,131949717749847),(290,69823015378970),(291,8388943889),(295,33853944789819433645621292),(296,73752777022234574898471045),(297,1031442526463107124),(300,139652204838999),(302,69825901404207),(304,972895725535682601),(307,139652339761278),(314,1031425481684066356),(315,9076811514592278274198),(318,15101190279),(319,4026966057),(320,132506789388328),(321,563012081197359145),(323,126458200227942),(325,128108608659496),(326,69826572509222),(331,132506789404712),(333,132503030849576),(334,77380144857966262831407249),(336,12415565864),(338,1099004210743418897),(339,463918595744006160),(340,846777893941313576),(341,69825901346903),(348,12550823988),(350,9408979020804720935127),(351,633898146676459607517467230240),(352,7969952787936882098216),(353,70126183868674899044253736),(354,123153825923159),(355,6788964831207721967668),(357,16107004001),(359,572025879267164226),(361,103916265316404),(362,53332622827552),(363,139103523487844),(364,67793163363561775000773786327532978220),(365,846777896022474804),(366,9002839868169239298100),(368,9002857882567748780084),(369,16980549684),(370,8523849822),(376,563017031214538822),(378,4094124054),(379,16912310364),(380,1148557009375387855),(382,8892393620049025999012),(384,118211795779636),(390,571997517233665424539738456211),(392,8389361723),(403,139100906020916),(413,56630687965263),(417,1842040974185308206),(428,4686036005705455689772),(432,7181492262),(433,1237045),(440,116561924366468),(441,125358017388676),(471,16443416628),(472,15053020595190753755202),(476,50583239294981),(477,932334193106534532),(479,1148557009174143191),(484,1013428127484280994),(485,38388006963244342912237628),(486,7315497030),(490,118761685901510),(498,2555860939762476901350322098241602),(505,9076798001586788524070),(510,69826572378191),(512,77379554463065167384600736),(515,10000244789),(518,2150145888650161199391493543239698),(519,1076479072627450006),(521,311992929939422362203087994946),(529,16443547700),(534,9335178535351878426641),(547,68010268680583497577914493),(552,9445746394417134674080),(567,62128917020713),(569,990910679573102740),(583,999917878962077846),(585,563003285842878544),(586,2150183033198864486649485104529412),(593,972894631594852404),(597,52232909922324),(604,563017027187785773),(605,71335183677961896652873934),(606,69827377897575),(607,563003285574164520),(612,67625804152854),(613,42540468488705584999568901700238418012),(614,2535563671855448907461402672087084),(634,572025878998433845),(639,216195324652363781),(649,623995533130310267332200071364),(650,12913288357382778961998),(696,9445746396066469290144),(698,76473450461726245939486926),(703,127008694264015),(715,262463237744544753136515039236),(717,972859992817410181),(718,4686036006255412953154),(719,8389607469),(720,77380661380308377741394082),(723,69827377602630),(732,1139534415615606868),(738,309517049787010576661472133124),(741,55531511914532),(742,959370087072161844),(743,1548385),(755,4686036006803893338153),(766,9445872477611964604468),(768,1135039063399170220),(769,77078319244940828349309135),(773,1139514621251829812),(778,1108004270018969747),(781,13503584177088541343790),(784,1022420481855488052),(786,1022418281489924148),(792,13429734148748914237484),(802,33854018585804027250196524),(809,633902378470167534938625310772),(810,1148550411634614491),(812,62871780490838325389951121),(813,66498890031600237200572468),(827,134698496589876),(831,1148557009375043636),(844,1026939476591665204),(862,74357940935341591244529842),(864,572025879736737840),(865,69826572312617),(871,9445881521099398504673),(873,72846562295392469364818062),(874,21104030014092484674631916113218715694),(883,1139534415213010996),(890,1153061708313092311),(893,1153061708313116862),(894,81922609545268),(904,508965038519410754),(905,1769950938648330244),(906,1787965337157812228),(908,1751958533056086060),(909,1823994134176776196),(911,7969961814928219332660),(912,222108932980768),(915,3318029),(921,3186967),(924,3173137245742448033796),(930,3252517),(935,252559716987521837668862312452),(936,262470492295757778017409187846),(942,1842030525603495980),(946,6509895697),(948,6788964824610383765556),(949,2474706541639984282934696663859250),(954,14942340130748496445506),(955,14610298737421724516418),(957,69827377405997),(959,135255031472341),(960,3318111),(968,77078356138423477672886324),(972,631425893485965109305076252724),(973,16912982191),(980,74659729681894428019818548),(981,30226355521101270649995270),(984,626473226745130295438434869281),(991,69827377619015),(996,77078356138425126940327988),(997,8523849825),(998,15101255878),(999,567041827846159105529970335794),(1005,9408979020804250681396),(1008,9372085527150213128245),(1009,563003285440143392),(1019,9335115478367811158180),(1025,596759038729724023150615363636),(1028,274854728797776962301364633666),(1029,314474552821491685660534865986),(1032,8302007711853611884596),(1033,1112490274037334068),(1042,9445746394409080692769),(1043,59380540940373),(1044,73752887684684618646315140),(1046,55531042127892),(1047,8892357587952733921380),(1051,170159960956072910758540519196124294455300),(1054,4026966036),(1068,1148550411231920273),(1075,7584096297),(1081,62129655382057),(1091,68725584339004),(1093,3726679202636424126496),(1095,6912925703),(1099,56631157776466),(1100,69827176570927),(1102,8523595859),(1104,56629546786838),(1106,1035947775090065607),(1107,69827176570983),(1108,1153061708313116883),(1113,9445881516149313994914),(1117,69827377725500),(1121,1013428675763421320),(1124,34156065519223753128034336),(1128,1013428673481703560),(1131,125358688600164),(1132,68727664844845),(1137,8523849838),(1139,16107003945),(1142,8892267504412428337297),(1143,626473226744648401480065556512),(1144,53332018831392),(1145,7583637536),(1148,1143996227424780340),(1150,262470492037476332793191841836),(1154,139103656788055),(1155,963872030854643752),(1156,9445872500154771898583),(1162,8523620443),(1168,1220661),(1171,10134519894),(1176,139103657705574),(1177,68723033915428),(1178,138552828133500),(1181,77380144799408472895103136),(1182,9445746397715736666272),(1184,8523595814),(1188,77078356151939224693342370),(1189,69826572460111),(1191,9003056068993060839629),(1193,4026966052),(1196,9335097462319832735908),(1197,434214),(1198,9371945884229978734734),(1199,69826572509225),(1200,486444291267928132),(1203,454892702644117542),(1204,69827377856604),(1206,9408884439714182652111),(1210,633898146676441616215547707565),(1212,1148555905367113890),(1213,7584202769),(1214,1148557009375502556),(1217,55531511914578),(1228,563009333827764284),(1229,68725651431484),(1231,55531042111558),(1236,1148553160883396798),(1237,122602056810528),(1240,55528894382125),(1248,8389042212),(1249,1148553160883421371),(1256,311992929939422362203222278210),(1257,1148550411634647175),(1263,1130522268155428991),(1271,8389492828),(1273,55531041751060),(1275,1148555359436914863),(1282,6241755206),(1286,69826572509254),(1289,9445746394417134698656),(1291,563017031214735420),(1294,972878685320429701),(1296,62126970707985),(1297,68727060865041),(1305,8855473099851636269140),(1319,20771337597365468786936038550950920238),(1327,8523849813),(1330,8389533737),(1331,9335151509363249086587),(1339,138553900974141),(1346,1144039658134085701),(1358,62128917086216),(1359,508960089911697440),(1365,60480052568105),(1367,1769972930760245286),(1369,7584178217),(1372,712723),(1374,53332421550148),(1375,69825498669088),(1376,1139543212379906212),(1378,8389304373),(1382,3020234784),(1384,56631426072617),(1386,1007654),(1390,508966137896763471),(1392,1024032),(1402,1040491),(1408,27491079364645),(1417,68725651152941),(1418,68726255427661),(1419,56631425687559),(1421,56631426277455),(1422,1135029716073300092),(1426,55531578957860),(1432,1548320),(1437,5839142919),(1440,1026940575633997924),(1441,77078319285472674971369662),(1445,8389533713),(1447,9076798002144061317270),(1451,8523726907),(1453,9408979023553701355727),(1456,1148557009039925461),(1457,8302021209458690121872),(1461,9445818460806795624557),(1466,981902380337037398),(1469,9335151509363249086651),(1472,56631627472937),(1473,67103352950408151892246566),(1474,73752887684684622807072900),(1477,9445872508951535780027),(1479,13221568582),(1483,633902378211985201893505482950),(1485,122408425186410819356295234),(1487,1004420928631717972),(1489,563012082606932016),(1502,56628070391844),(1510,53331616104480),(1514,9076798003793396162695),(1517,463924644199129120),(1519,6912622639),(1528,6510329941),(1533,9335065929974743072916),(1538,135255031472338),(1543,62128917299232),(1546,62129319985231),(1548,972878685320413319),(1555,9003096605238333579428),(1557,572019281391935567),(1561,55531511914516),(1563,68725651120160),(1565,68725986992195),(1566,972885833756622981),(1574,1450044),(1575,17114521813),(1576,55528894308372),(1579,1024097),(1582,8389042196),(1584,88255274414892394825711620),(1587,3557179412),(1589,794684),(1590,794677),(1595,8389042208),(1596,8523849781),(1597,9445881521099398504670),(1608,761877),(1616,696373),(1617,1153061708313141438),(1620,9335065929974743187604),(1623,9076770979996205965462),(1626,9002984002601856114836),(1631,1130531065322324095),(1637,73753035317191154599231637),(1638,9335137996365948010660),(1639,1040455223410622626),(1640,69827377766487),(1643,794672),(1651,563003285440069692),(1657,1080990362929848399),(1658,563000534513369133),(1668,1148557009375518910),(1674,2555860942180513008015369606545454),(1676,2751758353),(1684,6912647209),(1691,4094124070),(1692,6912614447),(1693,60480052543575),(1695,6510190624),(1696,1148550411231879313),(1697,1144032512986611838),(1698,311992929976338370547801489474),(1699,309519165997544756919495245870),(1701,62129185644621),(1703,563017029335531597),(1709,6510313489),(1713,1148557008704381135),(1722,152837888032786),(1728,8523726870),(1729,2576128491667288936085707345477676),(1735,222108462686240),(1740,62129789739056),(1743,53332153065540),(1744,56631627538473),(1751,26391030702085),(1752,119687567288493311217205314),(1766,1148550411634647206),(1768,9076870068535266394247),(1772,8389492795),(1778,139648111247486),(1785,62129655373895),(1787,972878685320413331),(1791,247607957346947703477079523334),(1793,1450109),(1802,10773132750418941878293),(1803,1842030525804879918),(1804,68726255476821),(1808,6912786473),(1810,3173137246292539392004),(1812,6912925737),(1813,1319612968828518444),(1824,7583793193),(1830,7584096348),(1832,13429788191944442880044),(1837,262474118076930293647676858374),(1841,68726725247027),(1843,46732801286149),(1854,335889),(1858,2400521),(1869,8892407130847169839230),(1878,14942245543610643791878),(1879,26391030841351),(1885,1044962115666583639),(1894,62125964075040),(1895,3154452512),(1896,1157564208629399648),(1902,222108462850094),(1907,1031444175731146949),(1909,1031441426817859781),(1920,139104395993301),(1926,56628405936150),(1938,1153061708514320559),(1948,60480052510807)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0404686f50025 0xae416e408d85f2 0x108c0478ccb046a 0x442b680f90226) (w 0x8c329408f852e 0x59c4b68ccb12b2 0xb8c2b6828b0226 0x59e0e988748047)) (q (w 0x58a0d4c2b90355 0x5dc69f8461179a 0x163c0b3835b09ae 0x8c028800508fa) (w 0x3c65080370542 0x27cc64885ca8363 0x58c0a5882c8377 0x133c1ad80051192))) (q (q (w 0x3a1403a414b89c2 0xfdc2eb897b034a 0x9c4cf8df306f6 0x1d61ad816d0836) (w 0x52c4c18d4b02c5 0x21841ad81bb00ea 0x11f42c781b110d2 0xdc0118051000a)) (q (w 0x8e0078ca10542 0x172c6a5807502c5 0x2322028c35b1306 0x1426b8bf10456) (w 0xa2c0c34075953e 0xa843b481668297 0x1354650800f0296 0x138c0a541638046)))) (q (q (q (w 0x5b6650800f02cf 0xa8416341878046 0x8c650818710c2 0x2e5a011c16310d2) (w 0x23401b41638d3a 0x4462b869d0c3e 0x61e00780231942 0x187c046816710d5)) (q (w 0x44007869d1942 0x21ac150814082cf 0x218434e861f011a 0x3c650802302ce) (w 0x142011c1870022 0x216c42b881b09ae 0x3c2c780a3016a 0x8c0c580231942))) (q (q (w 0x443ed893480a3 0x3c02880231942 0x28c48380a480a3 0x8c65084d50296) (w 0x8c0c58051001e 0xb8c6b181588047 0x14628f869d0e06 0xe3c0ec80790241)) (q (w 0xab40e182e880f3 0xdc401d82e10012 0xf8c300824d04ae 0x108c2c285891996) (w 0x3c2b6828b0226 0x441508cce8013 0xee0118ca1001e 0xb8c6b180631291))))) (q (q (q (q (w 0x28c650800f0022 0x5b449a40638046 0x2c442940a580c6 0x18c49a885b014a) (w 0x35a01dc0a30076 0x23a031c70516b6 0x1a746e6812503f6 0x174404840a58caa)) (q (w 0x1c1421b86570123 0x24d405286030026 0xa5c32a812700c6 0x1a74008803b0c3e) (w 0x8e0118ca1001e 0xee0118c6d1081 0x205c031c8470e21 0x2ae438a40a59096))) (q (q (w 0x3c06c80e48163 0xc205ac0230076 0x20da018c03b062e 0x317401680d79922) (w 0x211c18b81511096 0x21344998817107e 0x2d44268031055e 0x6844ba40318046)) (q (w 0x149c4e185a102c6 0x195414b861f0d3a 0xec01880b58e0a 0x4aa018c011001e) (w 0x42c0bd80790dfa 0xb8c21687b50102 0x3c01882a10d66 0x21040cd80231096)))) (q (q (q (w 0x294420403b8046 0xee011803b107e 0xa8424e88110459 0x210c4258a230f6a) (w 0x44028884d0012 0x3c018803b0a3e 0x8f44a440098046 0x3c00882e31ac6)) (q (w 0x8c01d884b0062 0x106c56e84848077 0x2cec058877706ee 0x1994353835706be) (w 0x210c2e98a171332 0x3c150831d02f2 0x20fc0188817108e 0x212c01d884d0012))) (q (q (w 0xc43ed80098046 0x21040cd8011001e 0x1f6c0cd40238046 0x2405a80228063) (w 0x892004c011001e 0x333a011cf0d01fa 0x17e404e403b83ca 0x28c42d40798d22)) (q (w 0x634336840c8103 0xc640a7846308ce 0xa4472082330612 0x239c002809d91e6) (w 0x29dc72040a58012 0x3663108cca8163 0x38aa090c2b90d79 0x3abc1848c6104f6)))))) (q (q (q (q (q (w 0x21438d81570392 0x260c1ae839d01be 0x112455e84ab095e 0x20cc21488f10272) (w 0x15245f883f1159a 0x5dc6c7872709ae 0x11f465086e9110a 0x21600480a510d2)) (q (w 0x21fc28f849d0111 0x496085859a81bf 0x8b407982470f82 0x144448851f093a) (w 0x29465080df0022 0xee2042c009010a 0x29404040df9b5e 0x3b344254081810a))) (q (q (w 0x2160bb80810012 0x212c14886b311dd 0x21340bb80810012 0x20442080850cee) (w 0x21418e846e810b 0x20442080091096 0x8c01d8844810b 0x21428f8011093a)) (q (w 0x2112011c0090102 0xefc02886050152 0x240408011109a 0x25201dc023010a) (w 0x211411680f3024a 0x147c425810b044a 0xec0118085093a 0x394011c0090102)))) (q (q (q (w 0x2044268081010a 0x14627f81f28077 0x2044258a650075 0x15c49a403b8012) (w 0x17e4a7805e80af 0x259c4d880e10b2d 0xabc733800518a2 0x339c31886cc8103)) (q (w 0x274c0cc408589aa 0x1c0443540959b9a 0xec18e806180c2 0x29666b8009066e) (w 0x21dc01b83070101 0x222430f8655023a 0x41c38281291102 0x440048337060a))) (q (q (w 0xcdc18e80a50076 0x386056803a8103 0xcdc070831d1269 0x20605280810146) (w 0x2967318d4f049d 0x1f8c2a4841905b1 0x1d743c78085066a 0x30ec26a83110e32)) (q (w 0x189c3054085817a 0x2f634f801b011a 0xec0088ca1006e 0x3960748c5081c3) (w 0x240518d2910de 0xec00880e1021e 0xec2e7801a81c3 0x186c557879681d3))))) (q (q (q (q (w 0x3a44298b811556 0x215442b89350396 0x9ec142806101c2 0x20401d86370dd2) (w 0x212074c0a30012 0x2c4c35f82f704f6 0xec31b808109aa 0xad405240858012)) (q (w 0x1334052c6670cda 0x388417483f7056a 0x72c43280050152 0x1dd2083c2851a72) (w 0x41c58a8b811c32 0x219443181cb01d6 0xec31b80e9010a 0x3a600480050102))) (q (q (w 0x2d0c009867300bd 0x33c6848b1d1352 0x1ba42d7856d012a 0x1a7404082790012) (w 0x17e01d80e90c3e 0x9fc2f98335057d 0xaf437a85010026 0x9e438082f9011a)) (q (w 0xda046c61f0d3a 0x17c046887701ca 0x3a4040803b0022 0x1f6a02fc0090146) (w 0x24d404a88d701ca 0xec008805f00ae 0x2405180e90b1e 0x15e01d800900c2)))) (q (q (q (w 0x21402b405f958a 0x216271805680c3 0x172c70c808b149d 0x21458a827b06b6) (w 0x14a45a1408590c2 0x200c2f780130d72 0x21430f80cf012a 0x207c432885100be)) (q (w 0x28c02b86bf00c2 0xec07480810012 0x209c0038b6a80af 0x39c01b40078ade) (w 0x49c1df85af10ee 0x2400880e10c3e 0x28c033803b00ae 0x53202fc0570076))) (q (q (w 0x88c382861f0caa 0x127404487bc80c3 0x147c004803b1a82 0x15c0408009051e) (w 0x10dc27184ca80cf 0x9b42d683890026 0x18437d868312f2 0x19c30f865518f6)) (q (w 0xec38282790022 0x147c34f808100be 0x294174406180ae 0x149c0e58561098a) (w 0x1c1413c8637000e 0x10f4142827b00be 0xec040828f032a 0x18402b82870012))))))) (q (q (q (q (q (q (w 0x2414781950302 0x1e03080570102 0x1c30f80910cb9 0x10f402f870504f2) (w 0x241478061032a 0x1e01d80570102 0x66c15e86050151 0x2e7c00380090076)) (q (w 0x211442080070dd2 0x38a44224057800e 0x1c02b883f0012 0x17e18a827e80af) (w 0xec00880310012 0xc602b80071082 0x16e202bcd290011 0x15c33f87c91166))) (q (q (w 0x213401d87050022 0x1b3c4224057800e 0x1c42686b300ae 0x15e01d80310e0a) (w 0x18600482310061 0x3884030837d107d 0x3012030c009000e 0x149c30f88a90d3a)) (q (w 0x2840f940678e0a 0x34640398337033a 0x57427e4073851e 0x1cc3da8859038e) (w 0x1afc40b88470022 0x19c41f8ab90e0a 0x270c2d080951086 0x187c32a85271946)))) (q (q (q (w 0x15c03088450d3a 0x1c1400480070022 0x313c003c03b0062 0xc669c8edc8013) (w 0x32d201dc4eb0025 0xebc229849b01ee 0x18626b884e80af 0x7c2027c04f0745)) (q (w 0x1912033c06f039a 0x10e4009406f84be 0x6040ef40738866 0x21600882348103) (w 0xeea045c0110c15 0x443c8408d8022 0x25600887988123 0x442050c01103b5))) (q (q (w 0x4418640a58022 0x38600883c88153 0x22ca072c0110cb5 0x440d040e78022) (w 0x176008805c81d3 0x2f205ac0110169 0x38c39c40118022 0x158a05ec2af01ba)) (q (w 0x43465740dd80e6 0x1144452408d811a 0x38e0be87cd1426 0x2ca083c56715a1) (w 0x1962087c20f0232 0x5841024111886a 0x12e025807c8233 0x1f2078c53b01e1))))) (q (q (q (q (w 0x141c1f2411d9052 0x24c444041278a06 0x170c377888c8253 0xcc44a412b8b8e) (w 0x21520a5c47d04ce 0x4a0a6c8830012 0x2442e40d381a6 0x244364157912a)) (q (w 0x24446415990a2 0xb543ba415d90ae 0x5dc69f8abf1736 0x58e1ac88e282c3) (w 0x171469d83fb112d 0x67c50286630cca 0x254c07f8cf50972 0xc841be82af111e))) (q (q (w 0x1c540b980c281ff 0xb455c8c77066e 0x223c5ef8c5d1382 0x30e18b8005055e) (w 0xabc07f84c90971 0x33c2ba40ff86fa 0xee279803a82cf 0x5b64a981a71079)) (q (w 0x61e43c800910a5 0x656145856d0fed 0x66642d80091125 0x99a0cdc1ed10ad) (w 0x1c427419d800e 0x62c056885c833f 0x69e350877e8343 0x38a0d8c00509e9)))) (q (q (q (w 0x2f463341bb9212 0x2f602982af000a 0x5420dfc6651131 0x21dc0f68221062a) (w 0x2f401980050362 0x6c43f089348383 0x70437480bd08fa 0x1d3c1bf804e8363)) (q (w 0x36c053802d0322 0x31740a8895b12a6 0x52c0c8c317009f 0x127c00280b510f2) (w 0x6c40cf8033007a 0x2d605e80250146 0x221443a81911121 0x127c0198005016a))) (q (q (w 0x9405181b1033e 0x29c6ff40b5817a 0xd4c20b839f06fe 0x20dc26284730aba) (w 0x21e406d802d0a4e 0x7dc62e815112a6 0xabc24f8005062e 0x28c0cf8033007a)) (q (w 0x29e05e802502fa 0x4bc33a81ff00a9 0x3bc22b8105170a 0x1560c4807b00fe) (w 0x154077c3630259 0x6241058df680ab 0x29c44a805501de 0x2d4490847d02fa)))))) (q (q (q (q (q (w 0x6c40cf8033093e 0x15605e80250146 0x1415780530f55 0x14e02a80bd0ade) (w 0x21ec002804f10dd 0xc5c0128287093e 0x2f423e80530252 0x5cc61b8184809f)) (q (w 0x11d400a84c50d52 0x6243de80bb08ae 0x5f4084812d026e 0x1f3c01680db06de) (w 0xabc4e0815118ba 0xc5c027856f0d2e 0x127c094887b000a 0x9423e8053050e))) (q (q (w 0x163c6358015817a 0x114c0fe404f862a 0x8e40b640538936 0x1d1470b8953067e) (w 0x107c0938db10762 0x2f7c00284270a7e 0x1562818507055e 0xf3c0788569023d)) (q (w 0x154153839f1ab6 0x2f7c44780050a0e 0x345202ac37d055e 0xa9c19d8427083e) (w 0x225c79c809b089a 0x12fc0948bdf00aa 0x11740278005007a 0x30a02ac033055e)))) (q (q (q (w 0xabc5ef80ff01ae 0x270462e802d062e 0xb6019803d002a 0x3f40b981370f85) (w 0xc5415782eb0672 0xb4490803d82fa 0x1540c5849f0066 0x15628a8548805b)) (q (w 0x2642af81810f6d 0x2d8403c85d10192 0x664035800d0e06 0x127c42f81a110ba) (w 0x24f45ba407990a2 0x2d8c0cc87050056 0x4b43db81891696 0x217c293817d026e))) (q (q (w 0x127c03c840706c6 0xb60168c6d10a2 0x15c449d802b0025 0xae382849f02fa) (w 0xf203ccc790059 0xaac284818b093e 0x13c03c81291242 0xaaa016c033005a)) (q (w 0xb405e403d8a12 0x4a401e8174805b 0x1dec0b14079926a 0x96403c84bf002a) (w 0x3e027802d001e 0xb40078ca1107d 0x3c23e80bc801f 0x561c483d4801f))))) (q (q (q (q (w 0x216a007c05f001d 0x3bac654402d8342 0x1dc03e404f97f6 0x21e417e888280bf) (w 0xa843128ccc80ef 0x1e600781130502 0x31aa04cc5010111 0x3b3c57a81611dba)) (q (w 0x22a04dc00502ee 0x1f140c186d9053a 0x103c20b84290d02 0x350c0bb8549195e) (w 0x3dc22e809b013e 0xec26284530936 0x3c004803702de 0x25c476895c814f))) (q (q (w 0x17b40538078816b 0x3c01b825301ee 0xb04409808c80f3 0x126c07b81130542) (w 0x236007825308a6 0x1e4436826110c5 0x13ac373849b02ce 0x5bc01d808d0012)) (q (w 0x1f203cc00f006e 0x1a840da83890c2a 0x26c7268892814f 0x3c004816f098a) (w 0x21a44af88628137 0x1b9c03c809b10da 0x5bc01d80a7011a 0x126c2298253006e)))) (q (q (q (w 0x1c4a03cc00f0012 0x12439a828500a2 0xe0415a80c50206 0x388430982e905de) (w 0x1406a86110396 0xec13c81108093 0x4b403680a103ea 0x146007817b01ee)) (q (w 0x214280826d015d 0x1adc65f86f10976 0x11ac37286a30d6a 0xb4c1b4892700a2) (w 0x2b040f0813f0326 0x4a42d7856d01f2 0x108c3b287b70092 0x17b40d086370336))) (q (q (w 0xdc019802f0052 0xea014c00f00f2 0x6c4be808b1e4a 0xcc014885f0e02) (w 0x6e0078079006e 0xa6019886710b5 0x3d4072827d009d 0xa40c5806b093e)) (q (w 0x3dc019802f0036 0x6e0078079006e 0xcf2027c00f0241 0xc60b08c6b0062) (w 0x181c6c080fd044d 0x3c1938b8a80a3 0x1f42598bd480d7 0x94c40981230026)))))))) (q (q (q (q (q (q (q (w 0xa84046849b02de 0x1f2c00d406d81ee 0xbe007802e80f3 0x3c089842300d9) (w 0xbc036c00f00ae 0x26e668801a811b 0x19409840a1811a 0x92403e807b041a)) (q (w 0x128c15c832d06de 0xb6c05582dd0246 0x108c07b82a1093e 0x3c089801b0d7e) (w 0x11f4050818b00cb 0x22453b408d811a 0x1afc17288bb0a02 0x2a40538ee68113))) (q (q (w 0x126c22981b500fa 0x28600782530602 0x126c0b784c50112 0x111a044c00f0036) (w 0x216c3db84310302 0x140424f84bd003a 0x2fc00982cf05ca 0x215c428849f02d6)) (q (w 0x234002801b0112 0x1e6007807901ee 0x7bc15681930305 0x1bc32281c505d2) (w 0xf2c2cf83050616 0x1447185c31c52 0x18dc037c00f0d4a 0x2fc0b5801307da)))) (q (q (q (w 0x3c00d849f01ee 0xc2c6a386488113 0xa4419e8337035a 0x1bc280850d0c1e) (w 0x22438482e511c6 0xfb437480050d7e 0x3dc05f816b0026 0x6c04d82c5093e)) (q (w 0x1e60468079001e 0x226292851b01a5 0xad417584810ed5 0x143435280050daa) (w 0x120c17a85e6811b 0x2342ec82f1040e 0xff425e86a505ca 0x62a046c8e30c1e))) (q (q (w 0x6c036806518ae 0x1b662b801a80cb 0x217c3e2810b0169 0x10c40be802b0a4a) (w 0x26e007816b0026 0x534050802b10bd 0x127c05f809b003a 0x3c07b806d02b2)) (q (w 0x28453281988143 0x1c408c40a18036 0x146cf8a9d0eee 0x157426289ee814f) (w 0x1dc044817d0ba2 0x11742b7809f1106 0x2fc00984310036 0x3c0b580f7093e))))) (q (q (q (q (w 0x4b203bce290056 0x159c07e8513171e 0x8440be8ad11142 0x3c211858f06fa) (w 0x1afc058887e8113 0x3743e2409f8036 0x1c24152817d02e2 0x6c35f84231126)) (q (w 0x3dc24f80bf02d6 0xf346a240a9801e 0x1b341ba86a7090a 0x131420a899b0d96) (w 0x1f04039817f012e 0xfb400d831d048e 0x2fc009862b0a46 0x940b580f7093e))) (q (q (w 0x27c0548a65001e 0x1435f88e70112 0x6c07b849f017e 0x284036802500ee) (w 0x6e007807900ca 0xa82032cd4710e5 0x3b403e406d801e 0xc9c022829b00ba)) (q (w 0x46c31086250116 0xa0408985ed199a 0x26ac24b4045801e 0xae416e8ccb0d12) (w 0x2cc03480e902ee 0x1374211807b021a 0xa0408987a9011e 0xb0a02ec00f0036)))) (q (q (q (w 0x213a034c07d00fe 0x17403440778202 0x108c09187a9011e 0x3c14081130036) (w 0xbc0368045006e 0x5dc03a405d801e 0x22c0d4808480eb 0x2cc0a185fd03aa)) (q (w 0x22a03cc00f00f6 0x1fc154814303ae 0x48c03c807d00d2 0xc240cb4079801e) (w 0x366419c850509b6 0x5dc379894b0a92 0x211c4258a33084e 0x5dc018407f800a))) (q (q (w 0x245403a803190fe 0x1400d807f15ea 0x224c0308e4c80eb 0xa2c00d80750113) (w 0x44c211803700f2 0x14e402e870b00da 0x1044494075801e 0x229c018409f829a)) (q (w 0x1435288bb14ee 0x213a018c2cb0d7e 0xb2c26e8031013e 0x1afc0bc80050036) (w 0x174036801b00ea 0x17400d8023001e 0x2641724023805e 0x211c02488448063)))))) (q (q (q (q (q (w 0x315c01b405d909e 0x2bd40244075801e 0x5dc0b08d8e8133 0x28600d8060813f) (w 0xd4c1cb81070b15 0x15241f88139157a 0x108c050817717e2 0x286007888d0bda)) (q (w 0x282054cb7b0109 0x108c613805d0132 0x6c31b80070bda 0x27c0a640a1801e) (w 0x309c05080ab90f6 0x28600785ed0846 0x1c438d80c10319 0x3ac04c806100ce))) (q (q (w 0x72c5de836103e2 0x176055800700ba 0x3ec311808b0151 0x64c0db805d042e) (w 0x108c03a85ed0142 0x3c00d8637000a 0x27c42f405d8046 0x6c02e8857000e)) (q (w 0x27a02ec023000a 0x174011800511ce 0x17400d80070112 0x3b402580b88047) (w 0x12e00780db01e6 0x1da02ec1d50285 0x11401b803519a2 0x1c089828100da)))) (q (q (q (w 0xd600780230036 0x16bc7148ebb1209 0x334449a8209120a 0xd40ce847d0036) (w 0xd6011801b08fa 0x28c03c828b00fd 0x11f400d8423126a 0x334400782a10226)) (q (w 0x19e00d800704b2 0x334449a8867043d 0x19c12c847d0036 0x8c29c80350e16) (w 0xb6a011c01b000e 0x3c00d842301b2 0x1f41568274806b 0x3c07e810d05da))) (q (q (w 0xc7462680b280cf 0x48c034803700f6 0x44c14082a1008a 0x1de007858f0846) (w 0x98203fce29003d 0x5d40568089893a 0x67c03b807f006e 0x8c4208847000a)) (q (w 0x2b203bc00f0036 0x21431180fb0006 0x6c01b870700d6 0x1674001c00f01f2) (w 0x21040cf8077108a 0x1400d88471096 0xa84022406b8046 0x3c0d54045801e))))) (q (q (q (q (w 0x1fe00782e080ef 0x3ca04cc00f05b5 0x3c0d2409f801e 0x2a600782e28143) (w 0x108a055c00f075d 0x3c15c40ad801e 0x2c600781b8815f 0x22a05ac00f0601)) (q (w 0x3c33f408b801e 0x2f600786988177 0x1c7a05fc00f02dd 0x3c04840c1801e) (w 0x25600780948123 0x23e2061c00f0f51 0x3c2e640c5801e 0x5e00780168193))) (q (q (w 0x200a069c00f01ed 0x3c0a040d7801e 0xde007803681b3 0x3e206dc00f0229) (w 0x3c37340dd801e 0x3ae007816a81cb 0x44a076c00f1025 0x3c0d740ef801e)) (q (w 0x3ce007812281e3 0x3ea07ac00f0405 0x3c70a40f7801e 0x3ee007817881f3) (w 0x23a008c00f0021 0x3c02b408f801e 0x22c03d805c801f 0x1b4079803500d2)))) (q (q (q (w 0x1d4202bc0ef015a 0x19b415b8b1b162e 0xbbc17489410cd6 0x57c13c820d0386) (w 0x119a02ec4cf1922 0x8cc76e818d1d5a 0x7441068279066e 0x2e0a07fc1c3039e)) (q (w 0x2504033866b0a02 0x3cc02e80ff05d2 0x3d407780ad00da 0x2214036849d00ae) (w 0x2b4017804510d2 0xdc2c78023000a 0x122022c06b0146 0x28c0d0808910ca))) (q (q (w 0x406022802300d6 0x216a081c49d0375 0x11408088690112 0x11603580a30046) (w 0x684008810310d9 0x8c76880a30b1e 0x664022806b006e 0x4603580a3008a)) (q (w 0x1dc18280ef018d 0x1ec05980e9015e 0x2b403680f300d2 0x4414080ef0b1e) (w 0x1240ac404580d6 0x114011800b10ca 0xba42cf80d08093 0x1a9406a86130c22))))))) (q (q (q (q (q (q (w 0x1c1b080a304ce 0x8c400d80698396 0x1ac00880450092 0x19b415a80b6808b) (w 0xba402c87bf0b3e 0x12635281cb1c42 0xd0c10388870195 0x3b41f9405985b2)) (q (w 0x169c6a7804b0b26 0x33cc2cf805909be 0xb9447185010c26 0x15bc23e81990d4a) (w 0x3bc442858f000a 0x1ac051802f00da 0x224a02cc0450022 0x6c2b780070092))) (q (q (w 0x440228059110a 0x299a008c06b000a 0x181431186ef0116 0x2b42f680f7042e) (w 0x96c04240458036 0x37640098645009e 0xfec06b85d10bde 0x238c172859f0c0a)) (q (w 0x56402280370d4a 0x15b406e80cf0d42 0x218c434818b0016 0x44011801b015a) (w 0x242400180e28017 0xe401b8707093a 0x43a001c0370146 0xd4047879b1c06)))) (q (q (q (w 0x3bc140806d0186 0x5a201cc6bf0036 0xb94471830b0636 0x29dc1e540458796) (w 0x772024c6bf10f6 0x16946e8804504b6 0x1447186050b86 0x2940588082809f)) (q (w 0x1274085852102aa 0x16635080cf0b5e 0x15b42d786a1009d 0xc01c80050092) (w 0xe603580110016 0x4401c80590299 0xe6005806b0146 0xc140f7819300fd))) (q (q (w 0x1141e5827b038a 0x99c52f80028093 0x1ac01c801b000e 0x1b5c01a40038016) (w 0x1b40ca828b00f2 0x8b201ac0ad01de 0x42c2908277002e 0x54350849d0ada)) (q (w 0x2c051885b093a 0xc008887f00d6 0x6c03680fa8073 0x12407e8b4e809f) (w 0x8404f804f040a 0xb942cf8501045a 0x1a8401c80370d4a 0x28c0cc885b093a))))) (q (q (q (q (w 0x2c001888510fe 0x14056806b0022 0x1aac25286f08007 0x17407f828c8017) (w 0xd403c886301ea 0x2b4077806d0e16 0x21043748637000a 0x8c00188650036)) (q (w 0x21040028037013a 0x8c00188650036 0x2112008c0030086 0xc008849d00a2) (w 0x8601b80350036 0x1e3c3208e5108c1 0x23f438c842106aa 0x19943558379039e))) (q (q (w 0x4ec4538a0d051a 0x142b7860716ae 0x1ba401080030256 0xc1402580988073) (w 0x202021c33702be 0x8343de81c300ce 0x3cc24e8279052a 0x12607780ad00da)) (q (w 0x10c23182011855 0x3d4024815f0466 0x4ac01c806d00ae 0x3bc3748003015a) (w 0xd40108011006e 0x10040704021806e 0x1b438487cd02fa 0x1afc00886e9093a)))) (q (q (q (w 0x8601080030c6e 0xe64228a3301a9 0x63423181bf00b5 0xc640a4814f01be) (w 0x390419e812b0612 0x18dc00d82910072 0xe601080030dd2 0x540528155002d)) (q (w 0x1a842b6810b0a42 0xdc0088039093a 0x71456a88988023 0x445328020802f) (w 0x13c14340118006 0x6c0ba8935097a 0xbc00186370046 0x57c05c40218022))) (q (q (w 0x8fc02d402f8466 0x7bc69b8071056e 0xba01cc1f305d2 0x5c72080390392) (w 0x8400182910d86 0x6c008883f10ae 0x211c0468934805f 0x6c2b780a302ea)) (q (w 0xc01080110046 0x1c42f4011805e 0x217c24e88c28043 0x15c07a810b00da) (w 0x1b442f80ad006a 0xbe008801b000e 0x55c02780411105 0xc31b8005005e)))))) (q (q (q (q (q (w 0x4400d800702ba 0x440ac801b033e 0x440cf80a30046 0x940ac402f8036) (w 0xe604f8124806b 0x14841188883014a 0x1c15280418f8a 0x127400d8011015a)) (q (w 0x4401a802f0006 0x6c008819d0046 0x4601c822c8007 0x1fa00dc7cb006d) (w 0x11c34081771662 0x42c01d8373195e 0x2fc05a800f0936 0xc22980ab01a6))) (q (q (w 0x58408b8c6a8047 0x8c00d402f82ee 0x42c61e8b848037 0x2ac06980b50936) (w 0xba011c00308a6 0x6e002801b108e 0x1400d8857005d 0xdd471088628037)) (q (w 0x594247806d00a6 0x3c24d810b0046 0x6e00d88511082 0xbe0028af5005d) (w 0x199444e88090ddd 0x13840058c91105a 0x35d439987408017 0x19b4225824101f2)))) (q (q (q (w 0x118423389610b96 0x2c54405403986b6 0x218400580388087 0x10a01cc00310ca) (w 0x2c0411940439c32 0x118423385cb0cda 0x219401c835b0016 0x6c002802f10c2)) (q (w 0x134c445400b8006 0x1f407880988037 0x2a017c0c901a6 0x33440054039807a) (w 0x211414b8eba807b 0xdc01c80330016 0xdc10f800b0146 0xda01cc03d0016))) (q (q (w 0x8a2023c00b0066 0x28c0238847102e 0xe601e800b0072 0xe4002804700c5) (w 0x21da01cc00b0146 0xe2023c00305ae 0x2e0058025007a 0x2c2c787070205)) (q (w 0x96001887510a6 0xe62b2821b007d 0x242400c8b41105e 0xc383849d0afe) (w 0x21d4005802510de 0xc43b800310a6 0x9423e8046804b 0x208c29c801e804b))))) (q (q (q (q (w 0xc005802510e2 0x69c52f8842807b 0xf443780030016 0xf60018853004a) (w 0xfe097815b0269 0x2c24f806d02fa 0x143c172404981a6 0x124069804b80de)) (q (w 0x9401e80a31086 0x39442d40258006 0x170c00f403d9e02 0x14005853911c6) (w 0x8c42b83ca803f 0x1400f831d00da 0x7e005803d006e 0x72c12e80d105d1))) (q (q (w 0xb9447183fb0b86 0x167401286a511b2 0xdc00f88e30b86 0x7e002800b007a) (w 0x3040998a1d0379 0x1274036817d0216 0x38a027c00b007b 0x10dc01c4051893a)) (q (w 0x1442bf80190026 0x6624e87071212 0x39f43e085210021 0x1274130801910fe) (w 0xb401b804f0016 0x10a008c00b0a72 0x215c012800b0a72 0x7c002804f107e)))) (q (q (q (w 0x134712402d8022 0x7cc0f782e9004e 0x1140a9827b038a 0x440028031004f) (w 0x2c24e802515ea 0x1a40134031805a 0xb457a8011000a 0x7c018883f004a)) (q (w 0x127c069803e8023 0x914049401f82fa 0x22ec19b8173028a 0x1a9418e859f15c2) (w 0x211c29c8175006e 0x2c008801f0146 0x11f4006402580da 0x44001800b006e))) (q (q (w 0x34c0258010804f 0x472016c025004e 0x4d460c812f01b6 0x2ac24f80d302fa) (w 0x38a416740318006 0x1401688470022 0x4401280270146 0x127c06988d08023)) (q (w 0x9e036801e804b 0x32016c95f0021 0x63402d40398006 0xfe001884301be) (w 0x1ec2021cc331089 0x5411e855d082e 0xc64184803f0086 0x8cc19e812b13be))))))))) (q (q (q (q (q (q (w 0x1ba400b8e4102be 0x12740be85210152 0x44148810b01ca 0x2c01c803d005a) (w 0x209419c4015806e 0xc7400582e51176 0x174c18e81a2802f 0x127400b402d90a6)) (q (w 0x18dc35f87090016 0x1afc01686e90022 0xc3748011002a 0x1c643a080a0802f) (w 0x28c0248842805b 0xba201fc003002e 0xb433580011cb6 0x360c0438b250aee))) (q (q (w 0xc2c18d85c30c1e 0x25a410388e305ca 0x12f435280170ba6 0x601f80150022) (w 0xcf418581ad00c9 0x183c280850d1c82 0xa4447182e50d82 0x1c2400b800b0002)) (q (w 0x5435f80110c6e 0x2182000c0050dd2 0x1c036803118ae 0xc43c8009008e) (w 0x14d40a3400b8002 0x34c42f80950476 0x152008c0010046 0x1e042138c0f182a)))) (q (q (q (w 0xd40cc81770e42 0x15a40ae80310022 0xcc000806d0016 0x2a1455e4011806e) (w 0x2fc400d8bdb13a2 0x1c01e803502ee 0x6742b4800502ba 0x44005819f0146)) (q (w 0x242008c0030002 0x39c01d80130a5a 0x5611d87010176 0x67a00bcc570021) (w 0x5c0ac801f01b2 0x4036800b0022 0x315c01380348017 0x2c051819f0022))) (q (q (w 0x7c01a400b8002 0x8c0cf401198ae 0x5e000806d10be 0x1840bb8bcd0271) (w 0x223401e8035157a 0x2a14000845d10be 0xc0008005002e 0xc462b8034802f)) (q (w 0x1b40cf8033112a 0x5e00b80a30002 0x27dc045813d005d 0x303c21685010f6e) (w 0xd40bb80150332 0x53405586b30072 0x24069806d0016 0x2e0008017000e))))) (q (q (q (q (w 0x1b4005801110b9 0x400b8009000e 0xd401380068017 0x2c019803718ae) (w 0x2e0008017000e 0x90a008c001033d 0x4943e2401798ae 0x2fc5c284c51ab6)) (q (w 0x405584530936 0xcc03a401b8006 0x4436801b10be 0x1d200fc001018a) (w 0x400f8035002a 0x66200ac001033e 0x21a400b801f8002 0x7404d4015802a))) (q (q (w 0x217c0d3800f1106 0x17a007c0010016 0x5e24f80250b36 0x1b4c36583750991) (w 0x3a6c2628525012e 0x37940d982510026 0x91c3e2801701fa 0x2ac6d08883063a)) (q (w 0x21e424f80bd01d6 0xdc001800b0002 0x314007847d001a 0xc0008015109e) (w 0x340158010801b 0x177c6a2400d802a 0x1b2c1f684870d4e 0x131400986cd1336)))) (q (q (q (w 0x3f4084855d0366 0x91c3e0801700e6 0x90c0be8527063a 0x34c075849f017a) (w 0x20cc4498539003e 0x2c0008875110a 0x54006884b0006 0x31400d8028801b)) (q (w 0x2c01a800d0c6e 0xc0c3400f8002 0x2401440118002 0x3c31b80370016) (w 0x401b800d006a 0xa445d180108013 0x40058035084e 0x1b140668494801f))) (q (q (w 0x17640538e41045e 0x2acc1418ba30c92 0x3421382910926 0x24002800f0016) (w 0x67c000800d006a 0x39401c40058002 0x140cf8a65006e 0x16000800b001a)) (q (w 0x34fc209400988ba 0x20ec4468bf102ee 0x40518a85157a 0x28c0ac8003000a) (w 0x63a006c001000a 0xd6c00c8895063a 0xc000800510f2 0x224c5108040801f)))))) (q (w 0x8424e835b001e 0x2c00088790146 0x340018009000a 0x9000e) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h27 h28 h31 h32 h36 h44 h52 h58 h60 h64 h76 h79 h91 h96 h100 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4037,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1028,(R u101 Z1985 101),Z2803⟩,⟨⟨(R u76 Z184 76),Z4152,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u32 Z1191 32),Z2183,(R u121 Z2938 121)⟩,⟨(R u27 Z532 27),(R u85 Z1490 85),Z2382,Z3292⟩,⟨(R u76 Z821 76),(R u36 Z1775 36),Z2586,Z3694⟩⟩,⟨⟨⟨Z35,Z4086,Z35,Z35⟩,(R u21 (R Z1059 u5 5) 21),(R u36 Z2023 36),Z2838⟩,⟨(R u79 Z346 79),Z1221,(R (R Z2270 u100 100) u124 124),(R u121 Z3039 121)⟩,⟨(R u76 Z604 76),Z1518,(R u79 Z2415 79),Z3351⟩,⟨Z901,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2627,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4115,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1083 21),(R Z2059 u100 100),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z414 1),Z1288,(R u101 Z2322 101),Z3166⟩,⟨(R (R Z669 u69 69) u78 78),Z1659,Z2450,Z3488⟩,⟨Z934,(R u101 Z1898 101),(R u37 (R u21 Z2710 21) 37),Z3914⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4133,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1142 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2911⟩,⟨Z469,Z1338,(R u14 Z2347 14),Z3207⟩,⟨(R u79 Z767 79),Z1729,Z2485,Z3547⟩,⟨Z985,(R u101 Z1936 101),Z2771,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4042,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1034,(R u101 Z1995 101),Z2812⟩,⟨⟨Z286,Z4158,Z286,Z286⟩,(R u32 Z1196 32),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2942 121)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u32 (R u14 Z1503 14) 32),Z2388,(R (R Z3312 u96 96) u124 124)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1808,Z2591,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4090,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1064 85),(R u36 Z2029 36),Z2842⟩,⟨(R Z378 u136 136),(R Z1230 u96 96),(R u37 Z2284 37),(R u57 Z3112 57)⟩,⟨(R u76 Z611 76),Z1544,Z2420,Z3380⟩,⟨Z908,(R u37 Z1873 37),Z2644,Z3872⟩⟩,⟨⟨⟨Z87,Z4119,Z87,Z87⟩,(R u85 Z1104 85),(R u57 Z2070 57),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R Z429 u137 137),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2332,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z683 14),(R u37 (R u1 Z1678 1) 37),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3496⟩,⟨(R u27 Z944 27),(R u37 Z1906 37),(R u101 (R u85 Z2736 85) 101),Z3984⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4137,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1158 85),Z2144,(R u57 Z2926 57)⟩,⟨Z479,(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),Z2358,Z3211⟩,⟨(R u79 Z773 79),Z1755,(R u57 Z2490 57),Z3635⟩,⟨Z992,(R u101 Z1941 101),Z2777,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4046,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1038,(R u101 Z1999 101),Z2823⟩,⟨⟨(R u79 Z331 79),Z4163,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u32 Z1200 32),Z2219,(R u121 Z2977 121)⟩,⟨(R u79 Z556 79),(R u14 Z1510 14),(R Z2404 u15 15),Z3318⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1812 u100 100),Z2607,Z3813⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4094,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1069 85),Z2045,Z2852⟩,⟨Z401,(R u57 Z1242 57),(R Z2299 u173 173),Z3129⟩,⟨(R u76 Z615 76),(R u79 Z1599 79),(R u79 Z2426 79),Z3418⟩,⟨Z924,(R u37 (R Z1888 u5 5) 37),Z2677,Z3904⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4124,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1108 85),Z2086,Z2901⟩,⟨(R u65 Z443 65),Z1322,(R u14 Z2339 14),Z3188⟩,⟨(R u14 Z690 14),(R u101 (R u65 Z1704 65) 101),Z2472,Z3506⟩,⟨(R u27 Z956 27),(R u37 Z1911 37),Z2753,Z3996⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4142,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1168 85),Z2164,(R u121 Z2930 121)⟩,⟨Z495,(R u76 Z1434 76),Z2369,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z777,(R Z1760 u100 100),Z2548,Z3651⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1960 37),Z2792,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4082,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1044 21),(R u36 Z2016 36),Z2829⟩,⟨Z336,Z1214,Z2250,(R u121 Z2981 121)⟩,⟨(R u76 Z598 76),(R u32 (R u14 Z1514 14) 32),Z2411,Z3323⟩,⟨Z897,(R u36 Z1822 36),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3821⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4100,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1077 21),Z2052,Z2862⟩,⟨Z405,(R u121 Z1268 121),(R u101 Z2311 101),(R u121 Z3143 121)⟩,⟨(R (R Z644 u5 5) u15 15),(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),Z2435,Z3427⟩,⟨Z929,(R u101 Z1892 101),(R (R Z2697 u100 100) u124 124),Z3909⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4128,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1112 85),(R u121 Z2102 121),Z2907⟩,⟨Z455,Z1331,Z2343,Z3200⟩,⟨(R (R u14 Z696 14) u142 142),(R u36 Z1725 36),Z2478,Z3522⟩,⟨Z972,(R u101 Z1932 101),Z2767,Z4004⟩⟩,⟨⟨⟨Z173,Z4147,Z173,Z173⟩,Z1182,Z2168,(R u121 Z2934 121)⟩,⟨Z505,(R (R Z1470 u31 31) u157 157),(R Z2378 u78 78),Z3260⟩,⟨(R u32 Z797 32),(R u36 Z1771 36),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3666⟩,⟨Z1018,(R u37 Z1971 37),Z2796,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4039,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1031,(R u101 Z1986 101),Z2804⟩,⟨⟨(R Z190 u100 100),Z4153,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1192,Z2188,(R u121 Z2939 121)⟩,⟨(R (R Z534 u12 12) u15 15),(R u85 Z1493 85),Z2383,Z3293⟩,⟨(R u21 (R u1 Z836 1) 21),Z1784,Z2588,Z3703⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4087,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1060 85),Z2025,Z2839⟩,⟨(R Z349 u69 69),Z1224,Z2276,Z3105⟩,⟨(R u76 Z605 76),(R u14 Z1519 14),Z2416,Z3352⟩,⟨Z903,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2641,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4116,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1085 21),(R Z2060 u100 100),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z415 1),Z1296,Z2325,Z3168⟩,⟨(R u14 Z674 14),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3489⟩,⟨Z936,(R u101 Z1901 101),(R u37 (R u21 Z2716 21) 37),Z3916⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4134,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1154 u31 31) u151 151),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2923 57)⟩,⟨(R u14 Z476 14),Z1339,(R u14 Z2348 14),Z3208⟩,⟨(R u79 Z768 79),Z1730,Z2486,Z3550⟩,⟨(R Z988 u91 91),(R u101 Z1937 101),Z2774,Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4043,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1035,(R u101 Z1996 101),Z2813⟩,⟨⟨Z289,Z4159,Z289,Z289⟩,(R u32 Z1197 32),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2943 121)⟩,⟨(R u79 (R u76 Z545 76) 79),(R u32 Z1504 32),Z2390,(R (R Z3315 u96 96) u124 124)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1809,Z2592,Z3773⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4091,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1065 85),(R u36 Z2030 36),Z2849⟩,⟨(R Z379 u136 136),(R Z1232 u96 96),(R u37 Z2287 37),(R u57 Z3117 57)⟩,⟨(R u76 Z612 76),(R (R Z1547 u78 78) u96 96),(R u79 Z2421 79),Z3384⟩,⟨Z920,(R u37 Z1874 37),Z2645,Z3899⟩⟩,⟨⟨⟨Z88,Z4120,Z88,Z88⟩,(R u85 Z1105 85),(R u57 Z2074 57),Z2887⟩,⟨(R u65 Z434 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u14 Z2333 14),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z684 14),(R u101 (R u65 Z1692 65) 101),Z2462,Z3500⟩,⟨(R u27 Z945 27),(R u37 Z1907 37),(R u101 (R u85 Z2742 85) 101),Z3989⟩⟩,⟨⟨⟨Z139,Z4139,Z139,Z139⟩,(R u85 Z1159 85),Z2154,(R u57 Z2927 57)⟩,⟨(R Z483 u12 12),(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),Z2361,Z3225⟩,⟨(R u79 Z774 79),Z1756,Z2511,Z3639⟩,⟨Z995,Z1957,Z2778,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4048,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1039,(R u101 Z2000 101),Z2824⟩,⟨⟨Z333,Z4164,Z333,Z333⟩,Z1201,Z2220,(R u121 Z2978 121)⟩,⟨(R u76 Z594 76),(R u32 Z1511 32),(R Z2406 u15 15),Z3319⟩,⟨Z883,(R Z1813 u100 100),Z2613,Z3816⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4095,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1073 85),Z2046,Z2855⟩,⟨Z402,(R u57 Z1245 57),(R u101 Z2304 101),(R u121 Z3132 121)⟩,⟨(R u76 Z616 76),(R (R Z1601 u91 91) u96 96),(R u79 Z2427 79),Z3422⟩,⟨Z925,(R u101 Z1889 101),Z2680,Z3905⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4125,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1109 85),(R u121 Z2093 121),Z2902⟩,⟨(R u65 Z446 65),Z1325,Z2340,Z3197⟩,⟨(R u14 Z691 14),Z1712,Z2473,Z3517⟩,⟨Z959,(R u37 Z1913 37),Z2764,Z3998⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4143,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1169 85),Z2165,(R u121 Z2931 121)⟩,⟨(R u76 Z499 76),(R (R (R Z1442 u91 91) u96 96) u124 124),Z2372,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u32 (R u14 Z791 14) 32),(R Z1761 u100 100),Z2551,Z3661⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1961 37),Z2793,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4083,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1048 21),(R u36 Z2017 36),Z2830⟩,⟨(R u79 Z343 79),Z1215,(R u76 Z2253 76),(R u121 Z2982 121)⟩,⟨(R u76 Z599 76),(R u32 Z1515 32),(R u79 Z2412 79),Z3325⟩,⟨Z898,(R u36 Z1825 36),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4101,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1078 21),Z2053,Z2863⟩,⟨Z406,(R u121 Z1271 121),(R u101 Z2316 101),(R u121 Z3144 121)⟩,⟨(R u79 Z656 79),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z2437,Z3430⟩,⟨Z930,(R u101 Z1894 101),(R (R Z2698 u100 100) u124 124),Z3910⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4129,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,(R u121 Z2106 121),Z2908⟩,⟨Z459,Z1335,(R u14 Z2344 14),Z3204⟩,⟨(R (R u14 Z697 14) u142 142),(R u36 Z1726 36),Z2482,Z3524⟩,⟨Z981,(R u101 Z1933 101),Z2768,Z4007⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4148,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u32 Z1187 32),Z2169,(R u121 Z2935 121)⟩,⟨(R Z510 u78 78),(R u85 Z1475 85),(R Z2379 u78 78),Z3261⟩,⟨(R u79 (R u76 Z808 76) 79),(R u36 Z1772 36),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3668⟩,⟨Z1020,(R u37 Z1972 37),Z2797,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4040,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1032,(R u101 Z1987 101),Z2806⟩,⟨⟨(R Z270 u5 5),Z4154,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u32 Z1193 32),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2940 121)⟩,⟨(R u79 (R u76 Z539 76) 79),Z1500,Z2385,Z3298⟩,⟨(R u21 (R u1 Z842 1) 21),Z1785,Z2589,Z3752⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4088,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1061 85),Z2026,Z2840⟩,⟨Z353,Z1227,(R u37 Z2278 37),(R u57 Z3106 57)⟩,⟨(R u76 Z606 76),(R u14 Z1520 14),(R u79 Z2417 79),Z3359⟩,⟨Z904,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2642,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4117,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1086 21),Z2064,(R (R Z2882 u52 52) u184 184)⟩,⟨(R u1 Z420 1),Z1305,Z2329,Z3178⟩,⟨(R u14 Z675 14),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3491⟩,⟨(R u27 Z941 27),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2719 21) 37),Z3917⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4135,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1156 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2924 57)⟩,⟨(R u14 Z477 14),Z1340,(R u14 Z2349 14),Z3209⟩,⟨(R u79 Z771 79),Z1732,Z2487,Z3613⟩,⟨Z989,(R u101 Z1938 101),Z2775,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4044,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1036,(R u101 Z1997 101),Z2814⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4160,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1198,Z2217,(R u121 Z2944 121)⟩,⟨(R u76 Z547 76),(R u14 Z1506 14),Z2394,(R (R Z3316 u96 96) u124 124)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1810,Z2593,Z3774⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4092,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1066 85),Z2031,Z2850⟩,⟨Z386,Z1235,(R u37 Z2290 37),(R u57 Z3118 57)⟩,⟨(R u76 Z613 76),(R (R Z1550 u78 78) u96 96),(R u79 Z2424 79),Z3412⟩,⟨Z922,(R u37 Z1882 37),Z2646,Z3900⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4122,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1106 85),(R u57 Z2076 57),Z2896⟩,⟨(R u65 Z437 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2335,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z685 14),(R u101 (R u65 Z1698 65) 101),Z2466,Z3501⟩,⟨Z946,(R u37 Z1908 37),(R u101 (R u85 Z2745 85) 101),Z3991⟩⟩,⟨⟨⟨Z141,Z4140,Z141,Z141⟩,(R u85 Z1166 85),Z2158,(R u57 Z2928 57)⟩,⟨(R u76 Z488 76),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2366,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z775 79),Z1757,(R u121 Z2516 121),Z3641⟩,⟨Z1001,Z1958,Z2790,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4049,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1040,Z2009,Z2826⟩,⟨⟨(R u79 Z334 79),Z4167,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u32 Z1202 32),Z2221,(R u121 Z2979 121)⟩,⟨(R u76 Z596 76),(R u32 (R u14 Z1512 14) 32),(R Z2408 u15 15),Z3321⟩,⟨Z894,(R Z1814 u100 100),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3817⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4096,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2047,Z2856⟩,⟨Z403,(R u57 (R u27 Z1248 27) 57),(R u101 Z2307 101),(R u121 Z3137 121)⟩,⟨(R u76 Z617 76),(R u32 Z1620 32),(R u79 Z2428 79),Z3424⟩,⟨Z926,(R u101 Z1890 101),Z2686,Z3907⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4126,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1110 85),(R u121 Z2096 121),Z2903⟩,⟨(R u65 Z449 65),Z1328,Z2341,Z3198⟩,⟨(R (R u14 Z693 14) u142 142),(R u36 Z1723 36),Z2475,Z3519⟩,⟨Z968,(R u37 Z1915 37),Z2765,Z4000⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4144,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1170 85),Z2166,(R u121 Z2932 121)⟩,⟨(R u76 Z500 76),(R u21 Z1452 21),Z2376,Z3258⟩,⟨(R u14 Z792 14),Z1765,Z2560,Z3663⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1969 37),Z2794,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4084,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1050 21),Z2019,Z2832⟩,⟨(R u79 Z344 79),Z1218,(R u76 Z2256 76),(R u121 Z3036 121)⟩,⟨(R u76 Z600 76),(R u32 (R u14 Z1516 14) 32),Z2413,Z3327⟩,⟨Z899,(R u36 Z1831 36),Z2625,Z3824⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4102,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1080 21),Z2057,Z2869⟩,⟨(R u1 Z408 1),(R u121 Z1280 121),(R u101 Z2317 101),(R u121 Z3150 121)⟩,⟨(R u79 Z657 79),(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),Z2439,Z3446⟩,⟨Z932,(R u101 Z1895 101),(R (R Z2699 u100 100) u124 124),Z3911⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4131,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1130 21),Z2117,Z2909⟩,⟨(R u14 Z465 14),Z1336,(R u14 Z2345 14),Z3205⟩,⟨(R u79 Z754 79),(R u36 Z1727 36),Z2483,Z3525⟩,⟨(R Z983 u91 91),(R u101 Z1934 101),Z2769,Z4008⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4149,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1189,Z2170,(R u121 Z2936 121)⟩,⟨Z512,(R u85 Z1481 85),(R Z2380 u78 78),Z3262⟩,⟨(R u79 (R u76 Z810 76) 79),(R u36 Z1773 36),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3670⟩,⟨Z1022,(R u37 Z1974 37),Z2799,Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4041,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1033,(R u101 Z1988 101),Z2811⟩,⟨⟨Z285,Z4155,Z285,Z285⟩,Z1195,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2941 121)⟩,⟨(R u76 Z542 76),(R u32 Z1501 32),Z2387,Z3304⟩,⟨(R u21 (R u1 Z847 1) 21),Z1791,Z2590,Z3755⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4089,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1062 85),(R u36 Z2028 36),Z2841⟩,⟨Z370,(R Z1229 u96 96),(R u37 Z2281 37),(R u57 Z3111 57)⟩,⟨(R u76 Z607 76),Z1533,(R u79 Z2418 79),Z3378⟩,⟨Z906,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2643,Z3870⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4118,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1103 85),(R u57 Z2067 57),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z421 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2330,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z681 14),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3495⟩,⟨Z943,Z1905,(R u37 (R u21 Z2720 21) 37),Z3982⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4136,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1157 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2925 57)⟩,⟨(R u14 Z478 14),(R u27 Z1355 27),Z2356,Z3210⟩,⟨(R u79 Z772 79),Z1737,Z2488,Z3632⟩,⟨Z990,(R u101 Z1939 101),Z2776,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4045,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1037,(R u101 Z1998 101),Z2815⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4161,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u32 Z1199 32),Z2218,(R u121 Z2945 121)⟩,⟨(R u79 Z551 79),Z1507,Z2399,Z3317⟩,⟨(R u85 (R u65 Z873 65) 85),Z1811,Z2594,Z3810⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4093,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1068 85),Z2035,Z2851⟩,⟨Z400,(R u57 (R u27 Z1239 27) 57),(R u37 Z2291 37),(R u57 Z3124 57)⟩,⟨(R u76 Z614 76),(R u79 Z1595 79),Z2425,Z3417⟩,⟨Z923,(R u37 Z1885 37),Z2674,Z3901⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4123,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1107 85),(R u57 Z2080 57),Z2897⟩,⟨(R u65 Z440 65),Z1319,(R u14 Z2336 14),Z3187⟩,⟨(R u14 Z687 14),(R u101 (R u65 Z1703 65) 101),Z2467,Z3505⟩,⟨(R u27 Z954 27),(R u37 Z1910 37),(R u101 (R u85 Z2746 85) 101),Z3992⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4141,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1167 85),Z2161,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u76 Z489 76),(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),Z2367,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u79 Z776 79),Z1758,Z2541,Z3644⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1959 37),Z2791,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4081,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,Z2011,Z2828⟩,⟨(R u79 Z335 79),Z1205,Z2222,(R u121 Z2980 121)⟩,⟨(R u76 Z597 76),(R u32 Z1513 32),Z2409,Z3322⟩,⟨Z896,(R u36 Z1819 36),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3820⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4099,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1076,Z2051,Z2859⟩,⟨Z404,(R u57 (R u27 Z1251 27) 57),(R u101 Z2310 101),(R u121 Z3138 121)⟩,⟨Z618,(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),Z2429,Z3425⟩,⟨Z927,(R u101 Z1891 101),(R (R Z2694 u100 100) u124 124),Z3908⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4127,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1111 85),(R u121 Z2100 121),Z2906⟩,⟨(R u65 Z450 65),Z1330,(R u14 Z2342 14),Z3199⟩,⟨(R (R u14 Z695 14) u142 142),(R u36 Z1724 36),Z2476,Z3521⟩,⟨Z969,(R Z1931 u166 166),Z2766,Z4002⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4146,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1171 85),Z2167,(R u121 Z2933 121)⟩,⟨(R u76 Z501 76),(R u21 Z1456 21),(R Z2377 u78 78),Z3259⟩,⟨(R u32 (R u14 Z793 14) 32),(R u36 Z1770 36),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3665⟩,⟨Z1016,(R u37 Z1970 37),Z2795,Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4085,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1052 21),(R u36 Z2022 36),Z2837⟩,⟨Z345,Z1220,(R u76 Z2262 76),(R u121 Z3037 121)⟩,⟨(R u76 Z601 76),(R u14 Z1517 14),Z2414,Z3328⟩,⟨Z900,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2626,Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4114,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1081 21),(R Z2058 u100 100),Z2875⟩,⟨(R u1 Z411 1),(R Z1282 u91 91),(R u101 Z2320 101),Z3158⟩,⟨(R u79 Z660 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2444,Z3449⟩,⟨Z933,(R u101 Z1896 101),Z2700,Z3913⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4132,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1133 21),Z2135,Z2910⟩,⟨(R u14 Z466 14),Z1337,Z2346,Z3206⟩,⟨(R u79 Z756 79),(R u36 Z1728 36),Z2484,Z3545⟩,⟨(R Z984 u91 91),(R u101 Z1935 101),Z2770,Z4010⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4150,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u32 Z1190 32),Z2181,(R u121 Z2937 121)⟩,⟨(R u27 Z528 27),(R u85 Z1487 85),(R Z2381 u78 78),Z3263⟩,⟨(R u79 Z812 79),(R u36 Z1774 36),Z2583,Z3689⟩,⟨Z1023,(R Z1983 u167 167),Z2802,Z4036⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
