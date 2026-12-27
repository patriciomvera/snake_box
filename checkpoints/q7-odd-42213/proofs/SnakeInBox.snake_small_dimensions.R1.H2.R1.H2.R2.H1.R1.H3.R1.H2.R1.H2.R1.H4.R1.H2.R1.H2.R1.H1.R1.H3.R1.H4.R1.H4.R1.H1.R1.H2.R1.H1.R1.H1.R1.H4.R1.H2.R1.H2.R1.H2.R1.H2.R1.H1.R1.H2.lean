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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 1532077) (lf 9002984002601856041108) (lf 2056315)) (node (lf 756683911430455428) (lf 101716973740197) (lf 1008927827197329612) (lf 3211559)) (node (lf 14563942551) (lf 1026932878448541828) (lf 9003074083391570215076) (lf 138548129792016)) (node (lf 55528894341157) (lf 6376005711) (lf 132507192058063) (lf 15436636262))) (node (node (lf 1597587) (lf 11879686285) (lf 9076798002144061472918) (lf 141304224768221)) (node (lf 2951695242168969052168) (lf 3355754518) (lf 15101321423) (lf 3211591)) (node (lf 1269787) (lf 1035941177349128326) (lf 9076870068535266164902) (lf 15301640227)) (node (lf 8412526040113556504708) (lf 8781650092566125265038) (lf 508967238280806448) (lf 15772319828))) (node (node (lf 11074183301) (lf 62125695672361) (lf 16846135515) (lf 1153061708850118878)) (node (lf 14161240211) (lf 139100906021045) (lf 53332622835744) (lf 3309923)) (node (lf 14966513807) (lf 876635) (lf 1958123) (lf 13087604776)) (node (lf 26940786663461) (lf 123709085573265) (lf 1007715) (lf 131956428636256))) (node (node (lf 13355835527) (lf 1080961229026328744) (lf 6510321749) (lf 3326211)) (node (lf 14295670933) (lf 1728707) (lf 6913040483) (lf 3277179)) (node (lf 1335331) (lf 7315497029) (lf 132507057823917) (lf 125356405981236)) (node (lf 128104447385737) (lf 14430150867) (lf 2056419) (lf 16912449643)))) (node (node (node (lf 548871) (lf 1532067) (lf 52232641470487) (lf 16980599003)) (node (lf 112161729912964) (lf 134702591025301) (lf 1826911) (lf 3195179)) (node (lf 12416458901) (lf 5302181895) (lf 60480052543526) (lf 12080021539)) (node (lf 88255274414894044026257412) (lf 5302181903) (lf 132507191861423) (lf 1925315))) (node (node (lf 2483101701) (lf 15906218149) (lf 15101272279) (lf 141304224522429)) (node (lf 7674638256168252850316) (lf 16845873339) (lf 17114587355) (lf 3293515)) (node (lf 119859250946194) (lf 5436383241) (lf 132506789404841) (lf 876579)) (node (lf 56627600613383) (lf 62128917192783) (lf 141303419363561) (lf 123159664394326))) (node (node (lf 1105927) (lf 3288670225) (lf 14698569883) (lf 141304358904033)) (node (lf 5704425491) (lf 499761) (lf 123709890961617) (lf 3309933)) (node (lf 122056529363086) (lf 1794253) (lf 68727060930661) (lf 125355600674856)) (node (lf 22542538801160) (lf 132505178579089) (lf 811059) (lf 15301697636))) (node (node (lf 7305658333200028598407) (lf 3557187603) (lf 68725718556749) (lf 3326217)) (node (lf 5838659603) (lf 6778626117) (lf 55531981545509) (lf 10939924496)) (node (lf 811043) (lf 14832771277) (lf 139104127590605) (lf 131953475846196)) (node (lf 128105521160329) (lf 14430134419) (lf 1859763) (lf 138554572243056)))) (node (node (node (lf 1106053) (lf 3288703013) (lf 47834259308566) (lf 16846119099)) (node (lf 11745239183) (lf 9002857885867424759956) (lf 1576312102422495310) (lf 3326251)) (node (lf 14564139169) (lf 56630687948871) (lf 135805726957799) (lf 1335363)) (node (lf 125906229469349) (lf 14966989007) (lf 140203773255855) (lf 16913031292))) (node (node (lf 4630814725) (lf 11879702695) (lf 6376104027) (lf 9445872513900345000124)) (node (lf 1543675923) (lf 8389107765) (lf 17114587343) (lf 3277139)) (node (lf 4093911061) (lf 5369282568) (lf 131957033582760) (lf 16107044899)) (node (lf 127005338443943) (lf 62128917192781) (lf 141303419314385) (lf 15772336214))) (node (node (lf 2617434119) (lf 11216124826914660876304) (lf 53332555817045) (lf 141304157569248)) (node (lf 5704687637) (lf 4026925088) (lf 141302345441489) (lf 3260783)) (node (lf 270353) (lf 1925327) (lf 68727060930605) (lf 131952670539816)) (node (lf 92919941079177) (lf 1080978823360118928) (lf 2056437) (lf 17047519332))) (node (node (lf 2751602697) (lf 12550824083) (lf 123709890978005) (lf 3293461)) (node (lf 14429642899) (lf 55531042086981) (lf 55531914428452) (lf 13087408144)) (node (lf 1859747) (lf 15906480325) (lf 9298240007368015970476) (lf 14228676692)) (node (lf 8560118005452542083208) (lf 50583239802948) (lf 16980549845) (lf 8560118005452542083208)))) (node (node (node (lf 1204359) (lf 7315234853) (lf 9076798002144061571270) (lf 68727664902236)) (node (lf 13892968591) (lf 417831) (lf 123710025162959) (lf 3178821)) (node (lf 972878685320429716) (lf 118211393151111) (lf 9076870068535266394310) (lf 14362001443)) (node (lf 125906229436549) (lf 13893165199) (lf 62129856946257) (lf 123159530176596))) (node (node (lf 11074084997) (lf 16040452239) (lf 8255168603) (lf 9445881521099734106334)) (node (lf 10403094675) (lf 4094074925) (lf 53332690051105) (lf 3277151)) (node (lf 6241624077) (lf 745549) (lf 909419) (lf 2080803)) (node (lf 1035923583082487970) (lf 7583965201) (lf 8892402629997261095088) (lf 125359358771296))) (node (node (lf 10134560903) (lf 97318390276241) (lf 6241869909) (lf 3227907)) (node (lf 14295408787) (lf 680003) (lf 9445746397716005126304) (lf 3252619)) (node (lf 1319057) (lf 5436448837) (lf 110016824881924623630434348) (lf 13087703092)) (node (lf 101716168335497) (lf 5704933395) (lf 2056439) (lf 138553901154406))) (node (node (lf 11342520455) (lf 32988906012708) (lf 139103322218709) (lf 3195173)) (node (lf 14429642899) (lf 117111747289221) (lf 9003074085041039229124) (lf 125353990062096)) (node (lf 29139809902597) (lf 15906480269) (lf 1648379043718709350) (lf 15033983072)) (node (lf 876589) (lf 121510330671253) (lf 16443416757) (lf 876589))))) (node (node (node (node (lf 548869) (lf 1925293) (lf 9003002017000365523092) (lf 8389615707)) (node (lf 3020038157) (lf 103915996995749) (lf 1135030266232520916) (lf 3227943)) (node (lf 12416376969) (lf 1630279) (lf 9003074085041038983332) (lf 17046831120)) (node (lf 55528894275589) (lf 7449747535) (lf 132507192058031) (lf 876611))) (node (node (lf 873787397950718084) (lf 15906250925) (lf 9076798001593970114710) (lf 141304224719037)) (node (lf 2951695242168969035784) (lf 12416622761) (lf 17114603743) (lf 3162443)) (node (lf 12550627475) (lf 5436399685) (lf 9076870067985174806694) (lf 15302156388)) (node (lf 1368103) (lf 1712209) (lf 62129789599792) (lf 131955623329876))) (node (node (lf 13221666949) (lf 3288702993) (lf 14832853147) (lf 1148555360443678942)) (node (lf 7748434236364146507923) (lf 139100905971885) (lf 53332488618016) (lf 3342691)) (node (lf 87971266216078) (lf 12175328519692063703106) (lf 1925347) (lf 116559507521576)) (node (lf 22542605918217) (lf 132505178595473) (lf 1007699) (lf 138553498501216))) (node (node (lf 11208417415) (lf 1080961229026328720) (lf 68725987057741) (lf 3350935)) (node (lf 117110136283269) (lf 1859779) (lf 106993846205060452603936802) (lf 3309947)) (node (lf 303139) (lf 7315628109) (lf 139104396091597) (lf 126455917625396)) (node (lf 101716705222793) (lf 14698586323) (lf 2056403) (lf 16913358972)))) (node (node (node (lf 286739) (lf 1925307) (lf 52232641372183) (lf 16980598971)) (node (lf 1171471) (lf 103915996881045) (lf 53332690034775) (lf 3244331)) (node (lf 14563942549) (lf 6912925767) (lf 56631426072614) (lf 12080930868)) (node (lf 99517413531813) (lf 7449862223) (lf 140203773452495) (lf 16107044931))) (node (node (lf 4630585349) (lf 12684992653) (lf 15101272277) (lf 139104127525053)) (node (lf 7674638256168252850312) (lf 1548349) (lf 140202699579599) (lf 3342667)) (node (lf 4093861909) (lf 5369282628) (lf 132506789388457) (lf 1925155)) (node (lf 6912532487) (lf 53331750412305) (lf 141303419347177) (lf 125358687682646))) (node (node (lf 1543577607) (lf 7583703081) (lf 16846119067) (lf 141304224686305)) (node (lf 46732801122323) (lf 499745) (lf 141302345474265) (lf 3342701)) (node (lf 122056529330318) (lf 1925325) (lf 62129722662989) (lf 126455112319016)) (node (lf 26391030841352) (lf 132506252353681) (lf 679987) (lf 15772450916))) (node (node (lf 1122313) (lf 417811) (lf 6241820749) (lf 3178765)) (node (lf 5838659591) (lf 6778691653) (lf 59930162274341) (lf 92368640737296)) (node (lf 1351843) (lf 15906513101) (lf 139104127590573) (lf 138550545711156)) (node (lf 6789194545579406164104) (lf 14698569875) (lf 1728691) (lf 17047617648)))) (node (node (node (lf 1204357) (lf 4094042157) (lf 51682885550102) (lf 2072701)) (node (lf 13892722831) (lf 9002839869819446395028) (lf 123710025195735) (lf 3178801)) (node (lf 14564139145) (lf 56630687883271) (lf 131407277777095) (lf 1597603)) (node (lf 125905424130181) (lf 16040730831) (lf 8855513644349823500462) (lf 2080835))) (node (node (lf 2508919334607006007301) (lf 16040468655) (lf 6241869907) (lf 9445872513899808129212)) (node (lf 3422724115) (lf 499757) (lf 9371954918371161194702) (lf 3342675)) (node (lf 6241394709) (lf 5369266184) (lf 131957033566376) (lf 16107462768)) (node (lf 127004935774343) (lf 53331750395921) (lf 141303419314353) (lf 131955757547606))) (node (node (lf 4764917767) (lf 97318524493969) (lf 68725987057755) (lf 3162371)) (node (lf 46732801122309) (lf 1597507) (lf 9445746397716005191888) (lf 3285391)) (node (lf 6509830161) (lf 1794243) (lf 68726792429645) (lf 138549740404776)) (node (lf 101716705222823) (lf 1728595) (lf 2007267) (lf 15435915366))) (node (node (lf 9740061023700435124228) (lf 837768498751226002) (lf 139103322218715) (lf 3211543)) (node (lf 1237127) (lf 55531042021381) (lf 59380406452260) (lf 116557896908816)) (node (lf 1351717) (lf 13758931085) (lf 9298226494919463764140) (lf 14362001475)) (node (lf 8560118009301034123400) (lf 50583239802900) (lf 16980549813) (lf 8560118009301034123400)))) (node (node (node (lf 1335431) (lf 7315365933) (lf 8191327264458147414166) (lf 68727664902204)) (node (lf 927837190414786694) (lf 417815) (lf 140202833862871) (lf 3227973)) (node (lf 972878684649324680) (lf 127007486173319) (lf 9076870068535266394278) (lf 14362632278)) (node (lf 6641602578041397330052) (lf 16040845519) (lf 62129722499121) (lf 125358553464916))) (node (node (lf 13221568645) (lf 1071953480082833550) (lf 4501428942933745877018) (lf 1153061709118619886)) (node (lf 12013707411) (lf 68723570810925) (lf 53332689952801) (lf 3293535)) (node (lf 270233571573268492) (lf 647235) (lf 876643) (lf 2080931)) (node (lf 8486285992611741450374) (lf 62128917192721) (lf 9445818464107209818288) (lf 126458870415456))) (node (node (lf 11208302727) (lf 132503030833321) (lf 8389369947) (lf 3252619)) (node (lf 117110136283283) (lf 811075) (lf 9445746397715736690848) (lf 3162491)) (node (lf 1843361) (lf 6241787981) (lf 110016824868412175078228012) (lf 116560312827956)) (node (lf 128105521160359) (lf 6107619411) (lf 2023651) (lf 17047535718))) (node (node (lf 9731907717) (lf 32988906012692) (lf 139103322218701) (lf 3227941)) (node (lf 14429642887) (lf 125907840311429) (lf 9003074085041039229092) (lf 126453501706256)) (node (lf 55528894308389) (lf 8707854109071898083468) (lf 1648379043718709326) (lf 15301640259)) (node (lf 163834346438690) (lf 9003002018649834406084) (lf 17114783975) (lf 163834346438690))))) (node (node (node (node (lf 155655) (lf 1532079) (lf 9003002018649834291348) (lf 1702428837122228314)) (node (lf 9887797121270329483268) (lf 103916265447589) (lf 1135030266232520908) (lf 3309863)) (node (lf 14563860617) (lf 5839118407) (lf 1892455) (lf 11274616867)) (node (lf 88253503491431971867082756) (lf 6375989319) (lf 140203907735759) (lf 1925187))) (node (node (lf 1089541) (lf 12684992677) (lf 123709622509781) (lf 141304224653533)) (node (lf 6493974569610265067656) (lf 12416614568) (lf 140202699612375) (lf 3195211)) (node (lf 14698111123) (lf 4765294601) (lf 132506789404901) (lf 15435874339)) (node (lf 2751782919) (lf 6510223439) (lf 62129655382064) (lf 138552693194836))) (node (node (lf 13221798021) (lf 7583703085) (lf 16846151899) (lf 141304359002353)) (node (lf 1220629) (lf 103916332548268) (lf 123710025179345) (lf 3178861)) (node (lf 999887088542466190) (lf 1695949) (lf 2056427) (lf 117659019165736)) (node (lf 26940786647049) (lf 132506252353741) (lf 1007667) (lf 17047486560))) (node (node (lf 13355901063) (lf 1466419) (lf 6510321741) (lf 3178761)) (node (lf 954862087049461892) (lf 1613893) (lf 15504023779) (lf 3342715)) (node (lf 319523) (lf 3984911095072614285324) (lf 139104396091565) (lf 12080472116)) (node (lf 128105521225897) (lf 14295916691) (lf 2056371) (lf 2080875)))) (node (node (node (lf 548883) (lf 1053944579064430754) (lf 51682885648454) (lf 17114816731)) (node (lf 9731956871) (lf 6936804533563976614036) (lf 53332690001999) (lf 3260715)) (node (lf 14563844233) (lf 5839052807) (lf 60480052314150) (lf 548899)) (node (lf 125905692598437) (lf 4058707078566841466894) (lf 140203773452463) (lf 16107724912))) (node (node (lf 2483200005) (lf 15906349229) (lf 123159866687700) (lf 9445872513900345131228)) (node (lf 7674638256168252833928) (lf 4094074925) (lf 14967038159) (lf 3178833)) (node (lf 6241624091) (lf 43985163288584) (lf 131957033582820) (lf 1335403)) (node (lf 10847144904496058220550) (lf 6510223437) (lf 132507057856721) (lf 126458199326806))) (node (node (lf 2617319431) (lf 62125695639569) (lf 9224371956933029675162) (lf 141304291885296)) (node (lf 3556941829) (lf 401441) (lf 141302345474257) (lf 3211631)) (node (lf 122056126677134) (lf 1695939) (lf 62129722662957) (lf 11275165736)) (node (lf 26391030824968) (lf 1080987069898670284) (lf 67076786634802) (lf 131956697071716))) (node (node (lf 2751537159) (lf 12550840499) (lf 8389369941) (lf 3178773)) (node (lf 1252047976952643590) (lf 5704818693) (lf 59380406698052) (lf 98965710602256)) (node (lf 1368227) (lf 14027432077) (lf 130307497500845) (lf 17047126068)) (node (lf 8560118009301034123428) (lf 1744981) (lf 9224480056518695862450) (lf 17047715964)))) (node (node (node (lf 1335429) (lf 7315267629) (lf 119311441748119) (lf 68727732019293)) (node (lf 11745222791) (lf 9002857884217955877012) (lf 140202833862875) (lf 3244337)) (node (lf 828750302433935496) (lf 98531217821735768159698950) (lf 131407277777063) (lf 14227767331)) (node (lf 99517413499013) (lf 14966972615) (lf 9372026984762365821102) (lf 2080963))) (node (node (lf 9463472261) (lf 11745419407) (lf 8255152219) (lf 9335178535360133824700)) (node (lf 3025491222364862709779) (lf 8389107757) (lf 1843297) (lf 3211615)) (node (lf 6241624097) (lf 647245) (lf 1925227) (lf 16912449571)) (node (lf 127005338427527) (lf 7584096337) (lf 9445818464107210014928) (lf 138552827412566))) (node (node (lf 4765048839) (lf 132503030849705) (lf 6510321755) (lf 3187075)) (node (lf 10182981059645083369476) (lf 565315) (lf 8302034753247350751392) (lf 3309935)) (node (lf 794657) (lf 1053962173398220994) (lf 68726792429613) (lf 17047027752)) (node (lf 97318121824393) (lf 5839167571) (lf 2007251) (lf 15772467302))) (node (node (lf 9731907719) (lf 1482805) (lf 139103053766869) (lf 3326231)) (node (lf 1761431) (lf 97926681115943859833552900) (lf 128108474179749) (lf 117657408552976)) (node (lf 29140078370853) (lf 15906611405) (lf 1957999) (lf 14362894422)) (node (lf 8560118009301034107016) (lf 46734747664404) (lf 16443547861) (lf 8560118009301034107016)))) (node (node (node (lf 1597575) (lf 11879686309) (lf 9076798002144061571222) (lf 68727664771132)) (node (lf 1187857) (lf 3422871575) (lf 15101321431) (lf 3293509)) (node (lf 972878685320429704) (lf 127008023044231) (lf 8781695141208057757862) (lf 15033172003)) (node (lf 8412490009117514285188) (lf 14966972559) (lf 62129789829200) (lf 126458065109076))) (node (node (lf 11074117765) (lf 1450033) (lf 14967087323) (lf 1153061709118619870)) (node (lf 10403111059) (lf 8389107765) (lf 53332622934096) (lf 3318163)) (node (lf 414364153214615564) (lf 745551) (lf 1007723) (lf 98967321215016)) (node (lf 1035923583015338118) (lf 101553901350691461298487312) (lf 9445818464106941382832) (lf 15033262176))) (node (node (lf 13355786375) (lf 132503030800529) (lf 53332555767885) (lf 3260675)) (node (lf 12147925125) (lf 1614019) (lf 9445746396616225063072) (lf 3187075)) (node (lf 15100813457) (lf 7315529805) (lf 139104396091621) (lf 117659824472116)) (node (lf 97318121808009) (lf 5839151123) (lf 2023635) (lf 16107044971))) (node (node (lf 11342520453) (lf 29140413874196) (lf 139103053717709) (lf 3309861)) (node (lf 12416376981) (lf 125908377182341) (lf 8707908163813707907236) (lf 15771762704)) (node (lf 55528088969221) (lf 1695823) (lf 1648378493627318350) (lf 15302418532)) (node (lf 1433773) (lf 8117540287063797563540) (lf 17114783959) (lf 1433773))))) (node (node (node (node (lf 286727) (lf 1925295) (lf 1761367) (lf 17114833147)) (node (lf 112709673787525) (lf 101716973625493) (lf 1135030266232471756) (lf 3162411)) (node (lf 14564139159) (lf 6912860231) (lf 60480052543558) (lf 11275624488)) (node (lf 88255274378863047984037892) (lf 7449731143) (lf 140203907735727) (lf 1597547))) (node (node (lf 1409359877) (lf 11611185293) (lf 14564384981) (lf 141304224653501)) (node (lf 7674566190327676371080) (lf 12685107355) (lf 14967070935) (lf 3244363)) (node (lf 14698373275) (lf 5436399625) (lf 128108608659625) (lf 15436374118)) (node (lf 6912548903) (lf 7583965263) (lf 141303419363565) (lf 17047388244))) (node (node (lf 7231862348606289805445) (lf 62125695672337) (lf 14967070875) (lf 141304359002337)) (node (lf 3556941843) (lf 138551150198956) (lf 141302345490649) (lf 3244397)) (node (lf 122056529363094) (lf 1679555) (lf 1941613) (lf 123156577386536)) (node (lf 26391030841380) (lf 123709085556881) (lf 811091) (lf 126459138850916))) (node (node (lf 13356032135) (lf 434227) (lf 8389402717) (lf 3211529)) (node (lf 1237015) (lf 5704884293) (lf 1876069) (lf 9663963152)) (node (lf 417827) (lf 14027432133) (lf 132507057627309) (lf 15772057652)) (node (lf 128104984289417) (lf 14698602707) (lf 1859795) (lf 2081003)))) (node (node (node (lf 9518817198302440767492) (lf 1417261) (lf 51682885648406) (lf 17114816699)) (node (lf 113809185431687) (lf 9002857885867424759972) (lf 1576312652513886286) (lf 3309867)) (node (lf 14564139157) (lf 6912794631) (lf 495452590436827174) (lf 1597475)) (node (lf 99517145063557) (lf 14027448519) (lf 131407143362735) (lf 16912449603))) (node (node (lf 4630683653) (lf 15906218125) (lf 1794139) (lf 9445872513900345131196)) (node (lf 1204243) (lf 499765) (lf 17114587351) (lf 3293521)) (node (lf 2214764557) (lf 4698177544) (lf 128108541542568) (lf 1925283)) (node (lf 96218610196615) (lf 7583965261) (lf 132507057660081) (lf 14362173526))) (node (node (lf 4764803079) (lf 7583703057) (lf 1810525) (lf 141304291786976)) (node (lf 5704425477) (lf 4094042145) (lf 123709890896033) (lf 3244399)) (node (lf 1318945) (lf 1794255) (lf 68727060930637) (lf 15771959336)) (node (lf 97318121824421) (lf 1008921229322190992) (lf 2023669) (lf 138553766936676))) (node (node (lf 2751537157) (lf 12148170899) (lf 8389369933) (lf 3277077)) (node (lf 1237139) (lf 6778560517) (lf 59380406698020) (lf 9664225296)) (node (lf 1466531) (lf 14832738501) (lf 8855504637150434525356) (lf 14227767363)) (node (lf 8560081976655523119240) (lf 51132995510293) (lf 16980549861) (lf 8560081976655523119240)))) (node (node (node (lf 1597573) (lf 4094009381) (lf 122609976533143) (lf 68727731888189)) (node (lf 13892706439) (lf 9002857885867424645268) (lf 15101321435) (lf 3350935)) (node (lf 972865490509791368) (lf 127008023109831) (lf 131407143297191) (lf 14228414548)) (node (lf 125906229502117) (lf 16040714439) (lf 1974385) (lf 117661971955796))) (node (node (lf 10000343173) (lf 16040452263) (lf 6376087635) (lf 9445872510601273245884)) (node (lf 10134659219) (lf 1024061) (lf 53332690051153) (lf 3244383)) (node (lf 6241624085) (lf 630851) (lf 893035) (lf 16912769148)) (node (lf 783718705347707014) (lf 6510223377) (lf 9445818464107210014896) (lf 17047404630))) (node (node (lf 9597689991) (lf 132503030849681) (lf 68725718605909) (lf 3195139)) (node (lf 12147925139) (lf 581699) (lf 9445746397716005191840) (lf 3342703)) (node (lf 6509830161) (lf 1679437) (lf 110016382146554406048989228) (lf 12080144436)) (node (lf 128104984289447) (lf 6107603027) (lf 2007219) (lf 131956831289446))) (node (node (lf 92918464454791) (lf 33538661720085) (lf 123709890928845) (lf 3178789)) (node (lf 14429642887) (lf 125908377247941) (lf 130307497435301) (lf 123154966773776)) (node (lf 55528357437477) (lf 14832738445) (lf 62129856897103) (lf 15033172035)) (node (lf 368675) (lf 50583239688212) (lf 16443547829) (lf 368675)))) (node (node (node (lf 1335443) (lf 12685025453) (lf 9076770979996205891734) (lf 68726725247036)) (node (lf 44533509398541) (lf 319511) (lf 140202833862863) (lf 3342661)) (node (lf 972878685320413320) (lf 963883583311200390) (lf 9076843046387410583718) (lf 15033720928)) (node (lf 8412526037914533249156) (lf 16040714383) (lf 62129789829168) (lf 14227955796))) (node (node (lf 13221601413) (lf 3288703017) (lf 14832853203) (lf 1153061709118554334)) (node (lf 12013723795) (lf 8389107757) (lf 53332622934048) (lf 3342687)) (node (lf 14966595739) (lf 745539) (lf 1941739) (lf 11274838056)) (node (lf 1384489) (lf 132506252353743) (lf 9445818463007429755056) (lf 15772418144))) (node (node (lf 11208351879) (lf 797232803100295312) (lf 68725987057749) (lf 3293443)) (node (lf 14295408773) (lf 1630403) (lf 1859683) (lf 3219847)) (node (lf 15100813457) (lf 6241755205) (lf 132507057823949) (lf 123157382692916)) (node (lf 128104984289445) (lf 102157552558725185994768402) (lf 2023603) (lf 16108052592))) (node (node (lf 11342585993) (lf 32988905898004) (lf 9298167940976811344076) (lf 3326245)) (node (lf 10805764233) (lf 954875284410613892) (lf 9003056068993060733092) (lf 131951059927056)) (node (lf 29140078338053) (lf 5436465223) (lf 140203907735783) (lf 15435874371)) (node (lf 1417379) (lf 9003002018649834406036) (lf 16577781975) (lf 1417379))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1032302c53d0c09 0x175c14b47ef8616 0xf54207428d851a 0x18642e183f0852f) (w 0x18dc2e886328baf 0x17f425584188c67 0x142c2e482a08c6f 0x1fce18584128fe3)) (q (w 0x13f627e85d30a05 0x140e2ef85e90a35 0x1fd62ee85e30c71 0xffc2ae80430601) (w 0x17c4304862d07f6 0x172c20747f787c6 0x10142ea83fc8ff3 0x10162f183fe87fb))) (q (q (w 0x18b23fdc5f10c5a 0xfca3fec5f10c0e 0x17f420e47ff87aa 0x8a401c0f51003) (w 0x1082402c0ef01e6 0x1d8220dc41b0bba 0x10863b4876b0aba 0x141a403c15b0239)) (q (w 0x3841ff480989c2 0x1d242ae87fc9017 0x1d0c3a887550ea6 0x203e36f86a4901b) (w 0x45a408c6070c61 0xb0c318481382b6 0x13c240ac6470c0e 0x99c13e48178b8e)))) (q (q (q (w 0x206e24e841c9033 0x202a40ec6070c5d 0x1f2c106480b8bf2 0x207e0b5818b0322) (w 0xa42410c6471021 0x19cc07648238bbe 0xa401388188ce7 0x113c2a38634904b)) (q (w 0x20a6257841a904f 0x1d6a415c55d0c65 0x3843d3482d8be2 0x17cc416482f8eda) (w 0x1da407087a2905b 0x1a3c35e86a89063 0xa42419c1fb0686 0x1a4241ac0db04de))) (q (q (w 0xffa348c1fb0cc6 0xf541fa483787c2 0x20ee2e484f09073 0x1d72401c4af1005) (w 0x19d241ec7450546 0x158c31946758cc6 0x210627084f0907f 0x210e0b5816d03e1)) (q (w 0x52a422c5470c65 0x127420d48478946 0x212e23d84d29093 0x7ea426c5cb07e9) (w 0x11e4410468f8d1e 0x128c26d484f8be2 0x1dd4402485182b6 0x1872402c0f50e36))))) (q (q (q (q (w 0x152430f4853857a 0x215e0a782d090ab 0x190a42cc2fd0801 0x1b74343485b8bc6) (w 0x21604281fb0cd6 0x9e2308c6110bd9 0x172c13d466b857a 0xd0c40786cc90bb)) (q (w 0x2186303863890bf 0x3c34586d90cb1 0x13fc114857090c7 0xb0c106486589f2) (w 0x17ac314840290cf 0x219a434c293051a 0xadc30e48678582 0x21b6133827890d7))) (q (q (w 0x13ea437c5c109dd 0x198c33048718ad2 0x198e13780c28cc3 0xfc4439c5c709d9) (w 0x21de112820c90eb 0xfc443cc2e509f1 0x21f60bd81c690f7 0x21fe23080d107e5)) (q (w 0x1032440c17b09e1 0xed4261488387aa 0xe3c2b38354910b 0x159e16f85bd0b6e) (w 0x221e2de82230b69 0x8322b9c5b50ae6 0xac416848898c1e 0x22362a8861a9117)))) (q (q (q (w 0x16f4447c23d05a1 0x224e17583f09123 0x3a44ac3a30985 0x1d8232cc65b0cb2) (w 0x1a4436b465b85d6 0x22661b08618912f 0xcc244dc1b10419 0x218c0fd489d876a)) (q (w 0x227e1db84c290c7 0x214c15885c504f5 0x183c13885ec9143 0x22961da832a9147) (w 0x13b2345c68b03f5 0x1a9c1a148a78b82 0x22a62e1861c8d4f 0x122432148ab87e2))) (q (q (w 0x22be175832a915b 0x13ea458c2250521 0x194c00748b38ad6 0x11841f946538caa) (w 0x22d623084be8cab 0x190a444c5451111 0x12fa45bc60d0952 0x181c31d48b98912)) (q (w 0x10442e582a09177 0x22fe17e84fe917b 0x1872460c5490c31 0x231613d88c38b8a) (w 0x29a463c2fd07f9 0x34413d48c980f6 0x1ac19848cb857a 0x233e1f0841c919b)))))) (q (q (q (q (q (w 0x23462a882bb0c35 0x12441a1880f0d69 0x234e3078642901f 0xb4246ac0e70821) (w 0x170c20648d78492 0x113c0a784d891b3 0x237617283fc91b7 0x13ba46fc3e10801)) (q (w 0x11b43ff48e18b92 0x2b2472c0d111c7 0x171c28348e7829e 0xa3a475c41111d3) (w 0x88c31785e5043a 0x23be04880aa91db 0x832478c46d07e5 0x124c20c48f38b1a))) (q (q (w 0x205c1fa48f587ce 0x14542df48f785d6 0x128c31e48f98b76 0x23f6172850091f7) (w 0x187247fc4e10a11 0x674147490188da 0xa32481c20104da 0x171c285490582e6)) (q (w 0x47c01c8292920f 0x1704283490981ba 0x24362a3862e9217 0x136a487c3bf09b5) (w 0x186a488c3bf0932 0xc0c29149138a92 0x245e2a484f2922b 0x246608e80370231)))) (q (q (q (w 0x1c448dc3b90665 0x18c42f28290923b 0xfc41fa844f018a 0x2486185850a923f) (w 0x15d4283492389c2 0x249e4838410924b 0x233a494c3030a15 0xb9427848cf884a)) (q (w 0xdc01c828c9257 0x24160628904806f 0x241e18589070819 0x1042496c55d0c5d) (w 0x384200492f8616 0x174c2f4828e9263 0x174c2f482929267 0x17e41f08930926b))) (q (q (w 0x1986330800e926f 0x106a49cc5fb0a35 0x1c4199493b8936 0x24fe1dc85a4927b) (w 0xb1a4a0c0910295 0x6641494943840a 0x113c3ff49458bee 0x22c64588292928f)) (q (w 0x1bfa400c49b1001 0x142a4a4c24b0492 0x11e41ff494b89c2 0x253e2728518929b) (w 0x22224a8c03b0801 0x254e320863d0b0e 0x254a4aac2b70fb1 0x178428049578bf6))))) (q (q (q (q (w 0x222431e49598c5a 0x18fc2ec864092b7 0x190617587ce8c7f 0x5ac01e82270339) (w 0x6e60b681b8833b 0x164a139c16f04e5 0xb7c19045938a82 0xc7e16f831e8643)) (q (w 0xc0217fc2dd05fd 0x5b40db430185ba 0x6f60b681bc836f 0x16520ddc16d0375) (w 0x14fc2b745958a82 0x15c629f85708adf 0x67a0cdc16b0335 0x5ac0d0419f82d6))) (q (q (w 0x24de21389368343 0x15622adc5370ab5 0x14dc2ab45598a6e 0x6b60b281ac8aaf) (w 0xbd21efc2d907bd 0xb5c18a42f585aa 0x6160b18184862b 0x15f22bdc5390af5)) (q (w 0x14e42bc457d8a72 0x138e29d84e28af3 0x6220c3c163030d 0x17cc40a418982c6) (w 0x21c62f78870902b 0x22fa459c5ef1165 0x17e449848bf8bea 0x25662f789589263)))) (q (q (q (w 0x21a2476c2c311d9 0x80c2b348698be6 0x240e10489028acf 0x247a3fbc3530fed) (w 0x197c007491f8be6 0x195e32b800e8cbf 0x7ea007c65d001d 0x1a240fd465d8d0e)) (q (w 0x7ee34681fa8d0f 0xd0a344c6a30685 0x1aa41a1468d8d4a 0xd0e35583428d47) (w 0xf7a352c6b107bd 0x1b0c27143df8d66 0x138e36084e28d53 0x1812355c6e10c09))) (q (q (w 0x1b8c30246b18dca 0x181636d86048d67 0x1a2232ec6dd0cb9 0x1b7430246898dba) (w 0x19e636f86788c0b 0x1a1a32bc6df0cad 0x1b7c34646878dbe 0x19ee36c867a8d1b)) (q (w 0x1a6a341c6d90d05 0x1b4c368469b8db2 0x3e369800e8d83 0x19c20fdc6d303f5) (w 0x1af434e46718d7a 0x1abe35e86ae8d3b 0x197a35dc6bd0d75 0x1af4351465f8d7a))))))) (q (q (q (q (q (q (w 0x19fe34b867e8d47 0x8a334c6970cd1 0xd3401146978f12 0xb861708022869b) (w 0x8a16ec2dd0045 0x1e1c01146bd8e1e 0xb4e16980228d87 0x8a16fc2df0045)) (q (w 0xd1c01142e385c6 0xd4e1a98022868f 0x8a368c7410045 0x1dc401146d38efa) (w 0x1b6e3c880228db3 0x8a36ec7950045 0x1dd401146df8f1a 0x1b8e3c080228dc3))) (q (q (w 0x8a372c7790045 0x1bc4011470f8eb2 0x8601083548047 0xd52378c71306a9) (w 0x741aa4017802e 0xd5639786f0803b 0x1af234bc72f0d2d 0x1cb436146bd82c2)) (q (w 0xb4e38882d28d87 0x1aa2171c17105c5 0x5a427146a982d2 0x1b4638386d089c7) (w 0x1b62369c7230da5 0x1cdc36d46d98e2e 0x1b7639d86dc8db7 0x1b8236fc7330dbd)))) (q (q (q (w 0x1c9c37146e18e36 0x1b9638f86e48dc7 0x8a378c70b0e1d 0x17cc47640238dd2) (w 0x1c3e1a487f68dd3 0x1402389c5c904f9 0x113c2f3861f0a8e 0x1d062fa83fd0802)) (q (w 0x9e23acc17b09e5 0x218a3b8c17b1076 0x9ec0bc877584d2 0xabc168477984fe) (w 0x9b42b082c68efb 0x24d4146829309f6 0x1e0629581910bee 0x1e1e2af83c50b69))) (q (q (w 0x1e2624a849f0039 0x15bc3c6c22d0c61 0xff41b885e30f23 0x11e43fd85f107fe) (w 0x22c416382908f2b 0x23b62f2860f0fef 0xa4a4aec26704f5 0x10024afc19104de)) (q (w 0x37c368496185ca 0x152449f496381b2 0xc2c3b1493f849e 0xf74186865892cb) (w 0x1f424b3c40f0826 0x63c149496985d6 0x23b62e888ec92d7 0xb723c8c7910c59))))) (q (q (q (q (w 0x25b61fe880b07ca 0x181c1fd83710f21 0x25be23c85f10ffa 0x9e24b8c2e509d9) (w 0x244c2e2897382f6 0x25de15582d092eb 0x240c1368041051d 0x25e61da83329207)) (q (w 0x171c146817309e1 0x25ee1fb83f1018a 0x18f24bec1a910c5 0x240c148497f8c0e) (w 0x1ac056490384da 0x260e0d385089303 0x26161d483b10685 0x16924c3c1a711fd))) (q (q (w 0xed4413c4c3104e 0x262e12582d09313 0x263629b85390b3d 0x263e0b28163038d) (w 0x156a4c8c4610985 0xfd24c9c6a30d92 0x11441f84995818a 0x2666257897e932f)) (q (w 0x17f44bf499b8bfa 0x13b42a3881c933b 0xb5416d877b0f26 0x268627485cc933f) (w 0xa524d1c4af0c85 0x182c31849a582e6 0x26a61b98088934f 0x142a4d5c2b305a1)))) (q (q (q (w 0xdd431849ad834e 0x26c60d282a0935f 0x1f9c00b801d0db9 0x26d62a3859c9367) (w 0x26de29b85390b39 0x13b24dcc38b0b39 0x1dec3c789bb8a92 0x18624dec2d505b6)) (q (w 0x166c26149bf8a7a 0x270e2fe86429383 0x271616c82d507e1 0x271e34486c50ab1) (w 0x272629b821506ba 0x8544e3c537138d 0x27360b981c89397 0x1562356c6890d59))) (q (q (w 0x191443049cf842a 0x13ba4e9c57f13a3 0x19144ce49d58a76 0x26fe29b89be93af) (w 0x7224ecc4e10b99 0x187a4edc16502c6 0xbc443a49dd8426 0x229c30c42f18aa6)) (q (w 0x142a4efc55306b2 0x138427749e180a6 0xe141c5850693c7 0x278602889e093cb) (w 0x16f24f3c4af0fd9 0x138427649e98afe 0xd7c1b184f293d7 0xa542f2863093db)))))) (q (q (q (q (q (w 0x272e1b189ca93df 0x14dc4e786910d95 0x27c61b184ec939f 0x18fa4f7c5f313dd) (w 0x17e43d249f38afe 0x27de27089e093eb 0x26662fe86451331 0x186a4eac53713a9)) (q (w 0x186a4fcc5550426 0x11416e48a7914e 0x27f61db833293f7 0x27e62aa886f13f1) (w 0x1b4a4ffc02d0391 0x280600b8021003a 0x19424eec21513b9 0x280e31e86430afe))) (q (q (w 0x27d2502c57f0c85 0x5ac4fd49f58be6 0x281e033842293f7 0x13ca504c2b705a1) (w 0xd7443a4a0b82e6 0x1804321487586b2 0x14dc29d84ec941b 0x10041b78484941f)) (q (w 0x284e2c288609423 0x207250ac57f0a45 0x285e2f982c30aca 0x286604983c30151) (w 0xf0c2c083170741 0x204250dc4ad0126 0x28762f988118c8a 0x287e1ac835d0bad)))) (q (q (q (w 0x218a510c5470b7d 0x180c30e4a23856a 0x25c64b88402944b 0x285a513c23f0d1d) (w 0x743704a178c8a 0x28a63d88021002e 0x10ea515c5e10c85 0xf5c1f8412b8256)) (q (w 0x28b630586348877 0x13844c383870a15 0xdbc1804a2f834e 0x36c518c3ff0802) (w 0xd3c2424a338026 0x28de305862e946b 0x100451cc2e5065d 0x27ee00e89fa9477))) (q (q (w 0xc0251ec467097d 0x178428c4a3f802e 0x10c42484a418c72 0x265e1eb89969487) (w 0x26ce3f380211365 0x1e4a522c4af0f4d 0x15242d24a47895e 0x292e1cb86429493)) (q (w 0x1302526c3b30985 0x5ac1474a4f876e 0x17941494a5182de 0x39c181842294a7) (w 0x295e18e841e94ab 0x29664bd82ab1155 0x1f7c010801d0dbd 0x12b6256841894b7))))) (q (q (q (q (w 0x147c28c8237036d 0x297e06d840094bb 0x2432530c1a7038d 0xfa4170490d8556) (w 0x299610e80a494c7 0x1ff22b9c5850ae5 0x18ea533c56308fa 0xfe414a4a698b0e)) (q (w 0xcac1c284c087f3 0x29b633f818494d7 0x203a535c3a514d5 0x59c1504a6f8702) (w 0x225c2bd4a7182ca 0xba42a984ec94e7 0x29de4e2876e94eb 0x1b2253cc9e50981))) (q (q (w 0x6ac1504a7b8d3a 0xe0c1bf850694fb 0x15ea53cca7914ff 0xb541954a818d9a) (w 0x129420c4a8385ae 0x2a1e10c8184950b 0x170432185750a11 0x186a544c61d0c02)) (q (w 0xe5c1904a8b8562 0xc7a547c513151b 0x105e0328395082e 0x120e24383490905) (w 0x2a405580350111 0x121e0aa88b4806b 0x51a45ac0890159 0x3cc3684a91892e)))) (q (q (q (w 0x251c31a4a9381de 0x2a56244840c928f 0x18b254bc47907f9 0xbac52c4a998aba) (w 0x2a6e2a488a694b3 0xbac1974a9d85d6 0x10a407a881a953f 0x2a8e2af84fc9543)) (q (w 0x1302552c2b11535 0x1ec08f4aa7876a 0x564079811c9553 0xc1c2834aab80ea) (w 0xc2c1954aad8aee 0x47a558c2e5155f 0x13fa559c11900b2 0xf8c2014ab5926a))) (q (q (w 0x26e04d814a956f 0x13ea55cc5f90521 0x13ea55dc561032e 0x8c40524abd89ca) (w 0x271a55fc1b70122 0xb941fd49c78432 0x2b0e17584f09583 0xfd2562c1290299)) (q (w 0xbac1fb487390e6 0x2b2624584be958f 0x2b2e15a89dd05a1 0x2b36218843707e5) (w 0xb5416c846d07e1 0x17b2568c78f159f 0xac44ba4ad389ca 0xfec02183fe92eb)))))))) (q (q (q (q (q (q (q (w 0x2b5e22f89c495ab 0xb4a56cc3a30659 0x99c2e64adb8172 0x2b7e16d82d915bb) (w 0x12fa570c15b09ad 0x161c31f4ae382aa 0x18fc11c814a95cb 0x2b6e06f8ada95cf)) (q (w 0x34416a82d907e9 0x17cc3b78ae98eae 0x141c3bf4aeb8be2 0x1e4c31c85750afe) (w 0xb6c16b89bd0f16 0x10ac4054aed8c26 0x2bc6567876e95df 0x2292579c2bd12b9))) (q (q (w 0x1d5a57ac2d505ae 0x17c42f9876f10fe 0x29da57bc78f05b2 0x2bee3b78af988c2) (w 0x99c57ec2af04f5 0x8440fd86aa95ff 0xabc0aa827905a2 0x99c19f87830e1a)) (q (w 0x18b432287929603 0x1574276877a9607 0x2c1616d82d50a8e 0x2c0e57a878b1606) (w 0x1e3c221844b15ee 0xb6c16a84ec95ef 0x192c582862c960f 0x1e4a584c4430896)))) (q (q (q (w 0x2c363168b0b8c8e 0x1afc3b9848f0819 0x9143c98691133a 0xb5c155862705a2) (w 0x1e0c38682d90676 0xe8c5414b0f867e 0x2c3c41087929623 0x110c223844b161a)) (q (w 0x2bdc3bb8b090f16 0x4cc1fa4b098f1e 0x1354215876f138a 0x111c16a82d91622) (w 0x1352586c14f0886 0x2b6c1ff4b0f9622 0x1362588c4430892 0x2c345844b138796))) (q (q (w 0x1e3c5758af70eee 0x2bde2a48b0695d7 0x232e2fa88cb0edd 0x173c223844b15da) (w 0x232c4de444784ce 0x1e4c22386490f16 0x111e575861304ce 0x111c3ab85f915e1)) (q (w 0x10ac588444795d6 0x111e2238aeb15e2 0x2b2c168809f0109 0x119c15b84c3027a) (w 0x111c3bb808582aa 0xc3c1870d15d6 0x21204fc121066e 0xcdc00187830e1a))))) (q (q (q (q (w 0x1dfc2fd8a04810b 0xb5c3c5857b0a1e 0x4f63c982db0676 0x1e2a042c1210109) (w 0x112e322844795ea 0xb5c46a450f8c7e 0xacc09d48cb85b2 0x19b40fd80d50106)) (q (w 0x173458086050d56 0xb6416b84110536 0x3400187830e1a 0x36090833f05b6) (w 0x93c12188970279 0x2c0a041c7830e1a 0x21400641218be2 0x8423e8120801b))) (q (q (w 0x112c31841218f0a 0x4a400b82a708fa 0x52c049812105a6 0x1e1400686ef02b2) (w 0x17c446587930c0e 0x5543b780850f1e 0x3616c82d7152a 0x3600683ed15f1)) (q (w 0x21615181910519 0x4862fd857f0c71 0x200a006c09f0019 0x111a09dc3e1084e) (w 0x1dbc56b878f13ae 0x4f63c98a470276 0x1ddc00687730eee 0xffc2e78aa0801b)))) (q (q (q (w 0x111e21483e115b6 0x2b62225c5fd0f25 0x127408b84d500d6 0xb5416b815b01ea) (w 0xb5416c89950852 0x1042223c4470ede 0xcb2302c2d905ae 0x20e4062811700d6)) (q (w 0x45a196c2d505ae 0x1dbc56d83fd0076 0xcb626a83a3065a 0xb5c41cc06b065d) (w 0x191c568489785aa 0xe8c19548d58f26 0xb5c46a84d9137b 0x10ac3b7848905aa))) (q (q (w 0xb5c2068489065a 0x56c30280e705b2 0xcb600684470ee6 0x123c2e686bb0d65) (w 0xb6419d8acf0536 0x10343b7833f05b6 0x12d416c82d7067f 0x20e641c811691ab)) (q (w 0xb4c05c88d50856 0xb5c30280e7065a 0x56c223877305aa 0x10ac53b432d801a) (w 0x127c31f4447889e 0x5c16948d58b0a 0xda41df8a058042 0x19244284a478f0a)))))) (q (q (q (q (q (w 0x111c523879314ef 0x291e04f800d065a 0x99c568c0d115f9 0x2bae22789c495b3) (w 0x64c0cc82a5023d 0x15c42f385010072 0x4a417e82010802 0x17d404f82d302b6)) (q (w 0x2f40ad8838813f 0x1e3c57b877b013e 0x2bac3b7847908ee 0xcb422382d505ae) (w 0x36523878b001a 0xb4c3b780dd15d1 0x3600680b915b6 0xcba04fc5f712bd))) (q (q (w 0x107a05cc2d505ae 0x8a40cd432d8bfe 0x20e62c58522888f 0x39c07a84110ee5) (w 0x26b24afc2d905ae 0x100a523c2db05ae 0x128c31f4adb89ee 0x2bae258863e95d3)) (q (w 0x2bd43bb4aed8b0a 0x2c0e30085cc95f3 0x29a2583c5f11299 0xe5420f4b098c0e) (w 0x1fc08a4b0d883a 0xdbc2004b1182b2 0x28441ff4b1587fe 0x2c5e44f86ee9423)))) (q (q (q (w 0x55c3774b1980f6 0x135258cc07b1632 0xff258dc3a3089e 0x19420e4b1d88ee) (w 0xc6420d4b1f8832 0x11ec00e8b2181f6 0x6d41cd85949647 0x13ea592c51f0a32)) (q (w 0x18c20f4b278aba 0x5cc06287409653 0x9ea595c27904f6 0x2340a54b2d818a) (w 0x1bbc598c159165f 0x39c2448a83076e 0xb6416b8605081a 0xb644ca81169667))) (q (q (w 0x2ccc3b9499585aa 0x2c3a09ec00d027a 0xb6416b840d0912 0x1ddc23c842b02b6) (w 0x17bc54c4b0f827a 0xb5c19f86049533 0xcfe09e8b0f05b2 0x2c7a587c5e30c61)) (q (w 0x135a2ecc5d90bc6 0x1e140ad8b231616 0x31457f4b0b8852 0x11242258b1e9647) (w 0x1dcc214849d1616 0x4f43bb800d067e 0x5441278a08867f 0x28262158af08897))))) (q (q (q (q (w 0x1dbc0708af30ead 0x3dc302877295e3 0x3145784b0b81ce 0x2c2c44b8117132a) (w 0x1ddc504815b112f 0x3419f878f027a 0x4f6523873e801b 0xa4a19fc4a309b1)) (q (w 0x4f43bf49958322 0x30a09ec5250a56 0x3c406b826f07d2 0x2bc64338a1c9413) (w 0xb42502c01d1409 0x157451b4b3382a2 0x28163c28a04946f 0x13fa117c22f0ae1))) (q (q (w 0x17bc4964b3589ca 0x103424e8772925b 0x18342264b378912 0xe4c31f4b39892a) (w 0xb5c59b4b3b8722 0x257c0a34b3785b2 0x257e006815b166e 0xdac1fd85e30c59)) (q (w 0x2bca59bc5f106ce 0xad44464b3d818a 0x93c1dc85a2911b 0x2d061168570967f) (w 0x168a5a1c3e7163d 0x19145844b458496 0x2be64af8af89613 0x4f45a3c17309f9)))) (q (q (q (w 0x10043ab80c51032 0x2d261f08427126e 0x2b7a2dbc5890b6d 0x257c3bb8b019602) (w 0x12245714b4b8c26 0x28241a68b0b0836 0x343888b4b0eae 0x1df2585c95f0eee)) (q (w 0x8f43ab8b4b82aa 0xe3c16985b91412 0x4f45858319072e 0x342ae8b4905fa) (w 0x17c4227895f0eee 0x281457c878b084e 0x1dfa585c47d08ea 0x19a40398a471436))) (q (q (w 0xedc2ac86ef0d96 0x2e42788a830432 0xb54004800309da 0x257c3bb833705b6) (w 0x14ba001c6130f16 0xc3bd4009837e 0x11d45028af91616 0xaac447400388fa)) (q (w 0x12ec31785bb066f 0x191430385850746 0x10342a387931506 0xb5c09e877b09da) (w 0x1ddc16d82d505b2 0x16142da413d92be 0xcac3c983a30c8a 0x4f416a82d7160a))))))) (q (q (q (q (q (q (w 0x1dcc57a85f10f16 0x28144af87770006 0xb4a001c47d08ea 0x29ca09ec0f701e2) (w 0xb5c27885070302 0xb543c1870d0676 0x22b219dcaf705b6 0x1dfc2bf85fb0c02)) (q (w 0x1e4c57b878b0676 0x4ec3b9433b95be 0xcec334c40d0ab3 0x1e3c3c982d905ae) (w 0x16142de433b8006 0xb6416b86688b7b 0x1dfe06f88588cd3 0xf842fe841d027a))) (q (q (w 0x2c5a09ec5f5084e 0x51c3c1c14f02b2 0x4f43b9860501ce 0x1ddc00686690912) (w 0x1dec3c9844f12be 0x225c169413d8676 0x34504842705fa 0x3d408b433b926e)) (q (w 0x19a401d83008cd3 0xf8449b8b150676 0x1dcc0a784270677 0xb6416b840d097e) (w 0x17e4070895f0eee 0x3842fc833a8ef7 0xcee4af87770f06 0xb44300829f0105)))) (q (q (q (w 0x56437782b70c3a 0x198a041c605029e 0x15c58c82d307ca 0x39c0418145022e) (w 0x3419d87730c0a 0x1224070895f0eee 0x39c0a340578ef6 0x109c3b986050106)) (q (w 0x15e3bd848900ae 0x113c006813d0eae 0x16ea001c0030f1e 0xfc43b740839676) (w 0xb5416c844f0006 0x4f622f83f08007 0x2b3c3b7800d00ad 0x1e3c4af877708ce))) (q (q (w 0x15c59e875680af 0x18142ac40578f1e 0x1bbc0ac811701ce 0x2e4195806b076e) (w 0x2b5c3b782d505ae 0x1e3c4af87770f26 0x5640a3405780ae 0x103437780e70912)) (q (w 0x2a0c3b983b70c0a 0xb6416b8057084e 0x1e3c56b876f001a 0x2c0202bc95f0eee) (w 0x257c3bb80570c26 0x8e4578878a8173 0x1c440a6850f15ea 0x257c3bb800d0f0a))))) (q (q (q (q (w 0x103424480570006 0x2e43ab82d905ae 0xa82006c7931196 0x109c41b414d81ce) (w 0x17cc57d833b81c2 0x257c3bb80b90eae 0x343b980570006 0x361f3841c8007)) (q (w 0x15e1f384a70839 0x179c27f844709f1 0xabc30f40b98baa 0x129e2a385a4888f) (w 0x20aa287c15705a1 0x191431645598c96 0x18162f786070aba 0x1bbe23c85f107f5))) (q (q (w 0x1dee23c86470ff9 0x1e0e07085f90525 0x20de01d80430235 0xa4a42cc48909a9) (w 0x223e2fb819101ae 0x66a44bc49f1425 0xefc2b948cb844e 0xa822b9c649068a)) (q (w 0x8436c495f8ff2 0x28163d0801d002e 0x282606b80dd0db1 0x106c20e831d14c5) (w 0x2c44314a138bfe 0x9b41474a1b8542 0x9540f94a478322 0xf542084a638362)))) (q (q (q (w 0x2a0e2fd851894e7 0x2b3e1b184310685 0x198256fc0450335 0x22aa578c0cb01a6) (w 0x36c3314af588be 0x5c52d4af787ca 0x19845674a5b8fbe 0x187413d861b005a)) (q (w 0x1dd413d4af984f2 0x17f41f38a848eeb 0x2bee2168118950b 0x1402580c3ef12b9) (w 0x26c40c3456d8ada 0x1a2c32f867b01d6 0x10e43584b058d1e 0x2c5e10c861e9617))) (q (q (w 0x2c6611c839f0b25 0x2c5e15d8b1704f1 0x3ac15080550821 0x1b9c03f87049693) (w 0x24ba5a6c24f0496 0xc0c2094b4f87aa 0x5a40b2892096a3 0x17e4071896a9243)) (q (w 0x2d4e0aa8a3c92d7 0x1af25aac24b131d 0x103a5abc0d701ba 0x2aa5acc6430912) (w 0xcea5adc3cb02be 0xa4a5aec5f308f2 0x39c4034b5f8bd6 0x2d8403589da96c3)))))) (q (q (q (q (q (w 0x4625b1c70514e2 0x2d8403c815b16ae 0x2d8c5388b6181ce 0x2d96323873896c7) (w 0x2d9e3258b550e61 0x5c00e80210d79 0x13741ce8377087a 0xf2c5ad80ad09b6)) (q (w 0x8f412486e702be 0x276c4c7873100d6 0x1c145b3872b16aa 0x23ea5b1cb630546) (w 0x1ce43928b678bf6 0x59c2e686011242 0x10ac38a83d502d2 0x2d945b184290e32))) (q (q (w 0x15fc2fd88ba96c7 0x2da6490872496cb 0x1c645aa873116ca 0x1c145b5c7391336) (w 0x248438c4b6d8546 0x1c925b7c7391336 0x2dbe39c8b6f16ca 0x5544e0c9c105a1)) (q (w 0x207431682ab089e 0x5a40b184ef0a8e 0x1c745b787310be6 0x2dc639c860716c6) (w 0x1b9c0d78b571621 0x8f45a6824f03d6 0xaac433815505a2 0x2d8c38e872b02c2)))) (q (q (q (w 0x39c5b7873116da 0x6440b381650542 0x2dac3828b710e42 0x113c3ff87148e57) (w 0x21431880c501c2 0x17cc4cd87190e56 0x1ce43038b6b0e0a 0x2612395cb710e42)) (q (w 0x55407684c30cea 0x11841f983d70ffe 0x1c06280e10e2a 0x1c74394870d0016) (w 0x29c4322873116c6 0xaac31a49858e56 0x1694168844f0a8e 0x93c1dd81570986))) (q (q (w 0x39c4c28b108777 0x1b9c5aa870514e2 0x181c32287310776 0x17cc5b1871d0e56) (w 0x1cc45aa87050546 0x1cae39c872b0c8a 0x15d44c2c4890c7d 0x29c61b882fe9337)) (q (w 0x190c5a6c5e30845 0x59c1ea85cc96af 0x119c2614b6382d2 0x2c443738b6b876e) (w 0x1c5422f87fe96db 0x1cac39a80c501c2 0x1b9c0ab8b6c96df 0xa8407382a31622))))) (q (q (q (q (w 0x59c0b2872b0e6a 0x102458186428dcf 0x10260b481670912 0x1b242e185570c35) (w 0x114c351840d09e2 0xe941d683270652 0x15fc20484c1097e 0x1cc439282cd0592)) (q (w 0x2d5449089db131e 0x58c5b786e70e0a 0x1ca438681f702d2 0x1cd439c81670542) (w 0x2c420fbc1650e56 0x17ec5b444098546 0x1c520fbc73903ee 0x1cd406280e111c6))) (q (q (w 0x1e435e46c98e56 0x1af6151811500fa 0x192439285fb0c79 0x18045aa87311242) (w 0x1c7439c84a316c6 0x11b444946e783ee 0x1af4137888f0e42 0x56c37387050546)) (q (w 0x5941ea82a101ce 0x1c74395873502ce 0xa8235ec6c903ee 0x59c0b282a316c2) (w 0x1c7435e87150856 0x27cc39246bd83ee 0x1cc449084a30c92 0x1af43828b550e72)))) (q (q (q (w 0x1ce20fbc1f70e3a 0x1af60fb87190936 0xc0c2fe84af16ad 0x142c39c80e70aea) (w 0x59439282a10a12 0x7dc38c816902ce 0x130c1c084908d93 0x18741eb82cb097e)) (q (w 0x117c50186010b9a 0x12bc33a87150d7e 0xa8439c80ed0276 0x1c0b381650e3a) (w 0x1cac39a81690016 0x7dc38c86c90bfe 0x1c1403581c8800f 0x246406e82a3022e))) (q (q (w 0x5940ad80f51426 0x10a4364816302c2 0x1c35e81f70e32 0x2e19184bc800f) (w 0xc7a076c85f0af5 0x16720b0c51b072e 0xabc13c41658aea 0x7de06288dc82d3)) (q (w 0x9e400382af0e11 0x59c003870902c6 0x58e12988ee800f 0x10ac23c8b0f1299) (w 0xe4426e41678be2 0x1af602282fe8ceb 0x1afe2b183c50b7d 0x1b260af83cb09b5))))))))) (q (q (q (q (q (q (q (q (w 0x2062373c06b0665 0xb6c271470581a2 0xb6e16d86a889c7 0x2d92117c379045d) (w 0x38450443798c8a 0xcee2fc833a8d53 0x28da384c369166d 0x14a4531470d8bde)) (q (w 0x1c6629b8ace8e2b 0x223a38ec5f7148d 0x11d438747218546 0x1c9630388ec8e1f) (w 0x2722394c5f91465 0x11a4178472b8b36 0x15ce1a8857285e3 0x25b2398c64712dd))) (q (q (w 0x14dc4c9473581c2 0x217e10889f88e73 0x280a447c3451469 0x176c29048dd8bf6) (w 0x9bc390451d8a3a 0x1c861f287288a43 0x277a394c35b10e9 0x11a450f487586b6)) (q (w 0x114422e834291db 0x27bc2f18ada91df 0x27ea490c6310c66 0x2784431494d8042) (w 0x99c150827d0162 0x9e2431c007034e 0x99c43181c70426 0x9c13e4213834e)))) (q (q (q (w 0x72400182670426 0x218e0c1827c8427 0x2c4a4b6c64710c1 0x69c150496f8c92) (w 0x264e1b88632931f 0xc024e4c36f0d79 0x13d658a804509ea 0x1d1a4edc30b0a0d)) (q (w 0x276a4efc7bb130e 0x1f2c50049ef89c2 0x1594161863293f3 0x126c21486c88acb) (w 0x3dc07886dc8d93 0x6400880e493f7 0x1a3435a848e81cb 0x280e3c987e51403))) (q (q (w 0x13b2504c44f0985 0x287e2e382e90a96 0xf9e2fe83e70845 0x28ce074826b0541) (w 0x28d6234889907e1 0xfc430e802f1445 0x2bea511c00707e6 0xe041984a378546)) (q (w 0x220e1828883148f 0x622531c2110311 0x3745544acf8cee 0x3c406b81189553) (w 0x2c0e0a984c295b7 0x2c4e2338b0f876e 0x130c1da83b70dfd 0x2d562c68642966f))))) (q (q (q (q (w 0x1b92437c86f1225 0x23ca5b0c0f301de 0x23ce2fd85230a82 0x12f233ac67509ad) (w 0x85439c4b6388be 0x1a9239cc59d0b46 0xad430e4437886e 0x36c04f87208d4b)) (q (w 0x18c033841a813f 0x16402e841a81b7 0x2d9607c8a1280b3 0x2da600f8013093a) (w 0x2db61e383c1002d 0x2dbe2e985e70805 0x2dc6260835b097d 0x25f23bcc0070ef1))) (q (q (w 0x1c329497d800e 0x3e003800e8ca7 0x198232bc0070cad 0x1c32c4661800e) (w 0x197e003865e8cb3 0x1a42347c0070d1d 0x1c3454691800e 0x1976003865c8d17)) (q (w 0x7ea343c0070d0d 0x1c4b341fb800e 0x20ce003883292cf 0x273a513c007144d) (w 0x1c50d49cf800e 0x1dd600387749437 0x2bc257cc00715f1 0x1c5824af1800e)))) (q (q (q (w 0x197c34281ac800f 0x2c1632f868e8d0b 0x1d12367c6590d9d 0x1c025b9c7ab02f6) (w 0x197c33e4b75876e 0xed42d14b77830e 0x5c00e86e496f3 0xd0a5bdc7bf0042)) (q (w 0x289c1684b7d8cc2 0x2e060d3892296ff 0x2e0e15085c90a11 0x9f21b7c36f1325) (w 0x154c419427d82f6 0x264e30e861f0c06 0x4a244dc16d1135 0x45a060c0c10892))) (q (q (w 0x106a02cc0f700b2 0x2dda224ca130642 0x2dde13c827b005a 0xb125c2c3050819) (w 0x9e25c3c1fd040a 0xc7428f4b898302 0x1a9a5c5c5ff0366 0x23125c6c48d0916)) (q (w 0x13525c7c46d01a2 0x2df25c8c37506d6 0x33c0648b9385ce 0xc141ea88e307e2) (w 0x38c2014b95861a 0x1af427d4b978bf2 0x150c29f834b09f2 0x2e6e02e831e9733)))))) (q (q (q (q (q (w 0x146a5cec4fd0f95 0x19c28c4b9f8a4a 0x150c2a08ba18a36 0x2e9606288e29747) (w 0x6dc5d3c31f0a45 0x2d3e5a787a09753 0x2e960708ba50f41 0x23f25d5c1a70395)) (q (w 0x154441948fd82e6 0x2ebe2fd863a975b 0x13e25d8c089014d 0x1e8256fc4fb15be) (w 0x25725d9c0e714e6 0x3a42074bb5818a 0x35c06e8696976f 0x2eee07781189773))) (q (q (w 0xf2c2da86490fcd 0x97c13085410a7e 0x2e7212fc2070406 0x2e7629f82e505d6) (w 0xde45dec2b70fc5 0x1efc3f3815505a2 0x80c130823d04be 0x11ac353425f840e)) (q (w 0x1f9a5dfc65908b2 0x2ebc3f34bc191e6 0x97c2d985410a8a 0x97e103820304c2) (w 0x2a9a5e1c0f50839 0x17c43164bc582aa 0x13ea5e3c53f0a8a 0x82c10387cb103e)))) (q (q (q (w 0x190a40fc5430a7e 0x15042a287e70bf6 0x17c41f08ad49793 0xf345d84bcb88f2) (w 0x98c3f384a302b2 0xd2c10382030a52 0x445e4825f06a2 0x1f9a5d8c06100ba)) (q (w 0x19c5d8851b0bf6 0x1f9a5d8c5430a82 0x2ec418f8bc9095e 0x80c5e04bb186a2) (w 0x2f062a1820b0e5e 0x2f040eb8a830fcd 0x2ec412f85430a82 0x2e261568b8884bf))) (q (q (w 0xadc3d089470fc5 0xa8c14880c501c2 0x251e155853f0a8a 0x1a5a495c92b0805) (w 0x77408a80f301de 0xa8c3c180e112d6 0x53c12f87d5169e 0x177c11e894705a2)) (q (w 0x173c3f385fd0f62 0x77414f892283bb 0x207c3f385fd0f62 0x77612f87d50b9e) (w 0x1aac24784b91325 0x103c2e683110872 0x6ac32c83dd0822 0x1a2c27087850542))))) (q (q (q (q (w 0x14d434386b503f6 0x3ac14f8a1a969f 0x9ec0c08183169e 0x1e1429a82d104f2) (w 0x97c3ea8267047a 0x5cc0b44b4f855e 0x2d3c3e584fb1763 0x1ec40ee876704ce)) (q (w 0x14fc2e787e70bfa 0x5cc43641dd8a86 0x1e845c787e29783 0x2f0427d85f50bde) (w 0x2f062a1853f055e 0x1f9a13bc27707ed 0x268e2a085451346 0x15042a2849b0c85))) (q (q (w 0x2f3e0ee89a2979b 0x1ec25e8c4a30c85 0x2f043e58bcf169e 0x2f060c78696969f) (w 0x5541684bd381de 0x1efc5ebc23d17ab 0x15042a286430946 0x207a5ecc7e703ba)) (q (w 0x2ef240fc7cb0bee 0x7c25dec7670be6 0x2f6e3b381730546 0x122425184c10f7d) (w 0x151416587e70c86 0x1e434b4bdd8a82 0x2a020f1c1e3006e 0x86c2cc868714fe)))) (q (q (q (w 0x78c5ed84ef17ba 0x2ef44a3826f13b6 0x14d43d88bd90556 0x1d9c40f84e103ba) (w 0x77612f87d5169e 0x7720f1c0f50229 0x17f43f341dd979e 0xab434849479346)) (q (w 0x1f40c781f09347 0x80c163828e9503 0xac413f4b4f8416 0x2f3e2fa84fa977b) (w 0x19ca5ecc2b51065 0x248c3e546738cae 0x173c2fe84fb0f62 0x1ec25edc5430a7e))) (q (q (w 0x190c2448907095e 0x69c0e3817317b6 0x1d3c11e85410a8a 0x7743f3825f0faa) (w 0xc4c075892683bb 0x2f6e0d38906924f 0x18fc2fe84890f62 0x2f762a085450c76)) (q (w 0x104a5efc2ab17a9 0x2f861858907053e 0x18fc2fe84890f62 0x1f542a085450c76) (w 0x22b425f4be384be 0x18d4147844f0bbe 0x1d9c16885f30556 0x7940aa86510efa))))))) (q (q (q (q (q (q (w 0x2f8c2d9826103be 0x15042a28203096a 0x77411e853f040e 0x2f8e33d868a915b) (w 0x2f9630184570c31 0x1a5c070842b1565 0x190a1a5c34b05fe 0xd2c5548be7898e)) (q (w 0x57c2908b4f0bbe 0x140432385410a8a 0xd2e2a1853f0bee 0x47c08a842b1765) (w 0x1ec41858bb51767 0xac4168814f128e 0x794296834b0ece 0x9843f181e703be))) (q (q (w 0x80c2d9864704c6 0x97c3ea823d040e 0x77645687bf03ba 0x7740f2c54115d1) (w 0x106a0eec8ad0f7e 0x7743f341e781ea 0x16c0ea81ba83bb 0x98e0338b2883ab)) (q (w 0x97c0ee8207037a 0xd2e21383e10bfa 0x22b60eb81cf09f5 0x248c3e585f50372) (w 0x68c2a1853f040e 0x6e612f87d503ba 0x7742a1853f1159 0xd2c0dc87b0915b)))) (q (q (q (w 0x1a4436b41b98fce 0x75c0e784fc8697 0x10a418587b09653 0x2fae32481e497d3) (w 0x81c10181bf04c2 0x2f9c08f4bed8fce 0xb44062814f03ca 0x15141ea82af07ea)) (q (w 0x81c0ea823d0a82 0x6e43d0825f0fce 0xb9445685cf03a6 0x7745f6874f1652) (w 0x2f343d841d58a7e 0x22b43b385cf03aa 0x2fb43a781d7103e 0x7563e587e703ba))) (q (q (w 0x1ec424d80db0379 0x7544a58be90616 0x1f540ee81a3040e 0x36e3df87e704be) (w 0x9842d98bdd0fcd 0x81c10181d70e9e 0x75612f87d503ba 0x2e740ebc17304f1)) (q (w 0xac430e8af50b8a 0x17bc3b387e308be 0x1e840ea8b990bee 0x2d2a0eac0db0372) (w 0x18d240fc0db047a 0x113c22f87e30be6 0x151414680c5158e 0x1f2c0dc87a10a7e))))) (q (q (q (q (w 0x207c3b380db03aa 0x2f7c0ee81cf03a6 0x15ea06dc0db047a 0x5dc0dcc6910dae) (w 0x1d3c13081c70b2e 0x14d4103820301b6 0x252c47f8387047a 0x97c3ea81d50f96)) (q (w 0x9fa06dc1dd0346 0x246450941cf82e6 0xc820eac15b01ea 0x5cc280406180c2) (w 0x97e22f8a5883bb 0x207e2788a8709d9 0x10ea456c9f70cbd 0x1b1221dc2eb08ae))) (q (q (w 0x25f428549f78cba 0x5dc11f81cc92fb 0x1ab635683bc950f 0x2b1e0be82f309e1) (w 0x252e0d483131295 0xeb417489f10985 0x1a2c0d2865893e3 0x2e762fe8bcc9653)) (q (w 0x2f3630184310c31 0x2f1a5eec64703c9 0xaac3194bc788f2 0x2f7e1f9827b089e) (w 0x26ea5f3c7f30fa9 0x16724ddc4e105d6 0x11742614bed842a 0x2fc623284c297df)))) (q (q (q (w 0x14d45004bf38762 0x1a1c3404bf58f0a 0xe141c588ea8d03 0x12245e48bf50faa) (w 0xe041c2832a97eb 0x1a0634081ac97ef 0x72c07580290cb1 0x28d25fcca33038e)) (q (w 0x2b443d04bfb87aa 0x2ff63b382670856 0x99c29f83d517bd 0x19241e588f897bf) (w 0x92c12487df0dfa 0x1ac02d81cb0376 0x68c06d853f040e 0x17dc5cc41bb8e9e))) (q (q (w 0x1f5429889bb0f96 0x2f2447cc7df0f42 0x7942158649098e 0x16ea263cbdd0fc6) (w 0xccc3ef83a30c92 0x14843e582eb127e 0x1fc03e86fd0d2e 0x14fc2a0806b00f2)) (q (w 0x12245e44b9981b6 0x39c5f482970faa 0xa8c5cc81151766 0x1f8c5d2815b098e) (w 0x1f9c21587a117ba 0x23e45cd88f2898f 0x1cbc10181e50c92 0x101c2a183510416)))))) (q (q (q (q (q (w 0x2e9440981bb07da 0x1f2a0f2cbdd0fc6 0x248c0e4832f11fa 0x148c3ea81a70616) (w 0x14fc1a885411736 0x1f2e03584070a86 0x69c16389a50391 0x1f2c2ef85fb0faa)) (q (w 0x82c101806b0376 0x1d3c5ee87e3174a 0x79408b87a10bf2 0x2f743f1815b174a) (w 0x15042a286428377 0x2fec22b8bf483cb 0x28cc15085c51446 0x17ec3ea81a70626))) (q (q (w 0xa5c539848903ca 0x1f9c3c2853507aa 0x187a0f2c0e70e9e 0x15145e84313856e) (w 0xadc46147cb8a82 0x1f5422781a70542 0x1f2c2ee85fb07fe 0x39c0f287a10bf2)) (q (w 0x1f8c5d2874f0376 0x1efc3f384c717ba 0x2e6404f87a08377 0x2acc08f807d0d2e) (w 0x2e940ad81bb0546 0x1efc2638bdd0fc6 0x1efc5fe81bb8fce 0x1e840688bde83cb)))) (q (q (q (w 0x1692263c647178e 0x86458b82111636 0x23e61588b8e8f97 0x6ec3b384c70fc6) (w 0x2a9247ec7bf0fce 0x1c2e785dd12c2 0x15042a287cb0c86 0x56c06287850a6a)) (q (w 0xac44ae8279005a 0x99c26387e30946 0x1f2c5f587de8f97 0x257447e87a1018e) (w 0x1efc26387e30562 0x7940dd87670fce 0x6ec5ce87b08377 0x9e20ddc7bf0fce))) (q (q (w 0x5540dd41e58422 0x1c0d38a32898f 0x3a44b347a18faa 0xcc23dfc0070d16) (w 0x4cc4ae47cb80e2 0x25862e7852291fb 0x92c4d2cb4b0375 0x2e8c18f4a238e9e)) (q (w 0x31457e4b1b8a32 0x1f5410b8a60971f 0x12242458bc91066 0x209c22783a9097e) (w 0xb445f982ab0c6a 0x14fc29a8545098e 0x1d9c2f981bb0f0a 0x55426148278496))))) (q (q (q (q (w 0x2e6e1d1844f1733 0x1f7c32285bb0c5a 0x15042a285f3104e 0x1d9c3f380db0a7e) (w 0x12245ed48278376 0x15145d7863f0faa 0x12d432887e70a82 0x2d444794b9d8376)) (q (w 0x1cbc10181a3053e 0x6ea101c5430416 0x864582420b96a6 0x2eac0e3861f0052) (w 0x1e1429a82cd0972 0x2f243ea81a70376 0xd7430f472f8912 0x2dfc35184630986))) (q (q (w 0x69c4938a330e5e 0x12342458bc90faa 0x1e1429a820b0912 0x1d3c41387e30376) (w 0x1d3c41387e3056e 0x1cbe22a88328417 0x130425f8b518752 0x6ec5f987850a6a)) (q (w 0x123424588329747 0x14d416882451746 0x2e8e0dd8bf30f0a 0x2ee42048bd30519) (w 0x130c1d180ab011a 0x2e8c1558635089e 0xa8c0ac807f098e 0x209c1dd874f0dfa)))) (q (q (q (w 0x36c29f85450be6 0x2d3a413c1bb0ece 0x177c07780f31782 0x1bf431d84090b9e) (w 0x15042a282d1049e 0xa8c3f18ba50fce 0x19443a784c7056e 0x1f7c41387e3173a)) (q (w 0x209e0dd8767096a 0xe8c22784c70985 0x17cc32285bb0c5a 0x36c29f85410a8a) (w 0x14a40de4b4f8376 0x63c5cec1f503d6 0x102407780f30d2e 0xa8c06d820700fe))) (q (q (w 0x81e52781ba81b7 0x20ca34bc4631499 0x1e1429a82d10486 0x293415a8690949b) (w 0x123424586970686 0x131c06d86fd040e 0x82c5a787e3174a 0x6ec3c28535104e)) (q (w 0x1efa06dc7670fce 0x9e40bc817b02ea 0x36c13387850a6a 0x1f7c51180da840f) (w 0x131e07586588417 0x81a34bca3312be 0x81e06d874f055e 0x1e1429a8bc90f41)))))))) (q (q (q (q (q (q (q (w 0x9e40bc817b02ea 0x173c31746fd84ce 0xac43f186450c72 0x81c24486fd0556) (w 0x15042a2874f0416 0x81e06d87e70a7e 0x1f9c14f820317cd 0x1a2c12289a48407)) (q (w 0x1e1429a82030d2e 0x99c13d8279005a 0x17ec58d420381b6 0x150c1a885410a52) (w 0xd4614f87f28417 0x1f7c1058be10fa9 0x81c3f384070406 0x61a101c0db055e))) (q (q (w 0x19ec35583dd13b2 0x1a3c34581fb0cbe 0x1692105c7850a6a 0x91410c82d10976) (w 0x150e0d589268a7f 0x1f5432886130416 0x12d42a08bc90c7e 0x122410381bf0fce)) (q (w 0x14fc13d802d0916 0x80c13382790fbe 0x61a105c1bb01b6 0x1a2c231867b1326) (w 0x6ec3c285351066 0x2c5c25c82d08a6b 0x19143f185350422 0x122413385410c7e)))) (q (q (q (w 0x9e4016820b0376 0x36c13387e704f6 0x122c2468207037e 0x36c15781bb0406) (w 0x36c4a387b081b7 0x6ee0358a3881b7 0x5ec17587131101 0x5ec27082128407)) (q (w 0x82e1758816840f 0x21fa109c32507e1 0x13ea29acad10b96 0x34c32c453f8bde) (w 0x1a8c0bb868e8a83 0xe2c1c085a28a8b 0x1aae07586608d2f 0x142237ec64712fd))) (q (q (w 0x10d42e647138af6 0x1d3e2fd8860886b 0xf543b3c2eb07e9 0x1e86251896e8f0b) (w 0x28923d8c6490c7d 0x1ca4261445788ae 0x1efe2aa861a8e53 0x7223eac8e30fc1)) (q (w 0x16743ee47df80aa 0x1f9e1ac84c28fc7 0x72a40bc6b30b99 0x18fa413c1c914c6) (w 0x93c2d2416582ca 0x7401086f090c3 0x60413f487f802e 0xad43df4881855a))))) (q (q (q (q (w 0x17ec2c688ba8f7f 0xd0c0748660928f 0x14c1af830508b2 0xf5420682970006) (w 0x181c54c495f85da 0x1da44d2c6471327 0x1d7c3b5876d0ec2 0x288e01881c893b3)) (q (w 0x2896176830516f9 0xf541f9895f07e9 0x2636125898c92bf 0x1f7432489930fa9) (w 0xfcc22787e5131a 0x257c3de87c907aa 0xf541f984610f0a 0x1f560678bbe8f0b))) (q (q (w 0x7324afc02713fd 0x1a24ffc027005a 0x1e8251cc08d00ea 0x1f0c38087e902b6) (w 0x14f429d85cc8f43 0x4cc3f28b7e949b 0x298e067865f026e 0xc143ea8a0f0f91)) (q (w 0x191c1f7844f1326 0x219c25189409327 0x56c4c987330dfe 0x2c407382490496) (w 0x113c2f9882100a6 0xc4416d494181b6 0x17343ea868b02ee 0xa7c3598a4d038e)))) (q (q (q (w 0x11b422c83d50536 0x33c32f86590cc2 0x2dfa4c9c0530162 0x4cc53189410f7a) (w 0x2c4067865f026e 0xf54206899300a6 0x1fb24a0c003052e 0x92412589410f42)) (q (w 0x1e14001846d1326 0xf542068297089e 0xdfc1c3859c9283 0x9bc09481469327) (w 0x71c0b9829504da 0x5d4156827e8253 0x1a6046806894c7 0x14942bf84e51505))) (q (q (w 0xc2c35184e29637 0x1a8c40b4b4f860a 0x173240bc305169e 0xd8c2ad4b4f89c6) (w 0x113c4a089d89747 0x2e9611f89aa9283 0xd7c51284e30869 0x20641f983f502f6)) (q (w 0xc2c1ea8267149a 0x2ee60d38a1a9767 0x2efe2f7862b0a01 0x2f0606981791031) (w 0x3445e0865f1765 0x2ece07580e90006 0x1f343e384a312ad 0x1f525e3c7d10e46)))))) (q (q (q (q (q (w 0xc9414e83f1149a 0x1f525e4c1cd038e 0x2f461758893141e 0xfc4192829f104d) (w 0x2f240c481f90faa 0x2f26001865f0cfa 0x209c14e8a4d144d 0x92c4a083f1064a)) (q (w 0xc32f8bc90cfa 0x10345d98785060a 0xf5414b80e901d6 0x115c301812a9283) (w 0x26fc5ca846d07aa 0x10343c2894108da 0x2f42095c00307aa 0x18624a0c3d5060a))) (q (q (w 0x25040954b958b8a 0x1e1407580e90006 0x33c14b83d5081a 0x1e16230812b8f0a) (w 0xf541f8800b0819 0x1f02005c7850256 0x1f2a095c6470c8a 0x25bc26c87010746)) (q (w 0x73c4ac47858c92 0x73e2ae882b0556 0x28923e5c04b0661 0x26ca4b7c2e7061a) (w 0x13c3ef4bb38c12 0x14402581c88fbf 0x232a3efc7df0822 0x3a405a48cb807a)))) (q (q (q (w 0x2f040968007016b 0xfcc133827b149a 0x2f2640c817507aa 0x13fa5e8c0e90821) (w 0x3445e44bd38bde 0x5ec3824bc98006 0x27dc2ab47059792 0xe041c58b4513ef)) (q (w 0x15fc5cf4bc99066 0x2f225cfc5fb09ca 0x2f2622b861f06c2 0x2f76186806d065d) (w 0x21da5efc1a70a19 0x25645c3860b02d6 0x10842f786330c5a 0x104243bc0db0ec2))) (q (q (w 0x1f2e1c283810f96 0x1b441380510821 0x1a8c33e8051861a 0x21fa5f0c0010f96) (w 0x1da4239847b112e 0x1d7c3b6864713b2 0x178427c4be781b6 0x1f5606487d497d3)) (q (w 0xfc25f5c3591731 0xe8c2534bf388c2 0x191c12584d90c5a 0x1d7c3b689d90c0e) (w 0x56c4ecc7610bde 0xfcc3af844f0912 0x16344b64bf587aa 0x1ccc3eb88670bf6))))) (q (q (q (q (w 0x18b41168bc71532 0x36c2f986070c62 0x1ee454c87c0978f 0x2f1e303812b178e) (w 0x15745fdc52509f1 0x1f443ed87eb09ca 0x1a5a5fec5f3178e 0xe2c5ef8bfd0496)) (q (w 0x1f725fec489070a 0x1f243de898d134a 0xb945fe8a031402 0xc401581c8934b) (w 0x2fd25ffca330cc2 0xd7c2278acd134a 0xc1ea83f307ea 0x1e145a287e8934b))) (q (q (w 0x28041c283810716 0x56c3f084890fda 0xd7c4d287858f86 0xfcc1fa8acd089e) (w 0x1fa24d2c00307aa 0x2d9c4b24bf5973e 0x1d7c3b686470c0e 0x69c14e8b4e96cf)) (q (w 0x197c0358677104e 0x39c07581150ca6 0xf5421c8b670822 0x32401780c50006) (w 0xa764d2875f02b6 0x14633c80510cad 0x14435a829d091d 0xc4d2802f0192)))) (q (q (q (w 0xdf443f429d87aa 0x276423d8473053a 0x36c3af815b0912 0xa76382800b054a) (w 0xa741f8844f13b1 0x12241ea875f02b6 0x169214ec00b0e0a 0xa64413487f8496)) (q (w 0x194c16d86770b9a 0x32401780030cc2 0xc941ea892f061a 0x7342a381dc93b3) (w 0x27620eec24b0b4a 0x17324ecc4390816 0x18fa14dc2db0536 0x2d3e5ef82db8aea))) (q (q (w 0x2c433086470536 0x71a5b3c02f0006 0x92c5dc85a50432 0x209c09585c90652) (w 0xbc0d38b4f0a16 0x198400584890536 0x2c432986770e0a 0xc1ea841101d6)) (q (w 0x2444334c01805e 0x1c0c11f814b0252 0x209c2e480711772 0x17cc06281a70a16) (w 0x56c14d80db0e76 0x194c33b8c010f8a 0x39c05880eb0cc2 0x10bc21c89d90822))))))) (q (q (q (q (q (q (w 0x122400183d50682 0x4a601787050016 0x2cc52682e71401 0x4a424786b500a2) (w 0x1c14005800307aa 0x1ac45b34129805e 0xbc00180b10cc2 0x1bdc0ac81168683)) (q (w 0xd044d949d9885a 0x1c44ec847b08e6 0x1044073888300d6 0xcf41c287cb17fa) (w 0xfb4172812906fa 0x31424483d5080e 0xa740058705134a 0x26342358a008253))) (q (q (w 0x1724389433d8862 0x280a1a0c1a70542 0xcf41a08bc708d6 0x102c24786b90d82) (w 0x10c42278489070a 0x1ad406780508683 0x10440588431091e 0xf5400183f10682)) (q (w 0xe0419546b9934a 0x4a41f883410d72 0x2c382800307aa 0x68c5cf4129853a) (w 0x77433b87e9104e 0xc3419183250ca6 0xb943b585f70fda 0x2d120eec7cf09ca)))) (q (q (q (w 0x148c3f485750646 0x77451981a3173e 0x1fb43e785fb09ca 0x24bc3ec41dd8606) (w 0x7761ea840b03ba 0x14c412584a709f1 0x192426f83290fd2 0x69c5a7850b104e)) (q (w 0x123c21c829b0a0a 0x198432986b50cee 0x104405880eb00a2 0x122400183d503ba) (w 0x1f3c2fb87ed0f86 0xbc17281290ed6 0x7760058705134a 0x15fc14d86010c71))) (q (q (w 0x1fa433085fb0c92 0x2f7c5a280b10fb2 0xe041c587cb0822 0xf5401781dd070a) (w 0x1f0c4d284890006 0x2c38281290fda 0xcf449e87a083bb 0x10c43c2833506b6)) (q (w 0x1fb40ee83f1089e 0x2c00183d50252 0x7762728bfa8253 0x2192106c0db0419) (w 0x36c433429b81b6 0x5e06d8016853b 0x8200ec0db0039 0x36c3c4402181b6))))) (q (q (q (q (w 0xd0606d8a3e867b 0x253221cc0db16d9 0x36c44d44a781b6 0x6fc309812881b7) (w 0x122c2468b928d73 0xc017800b0d72 0x3ac4b784108d83 0x122c00183d50d82)) (q (w 0x2f7a360c00b0d72 0x1e1629c87138616 0x19840aa87e70685 0x205a3c4c02f0006) (w 0x3a4059841105ce 0x184c00183d50d82 0x2ce00586b90916 0x1f4c3ee85fb13a5))) (q (q (w 0x1732360c7e5131a 0x2fca359c6b30532 0x1ae436083d50166 0x2ffa059c00b0912) (w 0x1a8c5f084e30d66 0xfcc1fa845d11de 0x1c141ea86c10166 0x123430984890006)) (q (w 0x2ce35c800b0916 0xfc42618329104d 0x194c23081550cee 0xd0a271c00312be) (w 0xfd422e8bff0f0a 0x28cc49384e307e6 0x123424580b3034e 0x1c1400583d50d72)))) (q (q (q (w 0x26fc3f040b38006 0x1ace10c818889c7 0x1cec3998b9f0e4d 0x167235cc16d0e46) (w 0xc3420846c18afa 0x3bc36d478581d6 0x1f2e00b86f08f43 0x55415b8acb1791)) (q (w 0x117c271800b0006 0x4f61ea813d0166 0x289c359829f038d 0x194c32f84110cee) (w 0x17142478b49070a 0x115c30e861f0d6a 0x33c23682b700a2 0x1c1400583d50192))) (q (q (w 0x26fa028c13d0006 0x146471805108da 0xd640648be10f11 0x118426183f307e2) (w 0xc38283d502aa 0x2c245848d0fc2 0x2cc0df80510252 0x2ce2bf8a8280a3)) (q (w 0x15f43ec873917e9 0x1fb43e781a3034e 0x4a63f086a30daa 0x4f61ea889300a1) (w 0x224a35ac46d0c3d 0x118409e470587aa 0x205e3ea83f48fcf 0x28041c28381115d)))))) (q (q (q (q (q (w 0x144218846b0006 0x2e00587e7027a 0x1b8a09ec0210db5 0x1f9e00b8021003a) (w 0x2c432c2eb141d 0x99c5a4400b80a2 0x2ad2433caf100a3 0x226e0c8852b0bee)) (q (w 0x238e010801d0f95 0x249e0c6856109f5 0x123a4a6c0d10ed9 0x1b4219ac3350672) (w 0x256a4d2c0170042 0x2b9414e49d394d2 0x274c2ef829113b3 0x274e2f98607142e))) (q (q (w 0xdd42b78b0912b5 0x207431885df0316 0x181c0428291051a 0x25c0a54a038be6) (w 0x173c411409781e6 0x219e1ea88669047 0x1d4c50bcacb0d1d 0x226c50b8640947f)) (q (w 0x293617280c5147e 0x27144338a170ed5 0xd0c35188678ffe 0x122c24683590976) (w 0x2e641ea83f1138a 0x1a8c0aa8a3e956b 0xa8c5f5848b091a 0x28fe1ea83f1138a)))) (q (q (q (w 0xd0c351815510cd 0x271451f848b091a 0x1fa2433cbeb0016 0x130c50b8a4d076a) (w 0x1ffc1ea83f10016 0x122c24686a302aa 0xf541f882e7138a 0x28fe2e28278938b)) (q (w 0xfc24e2c9c51569 0x219e4e283d510ce 0x285c0a880731105 0x3ac329865f0cca) (w 0x4540358882938b 0x2c44e24a1782b6 0xbc00583850822 0x27163ff83d507e2))) (q (q (w 0x271450082b708ad 0x285a22bc00310ce 0xf541c2841101ce 0x9b411682c690cf) (w 0x17dc49a82930a02 0x1d4c3208191010a 0xb94062800b08ae 0x27163ff83d507e2)) (q (w 0xf541f883610625 0xf5417383f0942f 0x285c22b49c5938a 0x285e2938b3488af) (w 0x271400582a30ea5 0x7409e49c588ae 0xab4347413d802e 0x115c068876a949b))))) (q (q (q (q (w 0x115e1ea89c507e6 0x22124e2ca3f0c39 0x157427e4ab582aa 0x19144e94af18a56) (w 0x3243c287889613 0xf541f8848b091a 0x93c37b47898ffe 0x2cd63e084090d2e)) (q (w 0xa4a5b3c9d30f81 0x2d9c5b6c16f02d6 0x177c4bf4b678be6 0x2f1e2f98bb98526) (w 0x9142ad4bc98322 0x25b42ba859d0b46 0x19643a586c70bf6 0x184c191830d0616))) (q (q (w 0x18fc58c814a8d8f 0x18ba5f0c95b0bf6 0x2b9c14e8be10ad6 0x191c30385f302b6) (w 0x1b1c20880e717d7 0x1c1c00183d50ea2 0x1b1e173800b0e92 0x32436389d91259)) (q (w 0x1d1c3a486070c8e 0x122400587070eaa 0x189c28046c7805e 0x6440428bc9126a) (w 0x1f1a5e4c2a30be6 0x23ec07385fb125e 0x280c14e815b15ce 0x181c5e487b90c8e)))) (q (q (q (w 0x23ee2f982a316da 0x136408a83a31199 0x24bc185815b01ce 0x140429386270fb6) (w 0x21449a84ff177e 0x23ec3e287d10322 0x12241ea86c70546 0xfc417280c50be6)) (q (w 0xf543c4870507e6 0x17ec5aa46c788ae 0xfc4068865a8e0b 0x23361ea86c707e6) (w 0x1b1c3c4815b0ebd 0x176c29584f891f7 0x184c5f387690842 0x1ca210c5ef09ce))) (w 0x2c34b8883049e 0xe8c2a3816496ab 0x191c30384d90c5a 0x2cb))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(3,2150183032291505913033475779346436),(4,128108541542441),(5,5839167529),(6,9076798003793396162710),(7,1805979735667294212),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(26,62871669684270893737582734),(27,846777897163235461),(40,47834259169287),(43,1108005919353659542),(44,8191327264454791561351),(48,126457663250575),(52,7305658333200229924999),(65,77380661380312226971902128),(66,1031427680908943508),(75,122059683528839),(77,67102983830884593691656326),(79,7969952807730374058131),(89,9408924972660920434886),(90,3210102791484442050579),(92,70126147096801536703266948),(96,14161494171),(109,1040433780048076967),(114,116560313360519),(118,33854018603825024171868226),(144,9445881521099398504670),(148,41873197133630914443450250344580587559),(149,1157565308946219104),(157,17114521813),(158,1135026966690889852),(166,10133848102),(176,609136625549358436973200851078),(177,7674633757517434462344),(178,631425893596659105440829014129),(179,9445872500154369015956),(180,3557179428),(194,10773132750418941878276),(195,10773348923201055662084),(196,10773348927599370608644),(205,810742502202318980),(206,125355601207437),(207,1026919682362613892),(208,1026919682631049348),(214,1324114368224616454),(219,95668787273862),(220,504464188275015724),(221,13221568582),(222,126455515504774),(231,633901773564567414845756317716),(234,69823768117495883099472034),(235,90713736257586),(238,9003096605238333579460),(241,968375085693042824),(242,270245118056210477),(243,122060287959238),(251,990910679572062229),(253,26911522860),(257,454910295165706260),(259,3911173669916938412070),(261,55531042136100),(262,102266259734690),(265,414377900465774601),(279,138554573168781),(303,6789217039383924580437),(305,9076770979996205637767),(313,102266662445202),(315,3394583752918373408805),(318,454892702778335252),(326,846777897163456660),(331,51682885672982),(333,623995533130310267332200071364),(334,1139514621721690274),(361,80273342496835),(365,140754602934383),(366,887298196832829572),(367,896305396087570564),(368,950348591616016516),(369,124804368744580),(376,68726255427661),(378,11953940565911115702276),(383,116561924366468),(384,125358017388676),(393,8389492828),(394,12027736550504854511622),(399,117661570228358),(400,126457663250566),(406,8523368657784919343254),(410,192420978090061),(411,12685025312),(413,120960709206197),(414,1148541615004549255),(415,9445881507354093682848),(416,1026940575633998021),(417,15053020595190753755202),(419,923326993851793540),(421,24629821484),(422,932334193106534532),(424,56631157776423),(425,986377388634980484),(426,119860593524899),(439,1153060606586691772),(444,140204713058535),(477,9335178535351878426641),(495,15052948535398095282194),(499,9408839397120100843670),(508,604181540181999570305777287332),(510,990910679573102740),(514,9261364524272049627284),(516,815244451354149009),(523,14966907031),(525,999917878962077846),(528,626466878113509774362529234996),(538,441403896880578610),(539,14757823148216879308818),(540,1013429776952729733),(541,68726255476821),(547,68726725247029),(548,549710667369995814319500083332),(549,8389533713),(555,9297636446943092334677),(577,138553499295956),(579,6510329941),(595,981897982156251301),(598,9076770979996205965510),(611,14647106643978392584196),(625,16912310364),(634,604185167070210948325298184340),(638,1062977070777794724),(641,1071984270166614182),(647,53330340872209),(654,1071984270166769830),(656,125906229469331),(666,6510256181),(671,9335115478367811158180),(672,119989023840511190087385094),(673,6912925703),(674,262473817026211143489801232421),(683,13429734148748914294828),(684,9335137994716412084412),(685,13429788191944442740780),(690,9445872508950931742893),(691,633898146676441616215547707565),(694,73752924623204367514050724),(695,1080994217999302828),(696,1135039063399170220),(697,77078319244940828349309135),(700,201218144985190),(701,201218144985166),(702,201218077802574),(713,1080995317645164718),(714,1144046262788145326),(731,77380144848956864486310063),(734,77380661380308926557970608),(747,563009333223923780),(748,1130525566757953671),(770,1148557009375502556),(776,74357940935341590908985522),(793,1153060608667254972),(795,9408812373322977894598),(799,140754603065566),(800,1135032458745126981),(809,1751936540138848260),(810,53332018872340),(811,1769950938648330244),(812,1787965337157812228),(813,1026919676791791668),(814,26106216492),(815,1823994134176776196),(816,1842008532686258180),(817,7748447747163028619411),(820,972895727750643848),(821,68723033915428),(824,3318037),(825,3173137230899041058820),(826,9445746396616225054880),(828,3219749),(829,3252517),(831,3350821),(832,3911169134980357218310),(833,3252519),(834,30830043550556200395390980),(835,26374651948),(836,14352044320389790793794),(837,26575978540),(838,14499618272979467206722),(839,27112849452),(840,27448393772),(843,62128782958640),(845,3252549),(846,3318085),(849,14942340130748496445506),(850,68727664771117),(851,14610298737421724516418),(852,99515802632276),(853,15089828501747421822980),(854,2271892347914856037619194541916176),(855,3318097),(856,224308694573146),(857,10773389486384832880644),(858,68726725189692),(860,89617714692196),(861,3318111),(862,116561924366501),(863,77380587593332632860598448),(864,13503525628093758308430),(865,80273342496875),(867,6678198788476336005205),(868,9445881516150522306705),(871,1652857348336697348),(872,756685010740740136),(873,1026900988382969956),(876,954843394345042004),(877,1134987379439861884),(878,139647775719556),(879,1080944183911415920),(880,963850593599782998),(881,1035908187637710950),(882,1008886589873487968),(883,9194569796),(884,9445872477612233072813),(887,9335065929974743187652),(888,810728206269186100),(894,1148557009711014110),(898,1148555359436914863),(900,9445872495206566863053),(902,9445872508951535780027),(903,9445872508950864920789),(905,60480052453417),(906,8892371076208741654664),(908,15053034108739421585474),(910,8449455565305607004329),(912,1026939476591943827),(914,1148555906038276244),(916,3726679202636424126496),(917,37480722203630075017445425),(919,32040113307015624182480940),(920,631425893449098665299034153170),(922,66498890031610684440100996),(924,2515298598550835422096582739853378),(928,567041827846159126976353247292),(935,9445881522748464619742),(940,486444289657053225),(947,55531042127892),(952,454900949786730537),(954,262463237818372263475991855108),(956,262463237818372263477401255942),(957,1148557009039925461),(958,3557163040),(959,9003042551046480740485),(960,76171218997790647896055956),(961,959367887847833764),(962,5839142919),(963,77380144857964065217847501),(964,3911146645023256928341),(966,77380587633871627382128813),(968,633901773896676373164203933900),(970,633901773527669425848832401556),(976,1134990128218931324),(984,1148550412104376542),(991,68727664844845),(997,65894058146388948185825332),(1002,32039965697034236815646726),(1007,391858250309730311),(1009,1080924390957080656),(1011,1035947774888738918),(1015,56631157776466),(1016,56629546762262),(1017,56631157776406),(1018,1153061708313116883),(1019,76171329484600306176508052),(1020,51682885394454),(1021,77380587570808037050065044),(1022,9445881522748330311893),(1023,50583374045204),(1024,9408852906269715611798),(1025,140202229817554),(1026,10134519894),(1027,1013428675763421320),(1028,60480052568134),(1029,990910679573217461),(1030,633891797232858022052526456872),(1031,32040039506532928642973762),(1032,9408979022454189686972),(1033,1013428673481703560),(1034,9408979012007419617453),(1035,262471398990122488992511836166),(1036,3557064724),(1037,9076811512942943682710),(1038,9445881522748867313852),(1039,88255311515560969450618884),(1040,9408979022453115945148),(1041,1112492474403037332),(1042,3556843525),(1043,88255274414892394825711620),(1044,1148536666665304214),(1045,9445872508951536042172),(1046,139104663273524),(1047,139647976636468),(1048,1080945831702069300),(1049,3911115110478942584876),(1050,9002970478057333629075),(1051,972885833756622981),(1052,77078097838972647616594086),(1053,55529901023268),(1054,963872030854643752),(1055,9445872508950931939516),(1056,56631627382820),(1057,1044936279962443912),(1058,1153060607593250925),(1059,1148541610776248462),(1060,1013428677844189334),(1061,77380587521269540660576461),(1062,46733808001044),(1063,1148557008301629628),(1064,1153061707440652496),(1065,68727664771125),(1066,563012082607030332),(1067,10805018672),(1068,8302025743848535490655),(1069,1148553160883421395),(1070,45633759518740),(1071,68726255132717),(1072,62129655382033),(1073,454892702778163205),(1074,7181475925),(1075,68008866421726993684537423),(1076,636377652609971868687901425812),(1077,8389607516),(1078,4026966052),(1079,4612194984565687156772),(1080,9335097462319832735908),(1081,486444290798026772),(1082,68726255394893),(1083,5192923322692858044147204203774004),(1084,9003074085041039228997),(1085,604186074354943536038968729682),(1086,454892702644117542),(1087,62129655382057),(1088,55528894341140),(1089,47834460708872),(1090,62128917282848),(1091,9445818464106941382829),(1092,1148555905367113890),(1093,68723033899040),(1094,68727664943149),(1095,138553499295951),(1096,77380144857964063807209504),(1097,55531511914578),(1098,114905475416096),(1099,77380661434359820882550991),(1100,563017029805252677),(1101,72846230123373860933148820),(1102,62128917102600),(1103,53332488224785),(1104,68725651185684),(1105,77078097897519442973646995),(1106,62128917102660),(1107,563009333827764284),(1108,68725651431484),(1109,563000536661000252),(1110,122407539720160235898421252),(1111,55531042111558),(1112,9002839869819446468756),(1113,9335097462319832473764),(1114,515044718053547161498277707908),(1115,140204243271899),(1116,122602056810528),(1117,1153061709319946478),(1118,47833453740054),(1119,8560320698775009263749),(1120,563017031214735452),(1121,68725651243059),(1122,563000534983155732),(1123,8449599696438547349637),(1124,7674566190327676371077),(1125,98967322140813),(1126,8412192731405033857109),(1127,9076811516241478590614),(1128,563017031214342189),(1129,1148553160883421371),(1130,1153061708514468047),(1131,32988100558865),(1132,67626274054214),(1133,9445746397715198877729),(1134,9408974522152426143966),(1135,9002984003701568995476),(1136,59380406312996),(1137,981897982156111924),(1138,68725315903541),(1139,7674638247921580048417),(1140,60480052420678),(1141,495452589698629654),(1142,68725181653069),(1143,123314344747336099095494722),(1144,68725181661204),(1145,631419243840446821342454792354),(1146,9076811514592278274246),(1147,55531041751060),(1148,8389304373),(1149,48663175377124998681108532),(1150,51131317657633),(1151,60480052568102),(1152,68727664713788),(1153,73752887558569537844977832),(1154,846777897162416149),(1155,56631157776422),(1156,73752444818694071368548485),(1157,67627347927110),(1158,9445872513900344090685),(1159,77380144799411771631329440),(1160,77380144799408473029337248),(1161,563017031214735420),(1162,9076870067985174544455),(1163,563012082606833700),(1164,972878685320429701),(1165,62126970511368),(1166,62126970707985),(1167,633901771609009859601386586180),(1168,5192923329947630627136762545610900),(1169,56631627538470),(1170,131398552535110),(1171,73753367372096930460311721),(1172,109408319979558),(1173,604181237950603191448037507108),(1174,9445872513900143747260),(1175,56630687973398),(1176,972894631594852533),(1177,1022420481855627428),(1178,1022418282630906004),(1179,118211795779765),(1180,9408911461862038323366),(1181,9408852906269715513494),(1182,43985028849681),(1183,68727060865041),(1184,250090185208489718103633182726),(1185,138551150108844),(1186,8449437547608159715461),(1187,1153061709319823535),(1188,131951059410985),(1189,463926292795170823),(1190,139650057019413),(1191,9076870068535266418886),(1192,73752444949314401467441285),(1193,77380661402831873436385442),(1194,138553900974141),(1195,77380661380308377741394082),(1196,77380587570812985120686244),(1197,77380661402821424854696098),(1198,4026966036),(1199,22542538678277),(1200,9039976579837755703462),(1201,959359089606967336),(1202,1035926876180766772),(1203,14647138180723541983236),(1204,139653278244933),(1205,7859141737249454235781),(1206,9408979023553500029150),(1207,262470492369558261266127536146),(1208,604181237950603191448507293794),(1209,454896551270432809),(1210,563012082606710825),(1211,12683968544),(1212,62128917086216),(1213,56826302738913760392159300),(1214,2150190463256435275265539387310084),(1215,1153061709319946462),(1216,7674638256168252833801),(1217,60480052543529),(1218,140754603065439),(1219,60480052568105),(1220,626473226744986180251499757600),(1221,62126433837088),(1222,7584178217),(1223,56628204609558),(1224,53332018855968),(1225,62129655373895),(1226,73752924434039987816964244),(1227,53332421550148),(1228,140204713058519),(1229,140754602025055),(1230,1153061709319749847),(1231,9445872510600736112707),(1232,4501460462632102674469),(1233,224857241919541),(1234,8043708269822064246824),(1235,9445872510600199241915),(1236,108313439215748),(1237,3221594144),(1238,56631426072617),(1239,77380587633871627382005948),(1240,27490542338055),(1241,139652608147660),(1242,130299712094288),(1243,7584178256),(1244,508966137896763471),(1245,563012082741321813),(1246,14026326084),(1247,8389484636),(1248,4169455106350230503456),(1249,1148555359906676951),(1250,563000534983155748),(1251,307042983687519092713074475045),(1252,121510263562405),(1253,307042983687532610109160570929),(1254,90712461066248),(1255,4575296993366718685228),(1256,9408979023553701462238),(1257,5192928284428313593639802680656020),(1258,7181475876),(1259,1148557009375445207),(1260,633902378470253124223944269986),(1261,60480052543575),(1262,68725651152941),(1263,8486511172589284270176),(1264,56631425687559),(1265,59380540940324),(1266,56631426277455),(1267,138553432137852),(1268,77380661380308928101482672),(1269,59380540940356),(1270,55531578957860),(1271,60480052568151),(1272,454917444944371744),(1273,1153061708514517214),(1274,134702322122836),(1275,4132561623151150727212),(1276,1026940575633997924),(1277,139652406370436),(1278,53330877489160),(1279,26391030702085),(1280,32040076422541273222185026),(1281,42540468506031001307075497059574628500),(1282,981901280825409620),(1283,74357129229057801099329671),(1284,121502545084448),(1285,90716957876292),(1286,1148553160883421307),(1287,7181475908),(1288,623995532539951399431013286036),(1289,69823657410009289765077124),(1290,77078097884011393944436902),(1291,9003051565391419875492),(1292,8892262985418631422092),(1293,262463237449396846306686713860),(1294,9408979020803512697013),(1295,62129185644621),(1296,9445818460806795624557),(1297,310770916827136005),(1298,17614096576441723279861470218716069894),(1299,222108462751785),(1300,981902380337037398),(1301,1148553160883462366),(1302,9335151509363249086651),(1303,56631627472937),(1304,73752887684684622807072900),(1305,5838782483),(1306,563017029335531597),(1307,554661822953434477520529571988),(1308,891803995751981191),(1309,73752444949314401466892296),(1310,68725987065888),(1311,67623992074276),(1312,633902378211985201893505482950),(1313,1576312102623821902),(1314,122609976639572),(1315,52232104493064),(1316,563012082606932016),(1317,9408965512753544028359),(1318,222108462850101),(1319,53332622442513),(1320,1098981675520925859),(1321,9261364504478491115668),(1322,9076798001593969074199),(1323,74357461274957479163379847),(1324,6789217039383924539477),(1325,1080983771162443888),(1326,74357498236005667501834374),(1327,73752444949314404689027219),(1328,56628070391844),(1329,29140078370836),(1330,52292129844532700460974216),(1331,9445881522748665798861),(1332,9445881521099734130863),(1333,53331616104480),(1334,15089670863666976956420),(1335,32040039506532928844300354),(1336,130306356584580),(1337,47834460635158),(1338,68726255534157),(1339,1148550411231887568),(1340,463924644199129120),(1341,2990405),(1342,56628204453895),(1343,56631426162767),(1344,8560118012049813192837),(1345,9408911461862038323398),(1346,1148538315999994054),(1347,55528357437448),(1348,631423777164367615204283351078),(1349,68727664902197),(1350,131407076188294),(1351,131407277514886),(1352,1013430323420283030),(1353,92369111253032),(1354,122601385640006),(1355,9335065929974743072916),(1356,9445872513900143747292),(1357,563012082606833724),(1358,563012082606972988),(1359,55531042029576),(1360,135255031472338),(1361,8892375604549394137252),(1362,563012082606833717),(1363,62128917299232),(1364,7969822201690503389317),(1365,118759605018759),(1366,62129319985231),(1367,56630687957060),(1368,108308808261712),(1369,972878685320413319),(1370,7584096348),(1371,9003002020299101733012),(1372,7859159753297432559764),(1373,73753367372096930460377261),(1374,9003074085041173471396),(1375,50781046356990708696547462),(1376,9003002018649834405957),(1377,55531914567716),(1378,8191336255710456594574),(1379,454917444138770437),(1380,436899747497435168),(1381,68725651120160),(1382,52232909922324),(1383,14315123789751604518916),(1384,5704687666),(1385,75566940623003906559590578),(1386,9003002018649834406021),(1387,68725986992195),(1388,696373),(1389,7969961814929628725395),(1390,67076786634805),(1391,604186074354943536044875022504),(1392,1153045214564942040),(1393,6510329948),(1394,1153061708514443439),(1395,9445881505701805949078),(1396,140754603065569),(1397,140754603065551),(1398,140754603090127),(1399,1013430876733325493),(1400,9335137994714465509540),(1401,8389042196),(1402,563003285440069692),(1403,959366236768223379),(1404,170161456337575601869779096912309474443270),(1405,67707742059747068282585236),(1406,3557179412),(1407,434196),(1408,418881499220639797),(1409,53332488618001),(1410,3911007005392295215108),(1411,9335065929974743187604),(1412,631425893485965109306351435924),(1413,224308694573151),(1414,9076770979996205965462),(1415,6510313489),(1416,828755250236260497),(1417,8389402641),(1418,9002984002601856114836),(1419,563000534513369133),(1420,131957436235919),(1421,1148550411634647238),(1422,8302007727800557535380),(1423,9076798002144061571207),(1424,999917878962151559),(1425,1220661),(1426,5152341178370962201361577613508743),(1427,76473561187228334476247204),(1428,32038969388186329000591364),(1429,567041827846159105529970335794),(1430,81917643235378),(1431,999887088273989767),(1432,122055858200711),(1433,4026925073),(1434,4868332956724129764790693509455951),(1435,1080943081916432416),(1436,9408852908469007302810),(1437,140754602827983),(1438,10000244789),(1439,7584202769),(1440,1135039063399170237),(1441,9076798003793396162695),(1442,62129789599785),(1443,1062977070777794597),(1444,47834259144711),(1445,6509994032),(1446,9261373532570748764310),(1447,9445881505696973373481),(1448,279806488991802959400651997228),(1449,8389402718),(1450,653666496402358132327864909828),(1451,77078097870495646521802902),(1452,77078245480485820719317014),(1453,8892344050210917433480),(1454,1139534415213011125),(1455,9002961468658854166676),(1456,123155436830816),(1457,563003286044188752),(1458,69823657410009289765052548),(1459,42540468506031607024363901385001795680),(1460,1040455223477985427),(1461,68725986557969),(1462,1098979476296196244),(1463,1022438075987951764),(1464,53332622811168),(1465,8412679160296561352741),(1466,1134986279256858705),(1467,2028404386586195586886435954900998),(1468,62129789739056),(1469,1008926177124515936),(1470,262470492037476332790507159556),(1471,1819512527600820256),(1472,56631627538473),(1473,60480052051990),(1474,51682885648463),(1475,12685050031),(1476,55528894382125),(1477,8560329705974398263431),(1478,119687567288493311217205314),(1479,9999654962),(1480,8744770122914773704864),(1481,2150158272886700103058918511525892),(1482,68726725247027),(1483,8117526774614708363397),(1484,6510313552),(1485,14832771169),(1486,596742716017293198644078510214),(1487,1148550411634647206),(1488,9076870068535266394247),(1489,13429788191944442880044),(1490,3020234784),(1491,609138438938087858917432672390),(1492,4990062091780815740251608989368454),(1493,56628070391816),(1494,309519165997616821111408394306),(1495,1153061709118554343),(1496,11073396786),(1497,1144053410419032268),(1498,9999712309),(1499,51682885648403),(1500,5192928284428424274104244937982100),(1501,972878685320413331),(1502,68723033800724),(1503,76473007717346079250292900),(1504,46732801286149),(1505,1108007568621101266),(1506,7584096350),(1507,633902378470167534939766292628),(1509,9335065929974877429893),(1510,68726725271643),(1511,8707908163813708046500),(1512,47834259308563),(1513,9335097462319832662180),(1514,6510051376),(1515,11879063612),(1516,37782842978067640652152893),(1517,56631157776425),(1518,47833319546887),(1519,60480052314153),(1520,5192928280498603487438076441264278),(1521,19663765548),(1522,68726725238869),(1524,9261364533069216522436),(1525,5172640919135053159621131588878486),(1526,508967236401504301),(1527,436895898468458528),(1528,53331683287072),(1531,6375989316),(1532,119989097627484737488863255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104449783230d81 0x2f265738be08d83 0x151c2b586c101ce 0x83c4ad4be78b2e) (w 0x1b044b2855b0bf6 0x25b2360c70b0822 0x176c26f8763124a 0x89427e8bbf0a4e)) (q (w 0x1b04073840b17c2 0x2d545f3881d170e 0x197c33286c50daa 0xb9430983d50ca6) (w 0x191c005873d09ce 0x17bc38581650b2e 0x1e1417381658912 0x1d7c06488fb0842))) (q (q (w 0xc22b800b0e7a 0xfcc1f8802f05ca 0x23343c483d50d8e 0x25341ea83f301a2) (w 0x102e36383d507e6 0x108632289d91439 0x1d1a22bc4610815 0x16bc27e46c1946e)) (q (w 0x192429584d903ea 0x1bdc59886e48b5f 0x2cd412780d701ba 0x1f0453980e70d2e) (w 0x1d1c38f87c30842 0x1b1e1c284890016 0x2f223c4cae70539 0x1d4c2108647102a)))) (q (q (q (w 0xa8c43348158e0e 0xe1420880e7102a 0x219e005848907aa 0x199c5aa85af0fd1) (w 0x190417681910cae 0x3a407586db00f2 0x104407388150546 0x35c0058489070a)) (q (w 0x3141fa82e501ba 0x1cca2d7c3d510ce 0x7ac2d6823d0b42 0x1e242a3816d1086) (w 0x136426b828b021a 0x17cc323862d0c62 0xa8c43385af0c0e 0x56c20880e7102a))) (q (q (w 0xe141c0838b0d8e 0xf54236846b1402 0x10c422784890016 0x168600184570816) (w 0x17dc2d6c191142d 0x1b1e236840a8b5f 0x168420584610ebd 0x20562188a008f13)) (q (w 0x59443b486788d6 0xbac32d82ed01d2 0xe145fb841105ca 0x1e143ab846b10ce) (w 0x1dac323815b096a 0x1e24205844f0d8e 0x8320b2c3d50b42 0x61a2d0c25504b6))))) (q (q (q (q (w 0x1ac433b85cd09d2 0xae405a86610ca6 0x9ec1fa8031025a 0xc068846d1032) (w 0xf540b2805104ce 0x2d620584310016 0x11ac22b87931029 0x1faa096c0b50816)) (q (w 0x6443328af116aa 0xb9401589690ca6 0x3a4075888317ee 0xf5409683850822) (w 0x1fb43c9800b0eaa 0x1db2096c0b50d8e 0x2d605a812d15b2 0x31425f814f15f5))) (q (q (w 0x12d420383ed0ffe 0x16ea096c29701ce 0xb0414e85a10b0e 0x158c316862f06d2) (w 0x121a0b2c5f30c0e 0x180c51242b9816a 0xadc30f861d06c2 0xc1f983f10162)) (q (w 0xa5c1ea840d00a6 0x1be429080228817 0x115e03c807f00fa 0x2dea205c46d0815) (w 0x594274c4a90962 0x1c7c09587c116ce 0x93c4d5868a82cb 0x19640a786f702ca)))) (q (q (q (w 0x31401786c10812 0x3a407583f307e2 0x1f0c151829701ce 0xf5420383ed0e8e) (w 0x13fa332c0030016 0x15745f546b18a4e 0xa7440e88930e92 0x191c251815b15ce)) (q (w 0x1b0638387530be6 0x1b1e32386490fd1 0xc2c49a86b10fb1 0xb9432085f70322) (w 0x280c1618bc88d63 0x2db432384a302b6 0x128c4e982a30be6 0x1ac42f9864716da))) (q (q (w 0x103406286c10546 0xa5c07383f307e2 0x102c00583d50cca 0x1032332c0b50572) (w 0x15ac28084e512ca 0xb9432d818d0bde 0x2c39e83d507e2 0x25942fd895b0ed6)) (q (w 0x1034251815b15ce 0x1dac323829701ce 0xf54332870b0ebe 0xae605a82b90816) (w 0xf54182896f102d 0x3a4075840d08b2 0xf5400182b9052e 0x4ac54c42b9816a)))))) (q (q (q (q (q (w 0xae2205c6070f82 0xabc580465b81a2 0x19961ea83f507e6 0x1992358c01d1349) (w 0x4b215cc2b90cb6 0x25043e8412d88be 0x1f403c86dd0a42 0x1034029815b022a)) (q (w 0xa5c3e280e70162 0x1e4c05a83d5025a 0x2c15c87550546 0x16b44b4412d818a) (w 0x1fb42f983f105ca 0x1d5418587db025a 0x2d41ea840d0016 0x103418287d50572))) (q (q (w 0x2d41ea829701d6 0x1f6a096c2b90f26 0xb9418589690b5e 0x2d41ea83f5081a) (w 0x4b400582b90eaa 0xa5e15c894d025b 0x23940b98bd30fd9 0x1f6c29384e51032)) (q (w 0xfd4172830b12d2 0x4b43b6840d052e 0xf5405a82b90eaa 0x6b451940b58016) (w 0x6bc03c81ea825b 0xb541768b92835b 0xae610c8278852f 0xb5606580d31609)))) (q (q (q (w 0x14ac2ae85ef17d1 0xd6c19545ad9532 0xbac2d787c88cb7 0x14ec29c89db0fa6) (w 0xb9400580b50e9a 0x1f2406289948b5f 0x1f22332ca0f07ea 0x16bc50786650bee)) (q (w 0x14ec29e85cd04ca 0x1d941ea800b0e9a 0x1d343b282a3016a 0x2b72005c0b50016) (w 0x2c29d83d50a7a 0x56c08c400b816a 0x5860b0851e816b 0x146a1eac18d1165))) (q (q (w 0x49454845af8b06 0x1b0625187b08ccb 0x13ea3c4c64b1531 0x8323d8c55d0a56) (w 0xa7438e89331166 0x1c760f881f50462 0x1f5603c80f3100d 0x1b6a3ffc0790db9)) (q (w 0x1c7240ac07d00f2 0x29c238ec1911086 0x205e27f84fb0086 0x210e2ed85df0526) (w 0xa34136818b0419 0x153c5d648678522 0x220e07786f090ef 0x22ce2d283830b3d))))) (q (q (q (q (w 0xb8a466c5910c85 0x1c743d8807d00f2 0x23960c885210a56 0x23ee2c585fb12d9) (w 0x2496239847b11c5 0xc7a3d0c0f30f41 0x2c6432149418b16 0x176c27f494d8296)) (q (w 0x3bc36e496f8b9e 0x234c106499581e6 0x26ae11881bc934b 0x13724e9c1a30541) (w 0x6ac58249d9878a 0x964129820c8357 0x280e5f1818684b3 0x1cca33cc6790ccd))) (q (q (w 0x24f23d8c16b0f62 0x5ec2774a0f876e 0xe6c4bf4a1789c2 0x238a50ec6070c76) (w 0x89c0544a25887a 0x29c62a38878946f 0x2c9a539c0630a3d 0x163428d4a918bde)) (q (w 0x2bc622781ce95bb 0x17ec10680db15b9 0x15fc2c089b281b7 0x2b7c11284fa95bb) (w 0x1724134897c95f7 0x2af62928abc92fb 0x1f9a2c9c5931175 0xdac3c84b018952)))) (q (q (q (w 0x164e50e85929633 0x20ca58ccb190c59 0x5d413c4b278aee 0x2cd603681ca9663) (w 0x26404a8239174d 0x26601f89a8812b 0x2f2a11cc4a507cd 0x191c44b43e7884a)) (q (w 0x1b2632486c8912f 0x2a0235fc64b0d7d 0x5c43d849a98546 0x273e10a89ce8f63) (w 0x219a472c2a311c9 0x12740ea486794a2 0x210e2e7884283ab 0x2c9a43bc53710ed))) (q (q (w 0x8d404a4a818a72 0x4b6002812c812b 0x1ec2094c78f0251 0x17bc47242358bde) (w 0x75621481d48f63 0x2df2472c38f0a31 0x128c2104b2780de 0x26be4d7881c96ab)) (q (w 0x23321a5c34b0af9 0x1ec08b48cd8962 0xcf401087ca96cf 0x219a19ec49f092a) (w 0xd9c17f47cb853a 0x11cc24b84d690cf 0x2af41128ade9727 0x49c2264ba789ca))))))) (q (q (q (q (q (q (w 0x8f444a85be824f 0x17cc3e54bad85a2 0xa744d3820c8f97 0x15fc49c49a78be6) (w 0x24e60b681710e76 0x1a3a441c0f31105 0x125452d4bbf8d3a 0x9fc0c187749797)) (q (w 0x1c2452d48819102 0x2e4e5c984dd0cea 0x15625e9c6090f21 0x2f86292855d174e) (w 0x1ac25f3c3c109a9 0xff25f4c47508fa 0x1e343fe4beb8082 0x1d423c6c5f10c0e))) (q (q (w 0x92c3be4bf3954e 0x192c32287c497eb 0x2ff6049814a97f7 0x11ec5024bff8942) (w 0xbdc2804c0188e6 0x1692601c5f10ad2 0x238a602c2190422 0x22fa603c4b10952)) (q (w 0x1a3a604c4e50326 0xebc1b24c0b8566 0x20ea1b2c54b05d2 0x20ee0c1886305de) (w 0x259c1ed8a1f0d4d 0x128c4bf4c0d881e 0x2812607c5fb0c8e 0x1542094c118782)))) (q (q (q (w 0x732609c0eb0542 0x8416e4c158492 0xbf417b8355003a 0x841708402982f) (w 0xd5400e80170682 0x5ec0ba80068683 0x224615588909833 0x306260dc3e3182d)) (q (w 0x8ea60cc00304ce 0xb12129c2530122 0xec05342c5854e 0x76c28c4c1d807e) (w 0xf6c20741db8a46 0x2ede1ee8bb6983f 0x2d2a610c5cb04f1 0x11944194b4b8496))) (q (q (w 0x130c108848d0916 0x55413c8aa705a2 0x308e1da8267055e 0x13742a383a310fd) (w 0xe7426a4c258c5a 0xbf421c83411192 0xf8c1fe82f9007e 0x1baa1cec42b07fe)) (q (w 0x1d42464c24b049e 0x57c3be88c91292 0x37c3724c27829e 0x7a40b04c2981b2) (w 0xb840b6815b022e 0x30ae2f385dd080e 0x30b6215807d1025 0x30b461580791025))))) (q (q (q (q (w 0x2c8c2158b0707ca 0x2c8c05a4c2b854a 0x30ae3b6842b1856 0x47c1c981db0549) (w 0xd9c36e803b002e 0x1044244830309aa 0x39c23c815b081e 0x179c1e985dd152e)) (q (w 0x2c8c58383e307ca 0xe4c00e41db8856 0x56c26a4c2d86ce 0x30b42078489185f) (w 0x76c03280630a46 0x17741e985e707c6 0x11e45918b07152e 0x1db461580e70856))) (q (q (w 0x26c607589b083b7 0x1bba0edc1db0f89 0x841aa82e105ba 0x1c3c1e2801d002e) (w 0x10ac23c84dd0cea 0x30b60ad8c2b8c96 0x9fa470c8e112e5 0x7de0bd877103ee)) (q (w 0x30c606380cd0cbd 0x2932619c3010ddd 0x17bc55e4a4d9862 0x30d613389729863) (w 0x263a61bc2af12e5 0x14945d34c3984ce 0xf0c2dd4ba78aba 0x171c4954c3b8e06)))) (q (q (q (w 0xfe4280492b87a6 0xd541f185ec87f3 0x25ca61ec16f02e2 0x24361338a17121a) (w 0x2a642d68609182d 0x1e441b883fc8b5b 0x285e30385f10ffa 0x73a61fc5e307f5)) (q (w 0x73e2f88403018a 0x30aa620c4950241 0x1c43818c4382be 0xc2c0e782e5065e) (w 0x18143b687550fb6 0x2a642f185f117c2 0xde43dd4be188f2 0x31163a387b91702))) (q (q (w 0x13c2623c4b115c9 0x2bba624c17d05de 0x312e23c8a990bc6 0x27ba626c3db0fdd) (w 0xf8c4b84c4f8aea 0x2bb43dd8b7b09c2 0x299c2f88b2306f2 0x1ee43af87fd0a8e)) (q (w 0x384151816492e3 0x1f124b8c59712e2 0x25c423a8b7b15da 0x2dea4b8c7c514ce) (w 0x16b4628c47508fa 0x16842db820c98a7 0x15742f0860b07aa 0x158c1a045b78a56)))))) (q (q (q (q (q (w 0x182e38785f10ff6 0x182a387c2c50899 0x182e23c842b01c2 0x2a5c2f5896b0601) (w 0x10ac57780e10546 0x2b5461947fb88f2 0x16b2619c4790be2 0x171c4ed45ad8b6e)) (q (w 0x15d457545b78fde 0x10ac0708a1695d7 0xb843774a1788f2 0x2ce457782c498ab) (w 0x17c423c882107c6 0x10ac59d84d2858b 0xc6c2914b39893e 0x21420dac58f036a))) (q (q (w 0xc6e3038b190856 0x296a2c7c4790be2 0x11e43c682c51672 0x315e2ee840290a3) (w 0x1c24619c5e31865 0x2c6623c85f11632 0x164a62cc35505c1 0x11e42f88821170e)) (q (w 0x23ee24f88fa8b27 0x81a2b2c565134d 0x158c5024207834e 0x315c45d45638c66) (w 0x151c31584ed05ca 0x2cec5f449a78be2 0x3144d387fd0b6a 0x2fa24d3c2ab12ba)))) (q (q (q (w 0x269c3188c5795da 0x138448689ef0aea 0x241a486c6070be2 0xc2c0d38bdf1336) (w 0x14bc4868749134f 0x12a44fc490d8a0a 0x1d2a62ec4b118b7 0x30dc3584c5f986e)) (q (w 0x317c09084b10952 0x48261bca670c0e 0x99c61b87c718ba 0x197a61bca670c0e) (w 0x9a40178a270fbe 0x25cc3b8827f0b96 0x30da3b8c17b13aa 0x122c62647df921a))) (q (q (w 0x27c42bd86cd0d1a 0x1d344f7815514f2 0x165c5c084e10006 0x2c062588b00921b) (w 0x108423a8aed0fcd 0x299c39387631602 0x243461bc3791603 0x11d42548420921b)) (q (w 0x1c8c3b08aed13f2 0x1f7c6228a67121a 0x5ec4ea82068fbf 0xbbc0378032921b) (w 0x302c5bf403382fa 0x1154622c6a313ab 0x130425f8b71074a 0xeb45f84c4d82aa))))) (q (q (q (q (w 0x12342458c4517e3 0x1d543f28155189a 0x3052626c7df0006 0x1cac0e64c1580e2) (w 0x5f403784f30666 0x1a8c1748bdd0cbe 0x1f7c62687c48e57 0xaac2a388e08fbf)) (q (w 0x5ec2f886310ffa 0x28bc2bd48e18c0e 0x23fa626c6cd130e 0x286a47fc9e30382) (w 0x316c2104c5d92be 0xd262dc72315da 0x3082054c0a90456 0x308648387ef0386))) (q (q (w 0x564049823d0155 0x1ac61084bb05a2 0xcac19787030746 0x30863ed830b141e) (w 0xb441d1823d0b75 0x30844064c5f8982 0x2e9c0e782e5182e 0x17c4005861304ea)) (q (w 0x178c30284e70b2e 0x20ac1558a990c12 0x25641458402839f 0x92461d428b8be2) (w 0x305c2c482d1047a 0x1cec2b281550516 0x165c309880d0eda 0x178c302855d09ce)))) (q (q (q (w 0x20ac1558a990c12 0x1d520e7c00b039e 0x1c4c3f3428b98ae 0x1c0c0ac80a88e27) (w 0x15d43898585073e 0x8f412483a30b76 0x55415582d10986 0x15742f88ba70516)) (q (w 0x113c13a847d08ea 0x28dc280428b839e 0x83461082e502b2 0x16ec04985810b12) (w 0x8f412483a30e06 0x55415782d10986 0x17843aa873b1366 0xa2c496870d103a))) (q (q (w 0x11f423a855d0be2 0x20a145c1cf089e 0x238c2c282d1047a 0x20e155855d0eda) (w 0xa742c3898518bd 0xaac2ae89b306aa 0x161439d829c8e27 0x22542dd47e78b12)) (q (w 0x1f9c406c2d1047a 0x113c2ae80830e26 0xa2c155847d08ea 0xeb44194083839e) (w 0x12fc261848b0e27 0x1e4c3f2880d0566 0xdf40cb820d0b12 0x1cec4d9876d07f2)))))))) (q (q (q (q (q (q (q (w 0x1c3440e85e10bca 0x17c40aa8083125a 0x11f423a844f0aba 0x20e3ef828b039e) (w 0x165c2058aed18a1 0x20c3e280830fbe 0x73e2c8863e8107 0x1e2c3e687710ed1)) (q (w 0xd5c419428b8496 0x123424583f98f22 0x1d545f982450c0e 0xa2c39f874d0ea2) (w 0x2d42205c2d10be2 0x1cfc3a68751048a 0x2edc1d2872a8b23 0x1f743c5861316fe))) (q (q (w 0x1154168824b0f9a 0x12fc2608b710b22 0x164604182ab05a2 0x1d54122860707f1) (w 0xfe639f874d0ea2 0x151c2ba88ff0fad 0xa743fe863f128e 0x92c39987cd0fd6)) (q (w 0x1224246848b07f2 0x17c4168840b0b22 0xfe60aa82ab0106 0x914205c3b11065) (w 0x164639f874d0ea2 0x296c0e7c1cf0539 0x92c14587330fd6 0x1224246848b0b22)))) (q (q (q (w 0xaac16884bf0986 0x113c23a847d02aa 0x102a145c08307f2 0x12fc26183f98916) (w 0x15bc1be820f02aa 0x18c41ba844f17d2 0x1cfc2f88607103a 0x102e3aa87510e9a)) (q (w 0x18f45c085fb0fad 0x18c422784bf0912 0x17c43e687eb0c0e 0x1a8c605456f8816) (w 0x181c3c984550e1b 0x2dc422783a90c62 0x26342f884bf0982 0x3112395c24b05a2))) (q (q (w 0x181c43f87930762 0x17c431986310a8e 0x267c4194771931a 0x123424583b10be2) (w 0x113c26182b3131a 0x1cac246848b0ee2 0x102c2b7824b05a2 0xa2e041828b02aa)) (q (w 0xb5e16b82d90819 0xd21d8c21f04c1 0x170c3f7403582b2 0x17c461f86308817) (w 0x1cae528870a8adf 0x11541d286a316fd 0xaac25f84c116e2 0x20c3a887dd0f16))))) (q (q (q (q (w 0x39c0ac8bc88ee3 0x69c1688b831292 0x18fc2fd85750fae 0x1d44399878d0c7a) (w 0x33460c47df8c0e 0x2bfc13c87e7818e 0x22563ee880d84ce 0x296c44a81cf0ed1)) (q (w 0x12243ef847508fa 0x1d4439982ab0ee2 0x1dc60aa80830fd6 0x130c22789b50ff9) (w 0x122c31f85910aea 0xb445538489091a 0x1dc415580830eaa 0x5543b882ab1316))) (q (q (w 0x252404980348b23 0xacc3894035847a 0x1f743c5803505a2 0x122c1d1837d02aa) (w 0x15ac3a884c3097e 0x15a423a8a5b089e 0x181c3188155103a 0xa2c2c885f10fd6)) (q (w 0x113c55a40358106 0x17c43aa86070c62 0x167c4cd84be8e27 0x20743188547089e) (w 0x17c449047718c0e 0x130c24683f88fbf 0x20bc3ef844f097e 0x2c5a582b30eda)))) (q (q (q (w 0x17c41258771131a 0x1c4c0aa898b0006 0xd601a85910516 0x1774145c0e10805) (w 0x151c2cf85751176 0x1e443fe875f06e2 0x1ee430385f111c2 0x277a1fcc7c10496)) (q (w 0x314450e85fb15d6 0xd43a387b907f2 0x306413c43f98106 0x1ef4406875e8b23) (w 0x26427f47138556 0x5cc26f83a3014e 0x71c285887f00d6 0x14c418581a71756))) (q (q (w 0xa7404889470f76 0x17c40a886f70e26 0x92c4bb814f0e3e 0x1e3404187470f82) (w 0x1f141fc87fd0a8e 0x2cec05443f9806a 0x12c40e78b870762 0x31440a886f70126)) (q (w 0x25dc0a783f908fa 0x1d1c38f87c50496 0x2a604180350f82 0x1d1c1258aeb0b3d) (w 0x20742a380830f82 0x1f14303863118a2 0xd601a80a90be2 0x20e16882450d1d)))))) (q (q (q (q (q (w 0x73e35180a99816 0x2a9c5f8848d0916 0x5543a6873f0763 0x1d5432283f98ea2) (w 0x452389c4b5006a 0x2edc355477180ea 0x1fe460946ab85ae 0x2edc16b86610d56)) (q (w 0x15dc18888088d57 0x4dc09c80328fbf 0x55425f8b7f0d56 0x1a8c1a187e50067) (w 0x55425f845516e2 0x13041d287e50006 0x12d401a864502aa 0x1a8c01947f98e26))) (q (q (w 0xc25f84550686 0xe940aa8b710fba 0x55426087130ff2 0x26341d4870c8067) (w 0x130422a80331316 0x1c4c0aa8b71097e 0x26343ee40338006 0x1c362328c448753)) (q (w 0x1fe63f281550006 0xc3f281551889 0x19143fc84c3075a 0x122c24684b5006a) (w 0x1fe638981550066 0x554001870d0985 0xeb4351470d8752 0xea4001815513aa)))) (q (q (q (w 0x123438987f90e1a 0x2622019c0330916 0x1f42386c98b0556 0xcc25a80350c8a) (w 0x17c40aa870c8ff3 0x12d401a864f0c0e 0x1c4c01987cd0496 0x1bc17a40338ff2)) (q (w 0x1c4e1da889d0656 0x1c4c2bec30b0af9 0x1a2434686990d9a 0xc1da87390a72) (w 0x13f427285308e27 0xb942a381730a02 0x1c449e85a5039a 0x2b0419747f9849a))) (q (q (w 0x1ff63f7830b07a6 0x1d44404c7dd1889 0xc0198605101b 0x12fc22a8aa717e2) (w 0x1d5240ec4c1074a 0x22563f286a313aa 0x130422a83a5103a 0x20765f88003097e)) (q (w 0xfe6019860507f1 0x18141fc87131011 0xcc273800b0c26 0x122c2468bf10006) (w 0x12342458895103a 0xce5f88003103a 0x225400186451019 0x12fc1da83a50916))))) (q (q (q (q (w 0x2fc4019844f0986 0xce00184b5006a 0xfe62458455097d 0xca093c3e3024d) (w 0x14e4076403382aa 0x1fbc2e383db13b6 0x4d609a88fc8e27 0x1df2404c0cd1075)) (q (w 0xd0c34a81f904a2 0x2dc45db86ab0cb2 0x304c26083b7074a 0x7e625f845504ce) (w 0x7e434ac0cd15fd 0xc01981bf03f3 0x5640b146ab8b2e 0x1c0c2b2807f101b))) (q (q (w 0x1aac61b876d0e76 0xcc1d283b70e26 0xe8c5b885970006 0x1aae25f844f0982) (w 0x20bc389c2a30f95 0x5640b181f90eda 0x2c1db870300fe 0xe8c0018033037e)) (q (w 0x19142cb873b0982 0x1c4a355c1550d56 0x207639987691062 0x1fc0ac816303f2) (w 0x2c55383b70dfe 0x1aac0018033037e 0x30320fcc4c10746 0x5540fc46ab860a)))) (q (q (q (w 0x131e07484c683f3 0x25fc1a085dd0e1d 0xaac4ae80c515da 0x191453388110f1a) (w 0x1c3e13a85f10c0e 0x2e24408cbf11065 0x1c3c3f287d11077 0x99c245848d0912)) (q (w 0x1f4a387c00303f2 0x27e444ac53913de 0x181c322812115da 0x9e410888330fca) (w 0x130c1d6877d055e 0x1c3c227847508fa 0x122c24684890006 0xa82387c26703f2))) (q (q (w 0x123441d489d8d02 0x1f3245dc2670916 0x7e400188bb1846 0x14e43f148bb8e1e) (w 0x1c3c45d87e38a6e 0x1f343ee883a9177 0x123400188bb076a 0x1c3c13381f90916)) (q (w 0x1c4e07087128e1f 0x2c044f78c5b0ec1 0x181c090863f0aea 0x27ba41dc64514ce) (w 0x1d8244ac89501da 0x2c0444a87230e26 0x113c26183ad15ca 0x181c32281211076))))))) (q (q (q (q (q (q (w 0x1c0a389c5970006 0x1f6c121871500fe 0x15ec16889ef0d1e 0x1a3435186cd1816) (w 0x1cec15187cb17e2 0x1f943b6882f0fa2 0xcc00585970e26 0x122c24684890006)) (q (w 0x73a389c70f03f2 0x2fc444a471597e2 0x2c40e87050fae 0x1c5241dc6070006) (w 0x122c24688bb8006 0x122441d83b5136e 0x1234245870f0e26 0x1f32387c03303f2))) (q (q (w 0xc38787c90e2a 0x1c4c0fc848b091a 0x1f9438a87ea8e1f 0xc389870f0e2b) (w 0x1c3e0fc848b091a 0x24b422782ab1759 0x181c30286450e27 0x794408483b8aba)) (q (w 0x796133877d055e 0xcc295883b0fca 0x7e4245848d0006 0xac17a48118e1e) (w 0x15f4470c3310656 0x1a3434d86cd0e72 0xed4245848d171a 0x7963ee81e48afb)))) (q (q (q (w 0xd2a39cc48b091a 0x169419582450616 0x15f41b1835f0b3a 0x130c39c89b7091a) (w 0xed40f2457d89ce 0xc00586130afa 0x1c3c408848b091a 0x20ec3b641e583f2)) (q (w 0x21a22bec52b0f62 0x1c145dc87d71562 0x20c440e81910546 0x181c2f8800b0ed2) (w 0x1ce44db88ba8e73 0x122438781e50afa 0xcc0fc848d0916 0x1bfc22b880c8e73))) (q (q (w 0xed41db8769103a 0x1ce438a44578746 0x139c0f2857d08ae 0xc019800b0e1e) (w 0xce0fc848b091a 0x796470869b1719 0x199c32b83dd17a1 0xcac198802b00e6)) (q (w 0x7e6001830b0a86 0x1b72019c1550065 0x1c4c3024457811a 0x13e22bec6070aba) (w 0x5a21b5c36b06ce 0x81c3af416984ce 0x1ef43dd87470f72 0xd2387c033185a))))) (q (q (q (q (w 0x2242389c03317f6 0xefc2c48167029e 0x192c30580e11856 0x192c2b2870f0e26) (w 0x1596387871308f2 0x1c1c3918b810e4d 0x2f822b2c52f0aca 0x312c38985650c96)) (q (w 0x15962b287130c96 0x28cc0e3806f1831 0x1ee2305c1a71756 0x305a387c7bb1702) (w 0x12240a5842f0126 0x13fc0ac848f01ce 0x1bdc35b82a10fde 0x17242e384df02e6))) (q (q (w 0x15dc038806f0cb2 0x150c519850b038e 0x1ddc0d38bdf1756 0xcc2f8824b0616) (w 0x1eec3a387c10e1e 0x1ade2b285310066 0x11e42f8831b0ea9 0x275218dc6b70aca)) (q (w 0xf744f0806f0cbe 0x1fbc3f987fd0b8e 0x1374269814f0912 0x11e42f8842b1632) (w 0x159418d80030752 0x10ac3ca431b8d6e 0xb1435844d381c2 0x1dec3c685691672)))) (q (q (q (w 0x2142387c75508f2 0x2e4a38ac77b0ad2 0x1ce6215847902b6 0x30943c6c2ab10ad) (w 0x1ec612586071042 0x137461287091765 0x19d623c85f10cea 0x1ec4215876d184e)) (q (w 0x11e42f8842b0e72 0x159435b831b0e1e 0x1c5638a87ea8e13 0x1ec415588570ce9) (w 0x17c4070842b02ce 0x1c3c38a824b08f2 0x1adc2b2831b0e12 0x1d545c087d082cf))) (q (q (w 0xc6e35b81670c8e 0xe8c0af88590fdd 0x276c5a287030b8e 0x179c3774675967e) (w 0xcac2a382e509f2 0x2c9a377c5f110fe 0x171c1ed83dd13c2 0x12243f787f30ffa)) (q (w 0xee4381815f09aa 0x15dc37783a3075e 0x11e42f8842b0cea 0xc1d487eb0616) (w 0x2e606f80b88ceb 0xc6c32386750ea9 0x1adc2b2853102ce 0xe8c0a7833e82cf)))))) (q (q (q (q (q (w 0x151c155887f05a2 0x17c43bd86471042 0x1f5c3ed824b08f2 0x1adc0b385650e96) (w 0x285c2ee859282cf 0x25c218dc6470e62 0xcc5fd433f8066 0x287c500433f867e)) (q (w 0xa7c3f9892f07b6 0x1ef400185659246 0xcfc3dc87c10fbe 0x29f219fc1670066) (w 0x1a3c345865f098e 0x1f943ef85648b27 0xc6c00180330fd6 0x159619f842b185a))) (q (q (w 0x1594616831b0fa1 0x1ffa18dc33f0856 0x2bb4629433f81b2 0x1e222b2cbfb0f8a) (w 0x165c11a84790b5a 0xcba11acbfb0aca 0x1cc18583af05ea 0x1a6404185a502a2)) (q (w 0x197c12282190cce 0x31c2c986570ca6 0xabc34a895d04f2 0x1ef400184e7037e) (w 0xcc005854304ce 0xc6c01982350f82 0x305c54b423582ce 0x191c2158b39058a)))) (q (q (q (w 0x15963bd856b08f2 0x1b7460b8489012d 0xf941f182fd0fde 0x3145838a9707a6) (w 0x16b621582af12ba 0x7460b835518a9 0x2ce416280d901be 0x11e4323842b0aca)) (q (w 0xb163bd856b0ad2 0x8d4162815b0b59 0xa7c28642358636 0x8cc0d6450d91d6) (w 0x12a417e86430dca 0x23346288b7b0806 0x17942f587c50be2 0x300c14987cb0bbe))) (q (q (w 0x64407082a3126a 0x17c438f875f0a42 0xcc0b3831b046a 0x6441518b5e8acb) (w 0x17c4417876d160e 0x8d400582c50856 0x59e0b3831b0aca 0x163a11ac49f1795)) (q (w 0x1f6c616831b8c8e 0x15960b380330f76 0xcc3dd82c50fb5 0x5a20b3c1670aca) (w 0x5a601987b902f6 0xf6c49583050a89 0x2c122a2cb590826 0xa7c0e3817d02ee))))) (q (q (q (q (w 0xd041ab854501d6 0x233424484a9176e 0x18a414e87050b1a 0x1c7c3de87770be2) (w 0x59c2fd86070f72 0x1d1c01a812b0496 0x19c18f45458066 0x2dbc2b2c5190a36)) (q (w 0x12c4254834106e2 0x167c2ba86430bf6 0x17c420386350a8e 0x92c0b385fb0c0e) (w 0x3843a387c50256 0xcc01a8bfb0a66 0x162c25886428683 0x59c2fd834118a2))) (q (q (w 0x5a43af80e10a8a 0xcc3e287470c0e 0xb94505829482d3 0x202c1fe85470bd6) (w 0xd0607085f10c6a 0x1a2c24484c712cd 0x17ec3de877712fe 0x99c5c481670f8a)) (q (w 0x151601987b90ebe 0x14434b83db1401 0x197c1b284c712ce 0x1a3c09a812f0d16) (w 0x99c5c4869505a2 0x4be157895d018e 0x287c0268a471065 0xc344b382a107b6)))) (q (q (q (w 0x197c34580eb00a2 0xb341338b890106 0x1ddc2a2812b025e 0x1a543e287b90f7a) (w 0x1d7c157895d018e 0x1aac209412f8066 0x2540ef823a86cb 0xa3414885e90a06)) (q (w 0x77e0d882d10556 0x94e0a882530ded 0x93c11d80910ded 0x94c0b281df047a) (w 0xa8c3e581b10b1a 0x1c7c2f8840701c2 0x5a40b385fb0066 0x4be01987c5025e))) (q (q (w 0xcc616831b03b5 0x4ba0b2c12f02ce 0x105c5924169985a 0xe740a487350286) (w 0xa7438180c1012a 0x56c1a0891d0582 0x1d543e887eb0e76 0x17740b385f1080e)) (q (w 0x11e457785e70bc6 0x10ac0708a9705ca 0x5a426986470a66 0x2aca0b4c12f02ca) (w 0x2db417c834702b6 0xa8c3fd8721152e 0x4bc2f8842b01c2 0x1642097c16902ca))))))))) (q (q (q (q (q (q (q (q (w 0x27fc13382af018e 0x5960198aff0f7a 0x5920b4c62715f5 0x59c0ed812b0496) (w 0xcc3a3875f006a 0x18d427b82948257 0xb84079814282cb 0x100c0cc83e50182)) (q (w 0x12a45bd8c171806 0x23343828095029e 0xaac160829d05a2 0x4bc27285f1080e) (w 0x181c019812b0e3e 0x26920a1c1670bf6 0x167c2ba84e90e0a 0x18d42a385690ad6))) (q (q (w 0x92c30385fb0286 0x17c438987c10c9e 0xd438f812f02ce 0x190a0a1c0330e8e) (w 0x193c2fd858b09d2 0x11f4628862117f6 0xcc01a81670286 0x2dea01ac12b01c2)) (q (w 0x190c312858b024e 0x300c27d84e912b6 0x181c38f84e50be2 0x99c5d882050bf6) (w 0x36c019812f02ce 0xcc38f875f03b6 0x4bc272852707aa 0x1e4372412782ce)))) (q (q (q (w 0x49c15185210e3a 0xcc01a85271812 0xcba01ac167025e 0xbf42804127922a) (w 0xcc16281da8257 0xa72019c12f02ce 0x59439d82dd036a 0xf941f182fd182e)) (q (w 0x2a5c2ee85e30bd6 0x10ac0708aef058a 0x50e23c84e50be2 0xca095c1990255) (w 0x59c09780350286 0xd60ab8a4e8067 0x4be3ee83b50fc5 0x1d920a1c3d907e9))) (q (q (w 0x55c46b41659516 0x14220dac2ab02cf 0x253a0edc53b0a72 0xc8421141df8b02) (w 0xb1642e83f284a7 0x1a9a18dc24b17a9 0xd06001865908b6 0xf5624b847109a9)) (q (w 0x2e61fe80b907f5 0x280a20bc4a117cd 0xd842ab44d3805a 0xe042e3840c8a07) (w 0x15242cf453b94fe 0x146403381b68a8b 0x191c4ce456b8a36 0x163e2398ae08b03))))) (q (q (q (q (w 0x182c2ba874f0f39 0x16463cf824b168a 0x4843cd890d0f39 0x16462c887a30f12) (w 0x2ba43cd8c4f0f39 0x1e722d6c7890242 0xf4404e81f9181e 0xd241a785910b5a)) (q (w 0x163c21584290f2e 0x56c26c83a30c12 0x16743d1409d88e6 0x18fc21085470aea) (w 0x274416875b0c5a 0x18242c7842b0e2e 0x11cc0ad84d90746 0x2762c7842b0f4e))) (q (q (w 0x16460b781710bd9 0x16b63ad800b0eb9 0x1826019800b0db1 0x27aa04ec4970139) (w 0x4e4051460b85d6 0x28a40058a048147 0x18862f384188273 0xc82312c5fd12d9)) (q (w 0xa82333c38f003a 0x124c2c7467584ce 0x79e1c781e68d2b 0x1aae2c583171505) (w 0x1ade2fe849b0df9 0x18cc31a86070c9d 0x2c6c0338b9e8c67 0x1bbe23b83fa8c9f)))) (q (q (q (w 0x28f2384c2bb1661 0x48c163415382a6 0xb1a387c0ef15ee 0x2f644554713854e) (w 0xb7c17084188e2b 0x1cc61dc87f88e3b 0x156e34886cb0ab5 0x1bca39cc60310ed)) (q (w 0x29d4419474f82b2 0x2c01987988f63 0x12ac25288e28f97 0x1d7401985ac8fbf) (w 0x278c10a81c68fc7 0x157461847f382ee 0xf842f885908ff3 0x914173855a8ff7))) (q (q (w 0x2de42ce832b115e 0x1c5c35b871f076a 0x15fc30387330ff6 0x146c18185750e76) (w 0x182437085ff0a3e 0x1cb40b8816d0e6e 0x1ff600f801b002a 0x2de422f82cd0985)) (q (w 0x30455047ff876a 0x5640a387ff0e3e 0x12bc38b8b3f0046 0x24e440287330276) (w 0x6c00a801f0dba 0x146c2ba84070412 0x1ff40b681710bfe 0x6c0b047fd8e4e)))))) (q (q (q (q (q (w 0x1cea0b0c17102da 0x1ff40b087ff8bf6 0x283430e41618e4e 0x1b742fd86090e6e) (w 0x1c9c00a801b003e 0xf6c218840c8ffb 0x196e1af865a901b 0x149c369885f1065)) (q (w 0x5400f8a270e0e 0x1cb438886a30036 0x104c25c8a009023 0x82400f8ac501ce) (w 0xdf41a7872d0e22 0x203432d881105a2 0xc0c1ca83990ffa 0x5b436e85fb0a46))) (q (q (w 0x1cdc15b872702e2 0x5400f801b0c12 0x148a3fec16106fa 0x1c6c3fe831f0ffe) (w 0x6c393817102da 0x1fee30387fa8ffb 0x7c36c813b0db9 0x12423ffc01b002a)) (q (w 0x10ec25f86bb14d6 0x1ae4165868f05d6 0x117c2cb861d0d4a 0x2a8439b871f0ca2) (w 0x18fc2f186010c0e 0x1cb436e84af0c86 0x1c9c2ff87ff080e 0x7c00d80150ffa)))) (q (q (q (w 0x189624d86248d4b 0x24ea35cc3c709a9 0x10a42038015100a 0x152429387228ffb) (w 0x20765a2859d0e0e 0x1ff4399871f076a 0x5400f86dd0afe 0xd523fec5750036)) (q (w 0x1a5426d84d706d2 0xd56323842902be 0x2f14418cbf7101d 0x152c203872d0e22) (w 0x167439385270da6 0x6c1da8b450e0e 0xbac4cb801f002a 0x2d1438385270da6))) (q (q (w 0x12bc1aa871f076a 0x1ccc38b8b3f0046 0x1cec2bf858b0ff6 0x7c00a87fd0e6e) (w 0x144400d8a8f0aea 0x8e39381610d4a 0x305c17b860d1879 0x92c2cf85470a02)) (q (w 0x7c29385f50da2 0x5c40b5801b002a 0x167c301881086ab 0xd5436985491226) (w 0x1ccc40e83af074e 0x5400f857f0b16 0x1cec28885750036 0x2c39b86d9056e))))) (q (q (q (q (w 0x1a94011871b0c12 0x6c00a801f02c2 0x92c2a240238e4e 0x1b84402882882c3) (w 0xd5600d801f002a 0x14461fe844f0c3d 0x15160b8816b179d 0x1b5c2bd89e506a1)) (q (w 0x1cb42a485550d22 0x1cdc4f7892309c2 0x5400f801b0c12 0xe2c26386a686a3) (w 0x170c301892f081a 0xd444f5861b05de 0x1c4427089ef14ea 0x1cdc15b830b0e5a))) (q (q (w 0x5400f801b0c12 0x165c07689da86a3 0x1704301865b14fe 0x186c30f832b0ae2) (w 0x13fc2a382e505ee 0xd4439185f50a8a 0x1c440b8816b03fe 0xadc36c830b0e5a)) (q (w 0x6c30487370016 0x28021a8c015003e 0x1a642bd88e1076a 0xe2c35186890daa) (w 0x180c32d89db081a 0x186c30f85c10b86 0x2c185872d0e22 0x7c00d86090e6e)))) (q (q (q (w 0x69c36844c7802a 0xd442cc86df0a56 0x151c28082e50656 0x5c40b582b7098e) (w 0x2c36c87230bea 0x182439b80230616 0x151600f801b002a 0x122438f842b185d)) (q (w 0x1874206844f096e 0xe8c28385c10b8e 0x151c28082e50656 0x5c40b582b7098e) (w 0x2c36c87230bea 0x7c00d86090e6e 0x1ab2344c30b002a 0x1034038880d096e))) (q (q (w 0x17042e386d10c3a 0x151436f850b0a56 0xd7429d86890b32 0x1404172832b065e) (w 0x1c8c2fa84c70a8e 0x1cb4388817102d6 0x2c36c82b70616 0x8c1a886090e6e)) (q (w 0x5c600d8015003e 0x131e30e880d1129 0x131c28286031129 0xc2c28287110a76) (w 0x1cdc2708a75056e 0x5400f801b0c12 0x5bc1518782898f 0x604582454582d6))))))) (q (q (q (q (q (q (w 0xcac015886d018e 0x14bc2a286f11102 0x165c2638331009a 0xd4428284e70a5a) (w 0xadc39686d90616 0x5c449187110016 0x7c30487370046 0x1442015c01b002a)) (q (w 0xcaa0b8c2e509d6 0x1b821a8ca7f060e 0x6c00a801f0ffe 0x200c0608146898f) (w 0x3d424e815b0dba 0x7c00d82090852 0x266436e4511802a 0x5544c586df0a8b))) (q (q (w 0x7fc16385110e3e 0x7c00d80150412 0xa8c36885118556 0x5ac0b782950526) (w 0x54385802b0dc2 0xd520b7c01f0036 0x187436e85c11252 0x7c00a846d056e)) (q (w 0x12bc0a346898036 0x6c00f80150dc2 0x17f430385910182 0x1a2439b86e10412) (w 0x5400f8023098e 0x3f408486dd0036 0x69c288872b021e 0x6c00a86e10046)))) (q (q (q (w 0x2f5c0f540fd803e 0x5ac214810d0e3e 0x2a34312410982da 0xf4c1aa86550e3e) (w 0x14142fe86070b22 0x1b842638109018a 0x6c00a801f0046 0x1cac15582c70e76)) (q (w 0x7fc07e87070546 0x296207ec70b0412 0x1cdc369810988da 0x3f42f985f70512) (w 0x6c00a870b098e 0x2a8438f40fd803e 0x1ec2087c73704be 0x138439687110876))) (q (q (w 0x1b440d38a2f0fe6 0x1cdc369810f0546 0x173c2ea85f30bee 0x7c37080fd02de) (w 0xac263801b002a 0x140200ac0230e16 0x1914496401b8ad2 0x2b64263401f8c0e)) (q (w 0x2d5a00ac02b002a 0x52c2fe8399073e 0xae06585408047 0x94a07ec3d907e5) (w 0x18f431f85e30b0a 0xe3c190410f8bfa 0x5be15e86f082db 0xbfc1b983670159))))) (q (q (q (q (w 0x82623884d683ff 0x23c2129c2e51535 0xd5623682899152 0x13b21cfc3e11541) (w 0x131e2e3844f108a 0x144621480f51091 0x164600a854185be 0xd4c2c8815516f5)) (q (w 0x164600a8347069a 0x108a312c5fd0db9 0x113c30e4689895e 0x10a45538b7a8d4b) (w 0xd4c1a683470b22 0x107c2118489002a 0xb8416f8625100a 0x106a2c8c407002a))) (q (q (w 0x12344194625884e 0x130c260846308a6 0xaec0c08a3e88a7 0x2f3420646ad91a2) (w 0x24c40b746d587b6 0x122c25e416f8856 0x18740b78b7b076a 0xb8416e860308b6)) (q (w 0x182436d800b0db2 0xd1c1a685911452 0x21da0b7c01506a6 0xb4c30c84bd091a) (w 0x164451486090db6 0x541a98347069a 0x1b6c23383b502de 0xd342c88a290c12)))) (q (q (q (w 0x1c4600a8353068e 0x17d436982bd1225 0x1bc430486db07f6 0x1c445bd842b1262) (w 0x28a400586d905c2 0xd4c1a3834d0b22 0x214a38bc01505ba 0x24c43788717089e)) (q (w 0xb743888b7b0856 0x1b6c00586d905c2 0xd342c88a290c12 0x1c4600a8353068e) (w 0x27e42fa81d70a01 0xaf430f85470a92 0x2c36c82dd05c6 0x164451486090db6))) (q (q (w 0x541a98347069a 0x12120ebc7110b8a 0x38420187178856 0x75c37885f91262) (w 0x2c36c82e105ba 0xd342c88a290c12 0x75e00a8353068e 0x2e12145c5f90515)) (q (w 0x60422988330972 0x1b4c1da846309de 0x100c21585f516f6 0x5bc16986c307fa) (w 0x1c4430a85c30b82 0xa2c37886090db6 0x2c36c81d7089e 0xd1c1a685911452)))))) (q (q (q (q (q (w 0x5416e82e106a6 0x185c14586f1165a 0x1c442e281d7089e 0x182436d800b0db2) (w 0xd1c17085911452 0x541a982dd069a 0x12840ad809682df 0x114e2498b1e83af)) (q (w 0x2ada231c5c30821 0x191c2c744b98bf2 0x35c06e86e089df 0x18560708ab88b1f) (w 0x185e21582eb0f2d 0x1c4603d80750dc1 0x1c8e03c807d0dc1 0x1c9e56880d11099))) (q (q (w 0x26ca395c8c312e5 0xfc2396c3c1078e 0x1234351420b8416 0x77e18b81de8e67) (w 0x2faa27ac4f50801 0x92c0e347f3808a 0x29406c84568ff7 0x46222bc159022e)) (q (w 0xcfe4ca811d067e 0xcfc06f8039023d 0x99c335433f82b6 0x305c37789b28ffb) (w 0x17d41f084990926 0x31440c882e8ddf 0x52a408c1730fff 0x11c460b839902b6)))) (q (q (q (w 0x27ec377841b07fe 0x20442138401008a 0x1bbe3d383e10bea 0x130c1db81590e05) (w 0xffc2278117029e 0x109c200804513f6 0x1e9c40885f507c2 0x129a40ec6ef0f8a)) (q (w 0x16e420d839b087a 0x8f43f583a30606 0x7344bc8333065e 0x2c541ff81730eaa) (w 0x27ec27b82e509ea 0xf842138401008a 0x1f143d388110bea 0x129e40e806b0dde))) (q (q (w 0x129c03f89fd0e05 0xf84213840105ca 0x1f143d388110bea 0x129e40e806b0dde) (w 0x107c21e8395182d 0x13d62ff83e11426 0xe5e1cb839b0835 0x271227bca7314b9)) (q (w 0x207622786ef857a 0x1fb42f884270801 0xf840b9876d103a 0x1fca40ec041008a) (w 0x11449b881d084e 0x109c518481d93f6 0x67c13a85f9105e 0x20a63d384a707c2))))) (q (q (q (q (w 0xe421382a50235 0x20a402289370082 0x206a40ec7a7103a 0xf8451883e10b9e) (w 0x1fc22b481b808a 0x122410e81530e06 0xdcc20e81a10fda 0xc042e785f90be2)) (q (w 0xf8440d87c51462 0x109c02289fb008a 0x20743d384a71022 0x6862fc8a5e82a7) (w 0x5cc41780c51779 0x17e4377876c88af 0x115c1fe8401089e 0x1e9c0a983e102e6))) (q (q (w 0x129e23b89d888af 0x1fb42f887ff0801 0x54c1f0817308ae 0x85416841538f4e) (w 0x109c0a942158436 0xf940d041538f4e 0x115e367857a8343 0xafe15f85510c3d)) (q (w 0x2dac3e2842b067d 0x63c4ca84090e06 0x1ff43b6882f0546 0x1edc01987ed02e6) (w 0x20ba367c7a702a6 0x1bbe0b980c504fe 0x1ffe3aa898b0fd5 0xfe45a983811065)))) (q (q (q (w 0x204623384c317e2 0xef41bf83810819 0x6744c043bd86ba 0x155c18284e70662) (w 0x67634886cb1066 0x6640cb806b1169 0x29d41b087d10666 0x1abc1de819d06ae)) (q (w 0x1704301876d144e 0x18744e288a90c3e 0x8f40b987930fca 0x1d541248703047e) (w 0x2661138098833b 0x1cd4113c7fd0ed9 0xff404c80ad00ea 0xf2c0ce844f0fe6))) (q (q (w 0x20443e2842b02be 0x92411f87030dde 0x1ffc2cb82d1047a 0x1cec15b86cf0eaa) (w 0x1fb40b987930fca 0x1e9c0a987b70066 0xffc2fa819e8133 0xa8c113419f8e6a)) (q (w 0x11c4396819c844f 0x7340cf824b089e 0x1d436e83e501b2 0x5cc39d806b0072) (w 0xcc3f682b70eaa 0x2220cec7c50856 0x2ac053821d007a 0x11c44d9872d0126)))))))) (q (q (q (q (q (q (w 0x234532419f88ee 0x38436e88cb0336 0x1fcc4ca811701b2 0x1f14215819d033e) (w 0x1e9c0a881550e06 0x2640a781530f6e 0x10ac113833e833b 0x1fb40b981550f8a)) (q (w 0x1e9c04c819d0066 0x45a04cc1530f6e 0x54e03581c3029a 0x2cca0cec35905e9) (w 0x70e124819f856e 0xfd41f982e515e1 0x89e249800c843b 0x27a219fc49d0891))) (q (q (w 0x23b426143598c92 0x3c420f43bd88be 0x1f8c5a9876a8d5f 0xda447146cf880e) (w 0x2c72377c43d0722 0xf04471472d85ee 0x15d4574473b878e 0x3dc07886f08fe7)) (q (w 0x3ec07c871c8fff 0xed45a240f99426 0xefc1e288e281f7 0x204618185108e3b) (w 0x108c2ea85e710f5 0x1861cc80609037 0x8e2120c2410b49 0x157c51242398606)))) (q (q (q (w 0x25bc27e8b1f161a 0x3643ff819b0de2 0x109c20080b901be 0x17b205cc3e10bea) (w 0x2dc05d841d088a 0x13d405f85ec816f 0x2dc1ff84010882 0x13942ff85f507c2)) (q (w 0x2ee2ff81de816f 0x2fe60b855f03b9 0x2da06dc8a301b5 0x81413941df8026) (w 0x1f7c29185ed0b2a 0x98c58f831d088a 0x98e1a485ff07c2 0x77c131877f0de1))) (q (q (w 0x13942fa83e10e16 0xc743ff841e84c7 0x10406c85ff0de2 0x2c541fd83750a02) (w 0xf8413188e3182e 0x12b2020c4e50bea 0x17fc1f08041062e 0x36c3b64041884e)) (q (w 0x302437883e10bfe 0x17d429289271716 0x36e38584e50082 0x36405b8c170801) (w 0x2de2fa83e1084e 0x1ffc05b8a5706a5 0xf8438582fd182e 0x158405c40b78bfe))))) (q (q (q (q (w 0x2e629285f503ba 0x36c05c8427016d 0x10602085250176 0x2de5428b430641) (w 0x2e6214842b0b59 0xffc1b385f50601 0x14744b240db87fa 0x2040f481d90662)) (q (w 0x1cec4718393071e 0x1ac00c80130746 0x45c06d836908e2 0x4c0ad88830232) (w 0x2c3ad80d907ca 0x1f8c37781e68027 0x6421384808033 0x1f8c25a834f06d2))) (q (q (w 0x64288875e8033 0x1d7a00cc7e3071e 0x6449280db9736 0x2c6c327831e8033) (w 0x98e44783cc83cf 0x172c1ec8b290541 0x1d742ff8aa084e7 0x11c421f875b0016)) (q (w 0x1cc2180c36911c6 0x13ac3b084e512c2 0x73448d85a50346 0x1cf412680710396) (w 0x91c3d8424d8ed2 0x23042d285c10c06 0x30241a642478a92 0x1d74005875b0026)))) (q (q (q (w 0x147428c81b30bfe 0x91c3b084e50a4e 0xe8c38587650eae 0x1bb41c7839306fa) (w 0xf04376824d0782 0x13241808393071e 0x1dac3b4844f0746 0x641b482630032)) (q (w 0x1104090876c848f 0x91c37784cd0e3a 0x2340a2424781b6 0x3d420d816d00ca) (w 0x643778483084e 0x110c0a784b5048e 0x130c1b483c311c6 0x1892032c44f0746))) (q (q (w 0xd3c1c7847f01ea 0x1bbc25a8065079e 0x51a032c01906d2 0x39402c414581ea) (w 0x1c74221814481cb 0x1943af84cf0dde 0x396072816c80cb 0x3940a2ca850ed9)) (q (w 0x133c12386ef08e2 0x1db43fa863681cb 0x39447186670726 0x91c1b486ef099a) (w 0x64032836904c6 0x394264826281cb 0x19600c836900ca 0x1cec072c44b0dd9)))))) (q (q (q (w 0x2e6c3af847102db 0x2c3ad80190ed6 0x1c7200cc0650eba 0x643b480db08e2) (w 0x1943ae800b0eb6 0x1962a4887e8033 0xd241a784b50799 0x1a6c47040db8b2e)) (q (w 0x15441d187650d16 0x512123c5490a9e 0xc0c4b2875d084a 0x1d6c06d875f048e) (w 0x2a143ae40db8a0a 0xc4a0a2c30312ca 0x91453640db81b6 0x1942d280310686))) (q (q (w 0x278c4f58a75155a 0x1d5c3b084e10a92 0x19621783a30eca 0x10ac3b681450655) (w 0x14143ad82e50746 0x51405c83fa828b 0xf8c00c80650bea 0x119c3af40658eb6)) (w 0x1db2032c0db00ca 0x36e3f184930b02 0x36c1a4834f0799 0x196032876b0b2e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(3,2150183032291505913033475779346436),(4,128108541542441),(5,712789),(6,9076798003793396162710),(7,1805979735667294212),(9,68010047288114021636169780),(10,163),(11,119860593524869),(12,121510062096436),(13,76473561133181838802059428),(14,119860593524871),(15,1148557009375502524),(16,119860593524883),(17,9408839394920540405910),(21,14647097636781151133702),(25,16980287575),(26,6510329873),(27,846777897163235461),(32,8523427204580276338740),(40,47834259169287),(43,1108005919353659542),(44,8191327264454791561351),(48,15436669071),(50,66196400173633820154298420),(52,7305658333200229924999),(65,1819516378978680864),(66,1031427680908943508),(74,9076838540038198648975),(75,122059683528839),(76,17047003220),(77,67102983830884593691656326),(78,1153060607929049172),(79,7969952807730374058131),(81,28110477059837889536466952),(84,222108932980768),(89,9408924972660920434886),(90,1013428675763421332),(91,631423777459952433327488295118),(92,123709622222900),(93,8892375605650516533455),(95,604187585475324561788092661965),(96,14161494171),(114,810727106153422900),(118,33854018603825024171868226),(124,74357461301979627019059332),(125,62129789739049),(126,50583239294995),(132,828761845627920469),(135,633902378027481726860758532230),(144,9445881521099398504670),(147,74357719596934549868150792),(148,5111474259476429985772735637561383),(149,73753182891143744342892677),(150,1324114371378741267),(151,16107004001),(154,6241558561),(156,981902380739707084),(157,17114521813),(158,1135026966690889852),(161,46733807747091),(166,10133848102),(169,65287897883853797883944969),(176,563012083211083817),(177,7674633757517434462344),(178,810716660591591531),(179,53330340814865),(180,5213205739551393018564695593222312),(182,68010121075090314998194228),(183,80273342496881),(184,534854477731978009061391564837),(194,10773132750418941878276),(195,10773348923201055662084),(196,10773348927599370608644),(205,810742502202318980),(206,11953940565911451246596),(207,8389001233),(208,972894630655205523),(213,32040334546328624577003524),(214,6789194548878142374023),(218,103910358720529),(219,95668787273862),(220,504464188275015724),(221,13221568582),(222,126455515504774),(225,8388943889),(231,34156065519223753128034336),(234,1040455223410622626),(235,15101190279),(237,7181492262),(238,9003096605238333579460),(239,571997517233665424539738456211),(241,968375085693042824),(242,17614299425299583302709274226899599426),(243,9408924972111030304974),(251,66498890031566697129222185),(252,463918595744006160),(253,26911522860),(255,64080337249461892902092932),(257,454910295165706260),(259,477438192128532521),(260,77379554490088964776173728),(261,454914145604108324),(262,102266259734690),(265,414377900465774601),(266,7315234848),(270,633901773564567340621071032340),(275,9076811514592278274198),(279,138554573168781),(282,9408920465212465315952),(284,1148538315932352583),(288,508966136889843753),(297,887277853652852796),(300,837766848812695697),(303,6789217039383924580437),(313,262468981064624207151776317444),(315,3394583752918373408805),(318,454892702778335252),(324,563000536660934676),(325,990909030104334517),(326,846777897163456660),(331,32039855016569794759639046),(333,623995533130310267332200071364),(334,1139514621721690274),(348,490925348289396781),(351,68727060791341),(354,414377898989232148),(361,80273342496835),(362,32039670463546919171039238),(363,6308945987),(365,140754602934383),(366,887298196832829572),(367,896305396087570564),(368,950348591616016516),(369,124804368744580),(376,68726255427661),(378,11953940565911115702276),(383,116561924366468),(393,8389492828),(394,12027736550504854511622),(397,62128917020713),(399,117661570228358),(400,126457663250566),(406,8523368657784919343254),(410,192420978090061),(411,12685025312),(413,120960709206197),(414,9408852910117267865652),(415,557138307605708095968894828676),(416,309517049787010576661472133124),(417,15053020595190753755202),(419,923326993851793540),(421,499957839600140332),(422,932334193106534532),(424,56631426146372),(425,986377388634980484),(426,68725181480980),(428,77077913376038260135559344),(434,279806489139381418887819214852),(437,9003056068993060839629),(439,1153060606586691772),(444,140204713058535),(459,1076479072627450006),(462,604182749366145644165545992325),(463,135255031472341),(468,16107003945),(472,4169441595551012896800),(477,9335178535351878426641),(478,563003285440143392),(490,8302021240249244057760),(495,15052948535398095282194),(499,1139534415213011077),(508,53332421566496),(510,990910679573102740),(514,9261364524272049627284),(516,815244451354149009),(517,67626878091351),(523,8302025743848468381841),(525,999917878962077846),(528,77078356138423477673042082),(538,441403896880578610),(539,14757823148216879308818),(540,1013429776952729733),(541,68726255476821),(547,68726725247029),(548,549710667369995814319500083332),(549,8389533713),(553,74357239927539943622721671),(555,33854018477711036438855684),(561,67625804152854),(577,138553499295956),(579,6510329941),(595,77380144799408472895103136),(604,8117553797861740028052),(611,77380587354569825738973252),(617,3911160127781102460949),(625,16912310364),(628,1148541065248735328),(631,9408979012007554146520),(635,74357498236005667501834391),(638,1062977070777794724),(641,13429734148748914237484),(646,60480052453446),(647,53330340872209),(648,15101255878),(656,125906229469331),(666,6510256181),(669,463918595811434566),(671,9335115478367811158180),(672,8302003196159423725700),(673,6912925703),(674,9335137987014528385156),(683,13429734148748914294828),(684,9335137994716412084412),(685,4575283480920179965996),(689,5192923329040604212024716090114132),(690,74357719601440902302318798),(691,633898146676441616215547707565),(693,74357719601440902301991080),(694,73752924623204367514050724),(695,77380587498748243787415740),(696,1135039063399170220),(697,77078319244940828349309135),(700,201218144985190),(701,201218144985166),(702,633902378470253129724186075168),(711,963869836059918422),(712,968354193227153521),(713,262474421378386428871475085316),(714,1144046262788145326),(720,1085469776657326242),(727,74357830281905344559308966),(731,60480052510807),(734,77380661380308926557970608),(747,563009333223923780),(748,1130525566757953671),(770,1148557009375502556),(772,1139490979067232343),(773,59380540940373),(776,74357940935341590908985522),(778,959370087072440498),(779,8302012231942960496709),(784,9076820523440800456902),(793,76473561182726933536538812),(799,140754603065566),(800,1135032458745126981),(809,1751936540138848260),(810,53332018872340),(811,1769950938648330244),(812,1787965337157812228),(813,6241755206),(814,26106216492),(815,1823994134176776196),(816,1842008532686258180),(817,7748447747163028619411),(818,1013430323420250259),(820,972895727750643848),(821,68723033915428),(824,3318037),(825,3173137230899041058820),(826,3557081110),(828,2400521),(829,3252517),(831,3350821),(832,3911169134980357218310),(833,3252519),(834,30830043550556200395390980),(835,26374651948),(836,9408947481311798935702),(837,26575978540),(838,14499618272979467206722),(839,27112849452),(840,27448393772),(842,9445872500154771898583),(843,62128782958640),(846,3318085),(849,14942340130748496445506),(850,121504424476732),(851,14610298737421724516418),(852,99515802632276),(853,9408884439714182652111),(854,563012082606710829),(855,9076770979996205891731),(856,981897982156013608),(857,10773389486384832880644),(858,68726725189692),(859,140204712927447),(860,68010268698602297154076817),(861,3318111),(862,116561924366501),(863,9335137996365679403184),(864,140203907727585),(865,80273342496875),(867,1157565307067269232),(868,1148550411231879313),(871,810701265549582388),(872,756685010740740136),(873,1026900988382969956),(874,563009333156831302),(876,954843394345042004),(877,1134987379439861884),(878,139647775719556),(879,1080944183911415920),(880,963850593599782998),(881,1035908187637710950),(882,1008886589873487968),(883,9194569796),(884,9445872477612233072813),(888,810728206269186100),(894,1148557009711014110),(898,1148555359436914863),(900,562979093835259945),(902,626473226744648401480065556512),(903,9298118383786240868499),(904,963850594338021462),(905,138551150084251),(906,2535563671553401951530278143426626),(907,9298154428528594690252),(908,15053034108739421585474),(912,1026939476591943827),(913,963863238788849750),(914,1148555906038276244),(915,5704810549),(916,3726679202636424126496),(917,4612140932571314167849),(918,8449622214436684669076),(919,32040113307015624182480940),(920,73753330465064441470066705),(921,1002763471934474052089535889474),(922,66498890031610684440100996),(924,4612240023311276949570),(928,567041827846159126976353247292),(935,116559037759504),(940,486444289657053225),(947,55531042127892),(952,6789122477538799657095),(954,262463237818372263475991855108),(956,262463237818372263477401255942),(957,1148557009039925461),(958,3557163040),(960,76171218997790647896055956),(961,959367887847833764),(962,5839142919),(963,77380144857964065217847501),(964,9335178533710396661980),(966,12684894256),(968,633901773896676373164203933900),(970,633901773527669425848832401556),(976,138548599619708),(991,68727664844845),(997,139103254085719),(1002,1013428675763576967),(1007,9408843898519966613556),(1009,139102583685172),(1011,3911101585933816078357),(1015,56631157776466),(1016,56629546762262),(1017,140754602958959),(1019,76171329484600306176508052),(1020,1139543212379906212),(1021,62125158744100),(1022,8389042212),(1024,9408852906269715611798),(1025,140202229817554),(1026,10134519894),(1027,1013428675763421320),(1028,6778429445),(1029,990910679573217461),(1030,51133398310982),(1031,32040039506532928642973762),(1032,15101255751),(1033,1013428673481703560),(1034,1135000024628928636),(1035,73753035317191154599231637),(1036,3557064724),(1037,334877065982165174754707498901614357028946),(1039,88255311515560969450618884),(1040,9408979022453115945148),(1041,1112492474403037332),(1042,3556843525),(1043,88255274414892394825711620),(1045,9445872508951536042172),(1046,139104663273524),(1047,139647976636468),(1048,32040039506532928508690498),(1049,3911115110478942584876),(1050,9002970478057333629075),(1051,972885833756622981),(1052,77078097838972647616594086),(1054,963872030854643752),(1055,9445872508950931939516),(1056,56631627382820),(1057,74659729681894428019957924),(1059,1148541610776248462),(1061,77380587521269540660576461),(1062,46733808001044),(1063,1148557008301629628),(1066,563012082607030332),(1067,10805018672),(1069,1148553160883421395),(1072,62129655382033),(1073,454892702778163205),(1074,7181475925),(1075,116562259910788),(1077,8389607516),(1078,4026966052),(1079,4612194984565687156772),(1080,9335097462319832735908),(1081,486444290798026772),(1082,68726255394893),(1083,4612194985114704920642),(1084,9003074085041039228997),(1086,454892702644117542),(1087,62129655382057),(1090,62128917282848),(1091,9445818464106941382829),(1092,1148555905367113890),(1093,68723033899040),(1094,68727664943149),(1097,55531511914578),(1098,4665231538542250625440836231987266),(1099,9408979023553701355727),(1100,563017029805252677),(1101,72846230123373860933148820),(1102,32040297580782883187113990),(1103,53332488224785),(1104,68725651185684),(1106,62128917102660),(1107,563009333827764284),(1108,68725651431484),(1109,563000536661000252),(1110,122407539720160235898421252),(1111,55531042111558),(1112,9002839869819446468756),(1113,62129655373872),(1115,140204243271899),(1116,122602056810528),(1118,47833453740054),(1119,8560320698775009263749),(1122,563000534983155732),(1123,8449599696438547349637),(1124,92368641335345),(1127,9076811516241478590614),(1129,1148553160883421371),(1130,1153061708514468047),(1132,67626274054214),(1133,9445746397715198877729),(1134,9408974522152426143966),(1135,9002984003701568995476),(1136,11953940565911384195142),(1137,981897982156111924),(1138,74357719601440902302277839),(1139,7674638247921580048417),(1140,60480052420678),(1142,68725181653069),(1143,123314344747336099095494722),(1144,68725181661204),(1145,631419243840446821342454792354),(1146,9076811514592278274246),(1147,55531041751060),(1148,8389304373),(1149,1148557008704381135),(1151,4058770141607484596265),(1152,68727664713788),(1153,73752887558569537844977832),(1154,846777897162416149),(1155,56631157776422),(1156,73752444818694071368548485),(1157,67627347927110),(1159,77380144799411771631329440),(1160,77380144799408473029337248),(1161,563017031214735420),(1162,9076870067985174544455),(1163,563012082606833700),(1164,972878685320429701),(1165,62126970511368),(1166,62126970707985),(1167,633901771609009859601386586180),(1169,56631627538470),(1174,9445872513900143747260),(1175,56630687973398),(1176,972894631594852533),(1177,1022420481855627428),(1178,1022418282630906004),(1179,118211795779765),(1181,9408852906269715513494),(1183,68727060865041),(1184,9408915964910768808070),(1185,138551150108844),(1186,8449437547608159715461),(1187,1153061709319823535),(1189,463926292795170823),(1190,631424986976148929156377477270),(1192,73752444949314401467441285),(1193,77380661402831873436385442),(1194,138553900974141),(1195,77380661380308377741394082),(1198,4026966036),(1199,22542538678277),(1201,959359089606967336),(1203,14647138180723541983236),(1204,139653278244933),(1205,7859141737249454235781),(1210,563012082606710825),(1212,62128917086216),(1213,56826302738913760392159300),(1214,2150190454793806905467598824349700),(1215,1153061709319946462),(1217,60480052543529),(1219,60480052568105),(1221,62126433837088),(1222,7584178217),(1223,56628204609558),(1224,53332018855968),(1225,62129655373895),(1226,17046888580),(1227,53332421550148),(1228,140204713058519),(1232,4501460462632102674469),(1233,224857241919541),(1235,1153061699252314153),(1236,1044934630695026821),(1237,126455716831366),(1238,56631426072617),(1239,77380661434362020106969276),(1240,47832111587335),(1241,139652608147660),(1244,508966137896763471),(1245,563012082741321813),(1246,14026326084),(1247,8389484636),(1248,4169455106350230503456),(1249,1148555359906676951),(1250,563000534983155748),(1251,307042983687519092713074475045),(1252,121510263562405),(1253,307042983687532610109160570929),(1254,90712461066248),(1255,558507933760585777),(1256,9408979023553701462238),(1257,11207589910),(1258,222108462686240),(1259,1148557009375445207),(1261,60480052543575),(1262,68725651152941),(1264,56631425687559),(1265,59380540940324),(1267,138553432137852),(1269,59380540940356),(1270,55531578957860),(1272,454917444944371744),(1273,1153061708514517214),(1274,134702322122836),(1275,4132561623151150727212),(1277,139652406370436),(1279,26391030702085),(1280,32040076422541273222185026),(1281,3911160127781102460932),(1283,74357129229057801099329671),(1284,121502545084448),(1286,1148553160883421307),(1287,53330877685777),(1288,623995532539951399431013286036),(1289,69823657410009289765077124),(1290,77078097884011393944436902),(1292,8892262985418631422092),(1293,262463237449396846306686713860),(1295,62129185644621),(1296,9445818460806795624557),(1297,310770916827136005),(1299,222108462751785),(1300,981902380337037398),(1301,1148553160883462366),(1302,9335151509363249086651),(1303,56631627472937),(1304,73752887684684622807072900),(1305,5838782483),(1306,563017029335531597),(1308,891803995751981191),(1309,73752444949314401466892296),(1311,67623992074276),(1312,633902378211985201893505482950),(1313,1576312102623821902),(1314,122609976639572),(1316,563012082606932016),(1317,9408965512753544028359),(1318,3911007014740492984326),(1321,9261364504478491115668),(1322,9076798001593969074199),(1324,6789217039383924539477),(1326,74357498236005667501834374),(1328,56628070391844),(1329,29140078370836),(1331,9445881522748665798861),(1332,9445881521099734130863),(1333,53331616104480),(1335,32040039506532928844300354),(1336,9003056068993060020293),(1338,68726255534157),(1339,1148550411231887568),(1340,463924644199129120),(1341,2990405),(1342,56628204453895),(1344,34156250045217882449133612),(1347,55528357437448),(1348,631423777164367615204283351078),(1349,68727664902197),(1350,131407076188294),(1352,9335137996365948010660),(1353,92369111253032),(1354,122601385640006),(1355,9335065929974743072916),(1356,9445872513900143747292),(1357,563012082606833724),(1358,563012082606972988),(1359,55531042029576),(1360,135255031472338),(1361,8892375604549394137252),(1362,563012082606833717),(1363,62128917299232),(1364,7969822201690503389317),(1365,118759605018759),(1366,62129319985231),(1367,56630687957060),(1369,972878685320413319),(1370,7584096348),(1373,73753367372096930460377261),(1374,9003096605238333579428),(1375,50781046356990708696547462),(1377,55531914567716),(1379,454917444138770437),(1380,436899747497435168),(1381,68725651120160),(1382,52232909922324),(1383,14315123789751604518916),(1384,5704687666),(1385,75566940623003906559590578),(1386,9003002018649834406021),(1387,68725986992195),(1388,696373),(1389,7969961814929628725395),(1390,1085498917339742412),(1391,604186074354943536044875022504),(1393,6510329948),(1394,1153061708514443439),(1395,9445881505701805949078),(1396,140754603065569),(1398,140754603090127),(1399,1013430876733325493),(1401,8389042196),(1402,563003285440069692),(1403,959366236768223379),(1404,170161456337575601869779096912309474443270),(1406,3557179412),(1409,53332488618001),(1410,3911007005392295215108),(1411,9335065929974743187604),(1412,631425893485965109306351435924),(1413,224308694573151),(1414,9076770979996205965462),(1415,6510313489),(1416,828755250236260497),(1417,8389402641),(1418,9002984002601856114836),(1419,563000534513369133),(1420,633901773527669425848832401617),(1421,1148550411634647238),(1424,999917878962151559),(1425,1220661),(1428,32038969388186329000591364),(1429,567041827846159105529970335794),(1431,999887088273989767),(1433,4026925073),(1434,26391030841351),(1435,1080943081916432416),(1438,10000244789),(1439,7584202769),(1440,1135039063399170237),(1441,9076798003793396162695),(1442,62129789599785),(1443,1062977070777794597),(1444,47834259144711),(1446,9261373532570748764310),(1447,9445881505696973373481),(1449,8389402718),(1450,77078356138425126940483746),(1453,8892344050210917433480),(1454,1139534415213011125),(1455,9002961468658854166676),(1456,123155436830816),(1457,563003286044188752),(1458,69823657410009289765052548),(1459,7969714098256210960517),(1460,1040455223477985427),(1465,8412679160296561352741),(1466,1134986279256858705),(1467,2028404386586195586886435954900998),(1468,62129789739056),(1469,1008926177124515936),(1470,262470492037476332790507159556),(1472,56631627538473),(1473,60480052051990),(1474,51682885648463),(1476,55528894382125),(1478,119687567288493311217205314),(1479,9999654962),(1480,8744770122914773704864),(1482,68726725247027),(1483,8117526774614708363397),(1484,6510313552),(1486,596742716017293198644078510214),(1487,1148550411634647206),(1488,9076870068535266394247),(1489,13429788191944442880044),(1490,3020234784),(1491,626471413245770012427306827944),(1492,4990062091780815740251608989368454),(1493,56628070391816),(1495,1153061709118554343),(1498,9999712309),(1499,6308945939),(1501,972878685320413331),(1503,21811249196),(1504,46732801286149),(1505,1108007568621101266),(1507,633902378470167534939766292628),(1508,633902377990552182424973082774),(1513,633901773675297423283573186764),(1514,6510051376),(1517,56631157776425),(1518,47833319546887),(1519,60480052314153),(1521,19663765548),(1522,68726725238869),(1526,508967236401504301),(1527,436895898468458528),(1528,6510190624),(1530,62125964075040),(1531,6375989316),(1532,119989097627484737488863255),(1533,141304224686176),(1534,999912927468372113),(1535,1013423726350483601),(1536,9335065932723455115348),(1538,62127776047141),(1539,1148540514217656372),(1541,27112849469),(1543,140204712976609),(1544,68010121088617062100770900),(1546,2751758353),(1547,1031444175731146949),(1549,1031441426817859781),(1550,7674732831760427630725),(1551,51683154124822),(1556,1008923424519667808),(1557,1139543211977121952),(1558,139104395993301),(1561,76473819383094722090934476),(1562,55529364168745),(1564,56628405936150),(1568,77380661420846272550281435),(1569,1139543211977121937),(1570,32039854985043497655279648),(1571,1153061708514320559),(1572,55531914207237),(1574,1765472633493430313),(1580,65894242622850078675615876),(1582,262463237449396847957095129094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1043c886470799 0x1d6c00c882d0fc6 0x36e3068349069e 0xff417282b7114d) (w 0x114c05e835301be 0x15241e68425119e 0x1043ef8761089a 0xd241a780190e16)) (q (w 0x18342fd859707c6 0x57c0798b2e8083 0x165c1a783d1079a 0x94c3b040bd8692) (w 0x2b5406f85f507fa 0x2f4215801306a6 0xd3c38583cd056e 0x1dac020875d0692))) (q (q (w 0x1943b1859701b6 0x4e00c875b07c6 0x10600585110eb9 0x3e408b807d0549) (w 0x1c2c0ad80f503aa 0x17f445488f1018a 0x11b43b6849b0172 0x196005875d056e)) (q (w 0x17043018a810a0d 0x1943b182bf0c3a 0xb9c3ab80410606 0x11b415b88a907e2) (w 0x10455a875e8083 0x270430f404188da 0x1960aa8467056e 0x274205ec9e114f9)))) (q (q (q (w 0x121c3ad40db8bfa 0x161425580da828b 0x2ee29280ba81b7 0x1f8c25789d70fc5) (w 0x8ac04442478eda 0x136c00c84d6849b 0x98e18e832c84a7 0x1db2180c0df12a1)) (q (w 0x11dc471432d8276 0xe663228a66871f 0xbfa1c7c471071d 0x21ca1b9c03f06e6) (w 0x14ea1e1c2eb0a92 0x171438443cf86fe 0x29ec0ce441f911a 0xc410c84eb0a06))) (q (q (w 0x11162828894887f 0xc7e18f83951495 0x29743e78b810fb1 0x11360088753117e) (w 0x24c41178113008d 0x113429982fd0256 0x17a42f58281063e 0x38420385df0bca)) (q (w 0x8be00880330bf2 0xc9c38088e70981 0xf401c81c9006a 0x21c1bd403982e6) (w 0x12c409e428185f2 0x55425f844f0502 0xa5415581670e02 0x12243e1840d0072))))) (q (q (q (q (w 0x1b1c2d885b30b56 0x148c5d786430346 0x14cc29785970afe 0xf8c1e9875301c6) (w 0x184201cc5f90bda 0x17dc55d40e387d6 0xdee0b786de8503 0x66400b82fb0035)) (q (w 0xbec280401b8bee 0x15b21f5c5f70332 0xa22226c5f7032e 0x114e2368289856e) (w 0x1d0c23fc00b0e89 0x18bc26586348903 0x12b615b898a8957 0x1fa43a980fb0f85))) (q (q (w 0x36406f834c81f7 0x11c423b86b08993 0x1bac4648b328997 0x56c1ea44cd856e) (w 0x187c1ae883287ab 0x13445e44cf9596 0x27243fc44f5809e 0x1dc2283c55d03ba)) (q (w 0x9bc0b7451d81e6 0xa342fb81990522 0x14be2e5878482df 0x1442299c5f515a5) (w 0x11e4600453b862e 0x13a625184e88adb 0x13ba2c0c5f91069 0x5745ff44ef892a)))) (q (q (q (w 0x4ae2fb812a8b0b 0x1aba2d5c4290c2d 0x17bc5d345ad87d2 0x8e25880228b63) (w 0x3e22adc5370ab5 0x545e440f98bfe 0x5a631181688b67 0x259a105c2eb0415)) (q (w 0xb5c1b2461185ae 0x9ce16c827285af 0x1cc216cc9bf099d 0x151c5a34365837e) (w 0xb941f78447138a 0x14dc0b243ef8562 0x146c118856a82cb 0x183462044cf8b72))) (q (q (w 0x8c428d46178c92 0x8c62fd85e11112 0xdea1d0c3bf0741 0x7f44a14623802e) (w 0x180c218861c8c4b 0x18de005879a8c5f 0xeb45f7464f8f56 0x64443384ce8ccf)) (q (w 0x2af427285ff0332 0x7762fb852503ba 0x246408e805d067d 0x3d4288842902b6) (w 0x2c019879c867f 0xf0424c84d4899f 0x133e26787ac8d37 0x806100820504c1)))))) (q (q (q (q (q (w 0x1abe3a980330e85 0x1b7e198819d065d 0x1bbe3d2800b0f69 0x822385c42b0852) (w 0xda426d4209892e 0x1904199471d89ae 0x1cee0d387f08e63 0x1f0c09e8a090971)) (q (w 0x286438583a30792 0x1c040ac811f015a 0x8f412582490fd2 0x12e618f88f28793) (w 0x240c3f685e50bd2 0x1f6415586151046 0x2afc0e381a705a2 0x5cc008873702b2))) (q (q (w 0x1e941e489f5032a 0xf40cc87b50016 0x65606e8753008a 0xf26385815b023d) (w 0x56408a80f50329 0x3054380419581ba 0x1dac0b98753032a 0x1c2c0aa87c2832b)) (q (w 0x3740ca814f023e 0x8ac05241958ed6 0x23744798141043e 0x263c0d187d9063e) (w 0x9942f2826d0542 0x1e943f687830bbe 0x39c07a87b50016 0x59c3808159022a)))) (q (q (q (w 0x65449a828d0556 0x4425a87530e6e 0x1c020a0c0dd04ea 0x50403d8037036a) (w 0x35c36d40378ea6 0x31432a414181ba 0x1834254863c832b 0x8ae0aa83b0836b)) (q (w 0x1fa43c787e10f86 0x27c40a83c88763 0xa8c00587a50e16 0x16845ce43b18762) (w 0x25ac146826d0c4a 0x1e84079807d031e 0xa8c00587a50e6e 0x23743ec45a18762))) (q (q (w 0x12343f684450e4a 0x115423284c10912 0xf243e18b750986 0x1e043e785970f1e) (w 0x1c040a882a30762 0x1c3a1d8c5a10812 0x205413785811162 0x2c4fa87a50762)) (q (w 0x189410643b18546 0x198c2c088b1054e 0x242222ac3e504de 0x1e84180c3010bd6) (w 0x2c0a312c11f0b43 0x130a32ac70116ea 0x28e12481670146 0x1b6c03a870116ea))))) (q (q (q (q (w 0xec422a81550ea6 0x115603585f90e6e 0x206227ac04b09e9 0x1b6a387c86d149a) (w 0x1b6a39ec07b00ea 0x2823b0c0f701e2 0x128c0a5808b0772 0x1fa412581510fda)) (q (w 0x1c2c0ad811700d6 0x1d8e151875301c2 0x198c0928585182d 0x1cf439083e50342) (w 0x56c08b87630e02 0x1b020d0c0e10e16 0x2eac3ec87ed0afe 0xa8c3a980710492))) (q (q (w 0xf2c53b87ec8d83 0x1b0638586c10e02 0x24741b284eb0f9d 0x1c41dc85a5039a) (w 0x3040a444eb8fd2 0x2ac60e82010802 0x4f421c84a10126 0x1c041ce847708e2)) (q (w 0x92c3d0810309d6 0x56c36087e90342 0x17e407082a30ea6 0x11c457740c18e16) (w 0x3043e1414987c6 0xf242d081188183 0x10ac2fc80e102b6 0x2052060c0c10f86)))) (q (q (q (w 0x384151811f013e 0x3843128118813f 0xc7c50a41a18bf2 0x17a455f87d9045e) (w 0x1c045c085df0bca 0xfc50787cf052a 0x38417282fd008a 0x1e8408180f30bf2)) (q (w 0x1d4c07a87b50fda 0xe427b40458182 0x24bc0cc83030fb2 0xf4c2f382950822) (w 0x10042ee85e30bd6 0x1e842fc80e1008a 0x39c07a87b50fda 0x121201cc1a1013e))) (q (q (w 0xff402383e3010e 0xc0c41c40458802 0x179c1f18411027a 0x2842023c5fb07a6) (w 0x10f446e40878bf2 0x11c40580870882 0x1f3c55f8b810fb2 0x11417c82fd007e)) (q (w 0xaac14281670e02 0x3d43da87ed0072 0x39c07981030f42 0x1d4c25a85f901c2) (w 0xe60d080c1013e 0xf9433181251421 0x55c051403f8bf2 0xfc39e870116ea))))))) (q (q (q (q (q (q (w 0x38401c811700d6 0x27c0608753096a 0x10c423287328073 0x20ca01fc4c30982) (w 0xfc1d983ab07f2 0x1f8416882b313aa 0x9240a780c10f1e 0x1c0407083b10ea6)) (q (w 0x1fb201cc03902b2 0xe601c87b50276 0x1a1c037823f1755 0x165c2bd86cd0cae) (w 0x15d41c5863f0ca2 0x150c28689071466 0x1f64022c30b034e 0x1e3c3f087ed0bf6))) (q (q (w 0x30421387b5096a 0x11e01c82a30ea6 0x1c02022c4b50089 0xba409e8a0f0126) (w 0x5f40e3408786ae 0x103c5db865f053e 0x27e1ed848b0f0a 0x12341d283050719)) (q (w 0x1f3c043809f1066 0x15e42bf856b0a4a 0x1fb43a9878f0fd2 0x1a4436b87d90116) (w 0x194416d40878fc2 0x1784043859716f2 0x2224107868f0c1a 0x1fb425a87d911ba)))) (q (q (q (w 0x2ea2043c7e10e6e 0x1fa404680930afe 0x21c124824b0e02 0x1f6446e85e1012a) (w 0x1f840a587ed008a 0x1d4c3da84b50f1e 0x109c0888107008e 0x11601c82a30182)) (q (w 0x2e9425f83a50e5d 0xd5c0aa89d5007e 0x1fb425884a9027a 0xa8c3a980450912) (w 0x1ed4060878f0fc2 0x2dd2022c039084e 0x45401f804782b2 0xdc3d0845513aa))) (q (q (w 0x1f841d881550ea6 0x109c3da80e10f1e 0xe601c80c1008a 0x281a01fc6110d15) (w 0x3740ca86db07a6 0x1fa412787011622 0x8f40fa81eb0a56 0x1e9400587b501ea)) (q (w 0x148440a81910072 0x2fc453784c2808b 0xf5c2308155090e 0x2c3c787e1032a) (w 0x452043c0390f4a 0x2054022828d0f1a 0x1ed407a85210322 0x11601c87a50016))))) (q (q (q (q (w 0x13044cb8a6b101d 0x1140ab86410cce 0x21c588870116ea 0x1e3c3f089e701ea) (w 0xe43d2800b0f6a 0x265c5358c44808b 0x1d4c3c787e10c82 0x22e01c87a50cce)) (q (w 0xfa433181230fed 0x56428e409584de 0x11441c48128813f 0x130c0e580a10662) (w 0x1c045ba824900e2 0x17dc04a86db013e 0x1d4c333808b09ce 0x3d42fe8045006e))) (q (q (w 0xe43d2800b0f6a 0x1ed201bc08702aa 0xe43d2800b01ea 0x21e2e88a52808b) (w 0x1072045c5d516bd 0x198c14985cf027e 0x1ed408d881504de 0x22c01c87a50016)) (q (w 0x2c3da80f50546 0x205204ac0390f4a 0x1ed404a811f15b6 0xa8c01c87a50016) (w 0x2dd42908730812b 0x1e94035807f102a 0x2c3da81e30072 0x28615180390f4a)))) (q (q (q (w 0x53c5888b751321 0xa8c05080390f4a 0x1f0c05081010147 0x2c3da80950852) (w 0x28a04ac0390f4a 0x1e9400587b50ec2 0x28604a818f0072 0x2843e184290169)) (q (w 0x1ed404a818f0ec2 0xe43d282a30016 0x53c02384c2812b 0x11e01c87a508c2) (w 0x42c02387d50f85 0x37406b86db0546 0xdc3e14047812a 0x1d84023811d0852))) (q (q (w 0x35c40a82a301ba 0x1e9400587b5012a 0xf6414b40378072 0xdc3f6404787ae) (w 0xfdc02383f2806f 0x10a423087c2808f 0x1e9400587b5023a 0x8e419540958072)) (q (w 0xd5c1d682e7027a 0x3ea050c00b0f6a 0x23404881b7173e 0x2f7c03887d90e02) (w 0xe2c1c086410662 0x1fb43a98bf7070a 0x1ed407a814b006e 0x122401c87a50016)))))) (q (q (q (q (q (w 0x108c2d4885a8147 0x157c190810f1036 0x2443f481b7173e 0x2e645ba83b5011a) (w 0x11444cb813d0c82 0x28c407842f07ae 0x3d4011814b0142 0x17f43c787e10912)) (q (w 0xdc3f6800b0f6a 0x2863e180390f4a 0x28401c84870f49 0xfa440040a18f86) (w 0x2eaa051c42901e2 0x45c363806b0496 0xc5c0a086390fb2 0xdc3a98b21072e))) (q (q (w 0x20042f1893b0936 0x2842fe8429008a 0x1e9400587b50fda 0xfac3e740b58072) (w 0x1ac39e8081153e 0x28c01b811700b2 0x24ec18188010bce 0x89c05a813d1722)) (q (w 0x1fb424d85fd008a 0x1e9400587b50852 0x140201bc0a10072 0x1f3c1728095050e) (w 0x1d9c1fa83f300ba 0x24ec01b80c50282 0x20042f383d30baa 0x89c05a813d1722)))) (q (q (q (w 0x1fb424d85fd008a 0x1e9400587b50852 0x195201bc0a10072 0x56c0ac87c308c2) (w 0xde01c87a5006e 0xe60ad84a304a5 0x1924253833d04a5 0x187439c861e808b)) (q (w 0xe3c1be875700bb 0x12bc31c4081889e 0x28617c83fc812b 0x2f9205ac3a50981) (w 0x30636583430aae 0x190a078c5f51579 0x3ee2f183d3152a 0x40621185170c85))) (q (q (w 0xb62085c6070ca1 0x43e2618ac9074a 0x119c15b82d90985 0xa8452a850a8223) (w 0x4a62e583d30b8e 0x16e20a0c5510481 0x123436741958abe 0x122c08841a18ebe)) (q (w 0x1dac3ab815516a6 0x6843af84070fc6 0x72e0aa81108343 0x6843ae832d0289) (w 0xe0408841458ebe 0xadc088c62f0986 0x1d5c123876b03c7 0xcb43ad8461028a))))) (q (q (q (q (w 0x5163af81a10eba 0x11840a288850ed1 0x1d74196875b0ebe 0x5163af81550342) (w 0x1160a2842b0089 0x1d7424d842904a5 0x1924022875b0016 0x1160a2815b028a)) (q (w 0x1db205cc0b90289 0x4c3b44045808a 0xff41b38c07008a 0x1d74005875b0032) (w 0x1f8c3b5814502da 0x51200cc0450ed2 0x4c471416d83ae 0x1143b48c0702da))) (q (q (w 0x6406f80d90de2 0x4e3ae800b0eb6 0x51400983c701c9 0x1143b487e30ed6) (w 0x57404084d48027 0x1f8c3b58769056e 0x5143ae800b0eb6 0x51425180450026)) (q (w 0x1f8c225876a8027 0x4c37680450ed2 0x1d74005875b0856 0xe2009c76d028a) (w 0x1043ad40198172 0x1143b48013065a 0x1dac32380188027 0x4e3b681450026)))) (q (q (q (w 0x1ea200cc15b0cd1 0xe4404b4039890e 0x2ac052836d079a 0x243a020c08d00ea) (w 0x23545144045893e 0x1e24040c47308f6 0xde43d640978c0e 0x11cc23d8a288173)) (q (w 0x5161af889881cb 0x5b624a849f1451 0x68627285250501 0x26c2100c1a71705) (w 0x1a4458542278a5e 0x8e6325884a845f 0x45c08c807f0549 0x91e01986368483))) (q (q (w 0xdea129c3b516c5 0xf8458383e701b2 0x28623b80a08503 0x4a131c0f704c5) (w 0x3fc18042858e4a 0x1e8a07fc5f9020a 0x1caa143c0330016 0x6ac1504297889e)) (q (w 0x129400641ab84ce 0xa1c3f4400d8bfa 0xb6e33e881e85b3 0x1edc173c00b0f4d) (w 0x1eb4005879c85f3 0xc7e00587988603 0x1eaa190c7cb0f51 0x38c010432d848e)))))))) (q (q (q (q (q (q (q (w 0xbee17d801681c7 0x9ec19ec5c51515 0x7de14b81f686db 0x20ca14bc54910dd) (w 0x122c60f438591da 0x3ac016865e8713 0x9e413d8b890d1e 0x99c00182a11466)) (q (w 0xe3e07b837a871b 0x21f413e81a505a9 0x92c0018267055a 0x11e458c84dc84fb) (w 0x842c881388723 0x11ec23c8017003a 0x2d941c78a128757 0xec64bd8012871f))) (q (q (w 0x15244538171052d 0xf262f38a308767 0x31621f3c2eb0e85 0xadc3a943f3802e) (w 0x29c110808887f3 0x7431140898156 0x13dc20d42218042 0xaac482442f8c42)) (q (w 0xbac54e83c3122e 0xfce00e83f28787 0x186a071c27101c5 0x2a02138c2bb0572) (w 0xae62cf85a506b6 0xfea220c1a70ff5 0xd245e94455982e 0x15242a788e08693)))) (q (q (q (w 0x2ddc2a986a689d7 0x31c0668b490cb2 0x257430f85c30c06 0x99c15e8b170c3a) (w 0x18741bf88d889ef 0x1d0a28bc2bd09ee 0x12c45fe452f91f2 0x17442f184008aaf)) (q (w 0x137424f84ca8ad7 0x125426b457989b6 0x15e41df84cb0d62 0x18bc2474579894e) (w 0xf844018754891f 0x184c1fc457b884e 0x8e61e282388b23 0x2d22d0c4af12a5))) (q (q (w 0x5645b340b5891a 0xd3c25280b68b53 0x9be1378012816f 0x28205fc5f5017d) (w 0x1e7a050c42b01be 0x28fa1a7c7e10066 0x8541688a8b0422 0xf1c6084215855a)) (q (w 0x62e0c580128b73 0x4a147c28f0025 0xa4400942938526 0x38607080128523) (w 0x4a14ac2950025 0x35c009428d851a 0x37606e801281af 0x4a2eac5f30025))))) (q (q (q (q (w 0x17dc00945f38bf2 0xa8e15180128bef 0x4a0c7c18f0025 0x9b400942838506) (w 0xb06160801284db 0x4a0c8c1910025 0x6640094197832e 0xa9613a82a48333)) (q (w 0x4a0cdc2750335 0x24c400942c38586 0x184649b80128bf3 0x4a310c91f0025) (w 0xa7400946238dd2 0x18964a28012853b 0x4a31bc9330025 0x1cd40094641926a))) (q (q (w 0x195e4fa80128cab 0x4a33ec7210025 0x2bbc0094085810a 0x1b365ae80128d83) (w 0x4a354c6a90025 0x2bdc00946638cc6 0xcee19d80128d9f 0x4a290c5210025)) (q (w 0x2b6c00944098812 0x1ba655480128daf 0x4a376ca590025 0x26a400946f1972e) (w 0x97e12f80128e17 0x4a210c4210025 0x226c00947219612 0x1cbe42180128e4b)))) (q (q (q (w 0x2b7a398cbc70025 0x2d54009473584ea 0x16c613a85b08e6f 0x4a0b4c27502d1) (w 0x1854009412b8256 0xa2e14580128c2b 0x5922c0c5810025 0xfac009416584ea)) (q (w 0x1136226801287d7 0x4a00dc01b0025 0x524009416f82de 0x7760ee80128293) (w 0x4a01bc0370025 0x22c0094087810e 0x42608480128117 0x9022c7c58f0025))) (q (q (w 0x3fc009424184ea 0x6860d0801281ff 0x218a009c3c30025 0x13f213ac2f3109a) (w 0xbce2af85bf06ce 0x18fa1e1c9a30e31 0x42e2fd86430216 0x12f227bc46709ed)) (q (w 0x14f427b848d0a2e 0xaf400184670c3a 0x183c13685ec897b 0xe0c43a883289ef) (w 0xe0e2a4816110fe 0x10941f085f508a9 0x100c1ba8500884b 0xa0e17b85eb0506)))))) (q (q (q (q (q (w 0xdd65948b350cbd 0x15242a88be30d65 0x145e06f88c688ab 0xa322dfcc0f0f4d) (w 0x4622f6c0dd0546 0x129431c47198d52 0x16ea31cc5fd0c1a 0x57c374425784ae)) (q (w 0x173c2ef82928e7b 0x1d6e1b287b28eaf 0x28c23aec8050231 0xfbc57a475f87ca) (w 0xfbe22f88a10562 0x1d863a28265131d 0x280a3b1c1730525 0x1d9658b861f0a92))) (q (q (w 0x201422782fd0de1 0x1c8c1da81150986 0x1d140c885210116 0x1da607081551316) (w 0x191400f8c470539 0x22143d9476b8e36 0x11d423e8a290ed6 0x23823b5c155089e)) (q (w 0x1a74351855b1326 0x10c460582b308ca 0xed455387690986 0x5543b586050f66) (w 0x1e5c3b987af0c26 0x305437a446589ce 0x6643b4c6e1013e 0x384146858102e6)))) (q (q (q (w 0x1ea40b386f48ed7 0x38408c815b02b2 0x12ca3b6c76b0556 0x8ec0a584650b12) (w 0x83416387b30122 0x49411e824b0346 0x198c0e681c9054e 0x454370806b07ca)) (q (w 0x59c37a81590a3a 0x20143b6842b0f52 0x1c6c0b982250332 0x1dac15580e107da) (w 0x10ac28787a8824b 0x113c44f87a8844b 0x4641ff814f02b6 0x27c37a8249044a))) (q (q (w 0xb1a11dc8050dc2 0x4ac378822d0c56 0x9b4137823b05fa 0x494320808b0526) (w 0x3842fb876b0556 0x8b43158570824b 0xbf409586f10e4a 0x190414982830116)) (q (w 0xa7211dc5f70322 0x8943da823d035a 0x1bd40ad87a91626 0x1b8458881150236) (w 0xaac391823b100a 0x1d140c880850a42 0x496070871b024a 0x1da20d6c1991009))))) (q (q (q (q (w 0xa440b9819904de 0x89615585f7051a 0x75c07288210f6d 0x1c437a8aab085a) (w 0x163c1558173039a 0x22211dc2b70f6a 0x12ac318856909a2 0x2aac21681d701ca)) (q (w 0x3960ac8711011a 0x1d6c5d587f90f59 0x179407286f500e2 0xaac2fb823b051e) (w 0x37406b858f024a 0x8ee11282b70f6a 0x2aac141cb5b0859 0x1ecc37a8711011a))) (q (q (w 0x8ec11e824b0492 0x494112858f01ae 0x1b2c5d18046844b 0x93c34885a50aee) (w 0x39437a83b9167e 0x1eb43d982b30f6a 0x149c29582b70092 0x205c062858f0bca)) (q (w 0x148431b828f0bda 0x8943a28191010a 0x17dc27387af0556 0x1eca042c1250f2e) (w 0x8f412781f50a56 0x89642387b681cb 0x55437a87a9011a 0x8ee168814f02a2)))) (q (q (q (w 0x2ac02084c50295 0x17c29581591556 0x3940f581f50dea 0x163c402823b047a) (w 0x1c8c0c8808501ba 0x534204405f8a42 0x3940f586f50346 0x9942908723047a)) (q (w 0x6442fb805f0526 0x9644e981ea8157 0x39459986f481cb 0x1c8c042871b01ce) (w 0xa4c13682650a42 0x2ac0c885f700be 0x39442b811481cb 0x1c8c042805f0156))) (q (q (w 0x44402405f8a42 0x1ed406488f08157 0x83c16182731652 0x1c6c3d787b70972) (w 0x1eb413687450ee6 0x99415081a30ec2 0x39c3cb86e1004a 0x19043ab8087051a)) (q (w 0x17c055858f0526 0xa4c13785f7024a 0x6b42fb80ab0b1e 0x72413787628157) (w 0x39608a806b0e22 0x23455580750505 0x1eb40d380e50b1e 0x1edc0ac855703ce))))))) (q (q (q (q (q (q (w 0x8f412487b30dea 0x4942fb82d11316 0x2ac02f8745010a 0x55411287a8810b) (w 0x3960a780ab011a 0xa4c0b982cd0399 0x454035871104de 0x53c02f87450bee)) (q (w 0x3942c7405f8156 0x1bd202fc08500be 0x17e042805f02a2 0x2161a283c10111) (w 0x1d143a383f9021d 0x39623c83208157 0x43e1f283e307e5 0x4962b0819709f9))) (q (q (w 0x242a0a6c5db1455 0x6b630f861d0b32 0x15dc18888e90819 0x2ac3a941cd891a) (w 0x119c3a381550e7e 0x1aba055c4b50ea6 0x56c2bc42258016 0x22211dc7550c92)) (q (w 0x57c06f8075011e 0xf041a287070992 0x103c2a98a008113 0x187c3a4808f8c06) (w 0xfe43a0861d1152 0xcc25a873f0e9a 0x15ec3a2822506fa 0x2241fe844f01ce)))) (q (q (q (w 0x2140538c1d007a 0x57c04483c1022e 0x1ec5498584807b 0x235201ec093007a) (w 0x1d443aa80898c92 0x15ec3a282250896 0x2df201ec03d0dd6 0xcac19983050052)) (q (w 0x17d408783fb05ca 0x9a43758749078e 0x112c237845b0a92 0x23141b6827f04f6) (w 0x16444b180e10092 0x132c39f874d018a 0x17d43a440498746 0x43c0a483ff154a))) (q (q (w 0xff417283670442 0xf43a884cb0092 0x15ec3a282250476 0x1354251864c8093) (w 0xf4265815f09ba 0x112c37580330092 0x1d442bd8745044a 0x2aa01ec42b0476)) (q (w 0xf43a38033080e 0xcbc17288de807b 0x45c18185cf00d6 0xf42bd87448093) (w 0x9e410c859e807b 0x1d0a055c2ad048a 0x2a82087c03d090e 0x1adc24042258bc6))))) (q (q (q (q (w 0x11b4435423b807a 0x9a631e8601048b 0xf43a1823b0ea6 0x1ac2141c49b0bfa) (w 0x10a40af80b70d36 0x10a40af86b90bfa 0x126c3a9844b0dd6 0xa0c05bc6490ea2)) (q (w 0x1d1c3aa823b0a0a 0xf429742c3821e 0x1d0c161847e859b 0x1e1c35842c3807a) (w 0x14942bf86170c92 0x1d0c00587450176 0x117c5714311807a 0x1d4c3a3803d0e86))) (q (q (w 0x1d2c3aa86050622 0x3d400643118586 0x126c1c784d50872 0x120421487070eaa) (w 0x1d44129874702be 0x1d0c161874b0622 0xc443a884cd007a 0x94e11d8754801b)) (q (w 0x343a9810f0e8e 0x151c43c8af4801b 0x2de4261859d059e 0x1d542bf8751076a) (w 0x117c27283ef0bee 0x15d401e87430ea6 0x18645068754821f 0xb9445287508587)))) (q (q (q (w 0xb0c2a384f903ba 0x146418183ef0bee 0x13940068489021e 0x1d0c3a9845f0bfe) (w 0x5a414e410f807a 0xed42ce85470c66 0x15fc2c6897f0ea2 0x122438385750eaa)) (q (w 0x12d42ff84e5001a 0x42a0b4c10f0bde 0x3424487550c0a 0x43e25a810f02d2) (w 0x12243aa82250e09 0x6dc3a385ff001a 0x139428d8ba1021e 0x23e43a941698bfe))) (q (q (w 0xf43a185f70bde 0x8962d88558836f 0x7f42ce85470e69 0x1a6c26a85950746) (w 0x10a459f86eb02be 0x1d4c11d82250ea2 0x13940068489059a 0x5a42ba810f0e8e)) (q (w 0xb944de4225836e 0x6640af84ff09aa 0x10bc1c786eb0606 0x15fc3a88429167e) (w 0x15d40db82250eaa 0x1c1c087874702d2 0x17fc272800d0912 0x23d421c84d4821f)))))) (q (q (q (q (q (w 0x1c1c214815f071e 0x14942ff800d0912 0x3dc0344169821e 0xfa4368807500d3) (w 0xfac226820d09ee 0x1d5438383cd06ce 0x28e436841b78a8e 0x83427b83e9082a)) (q (w 0x16742a38501032e 0x1bac0b48747076a 0x16343a88575167e 0x17fc28985150eaa) (w 0x1224383838f09ca 0x8960878525001a 0x89417286e703fd 0x1d1c5bc823d076a))) (q (q (w 0x144c59f86eb02d2 0xf408785250ea2 0xdcc05641ff8aea 0x7fc0cc807b0a02) (w 0x2de40db8547047a 0x5a43a383b50b3a 0xf42ba8b3f0dd6 0x1d542c6858b0ea2)) (q (w 0x43c29285130a2a 0x2642056c4e50bfe 0x1d1c1da80ad029e 0x144c59f86eb02d2) (w 0x43c29287510aea 0x1d0a056c03d0e86 0x1d441da803d1322 0x5a60aa810f0a4a)))) (q (q (q (w 0xe3c06e807b0cd1 0x5640b487470852 0x149400684890e0e 0x12d40854169821e) (w 0xc5c1f583d0836f 0x14440ad838f09aa 0x151c0db87470852 0x1bac46483b90b4a)) (q (w 0x122438380ad02d2 0x14943a884e5001a 0x1d0c56c8755021e 0x2b642fb40ad807a) (w 0x2b601e8743015a 0x34456885cb0439 0xe045f68696821f 0x114422e880e82d3))) (q (q (w 0x203c1fc862e836f 0x7fe3a9873f0e9a 0x1d4c0ff83390395 0x72e203800d0e7e) (w 0x72c3028ab50ea1 0x1cfc3a681b70eaa 0xf43a18407001a 0x167426f8a70836f)) (q (w 0x1d442988aad17ee 0x2b43a585ef0c0a 0xe94006838b0eaa 0x117c5cc400d836e) (w 0x6dc1d2800d0ea6 0x1d1a006c03d0e86 0x2dc3aa800d0506 0x1d5400687470476))))) (q (q (q (q (w 0xf43a1847f015a 0xf41448742801b 0xb82056c00d089e 0x1642a385010332) (w 0x56c30f82e50bce 0x126c05188ab1006 0x31421485910eaa 0x1c1c47c85f7015a)) (q (w 0x2c3a2800d089e 0x52a02cc03d0e86 0x94c3a9406180c2 0x184c241405980b2) (w 0x2b601e8059001a 0x24b405bca690539 0x130c1da87510c8a 0x34227870702aa))) (q (q (w 0x1d4c30380590e8e 0x2b400587450bfa 0xb1202cc03d0e86 0xf43a180d1055e) (w 0x1d54006844f00b2 0x1660698274801b 0x2a7a056c2770415 0x207c0008029062a)) (q (w 0xd0c346867f0d42 0x62e38ac307ae 0x346199837f153d 0x34e203803d0901) (w 0xfe40dbc46d1155 0x1d143aa89990ea6 0x343a483e701a6 0x2ad20e5c03d0e86)))) (q (q (q (w 0xf43a181ff88c2 0x215210ec1cb0ea2 0x343a4875307f2 0x1d4c23681cb0ea2) (w 0x1d1c35b803d0e86 0x1d540698745043a 0xf623983aa801b 0x1f22069c47b107d)) (q (w 0xe4c47241cb90ca 0xc1ba868e843b 0x8ee0bb820a844b 0xa34137818f0c11) (w 0xa8c2ea86a90522 0x15b42b142538016 0x2c129809d03ae 0xec42638620813b))) (q (q (w 0x20843d3427585d6 0x75c01e42778baa 0x94c04e87a304ee 0x193c15182750f2e) (w 0x18c42f186c0813b 0x2762ea809d08f2 0x27604e864705f1 0xa8c30a85eb0d81)) (q (w 0x1c2a04ec09d08f2 0x18fc402852d046e 0x128c573894715ca 0x94e0ad87b70c8e) (w 0x9341a484d10dd1 0x54129829c849b 0xf41264253813a 0xf041e385b9050e))))))))) (q (q (q (q (q (q (q (q (w 0x244052816316b6 0xcc379807f04b2 0xa7415182c10baa 0x53c0a8803d8016) (w 0x128c5728286814b 0xf417c824f0c8e 0xcc00a829d02b6 0x94c05282ab05a2)) (q (w 0x2a5a01ec09d002a 0xbac2d58797171e 0x1dec3db409d85ca 0x29416a8796814b) (w 0x2744f5854715fa 0x2e2400184e1017a 0x1ebc196803d04ce 0x28a447d87b6813b))) (q (q (w 0x29626780a506e2 0x99c00280b11139 0x2c1c1f180a4800b 0x2b643cb842b152e) (w 0xf41338afd018a 0xf74497409d813a 0x2960018593053e 0x2940b1c5bf099d)) (q (w 0x2e24436838d0306 0x184c1a7803304ce 0xcb404e82af0016 0xdbc619403d807a) (w 0x17c423c856f0c62 0xcb45c08162813b 0x58e005803d001a 0x9f44f689cf0449)))) (q (q (q (w 0x2b402c87590196 0x2dcc1018b89186a 0xbac3d7800d04ce 0x9cc0298a9e80b3) (w 0x224c1ba865f038a 0x4c409b89d50416 0x33c06480030566 0x1edc0408736815b)) (q (w 0x184c02c87b30c96 0x89202cc03d065a 0x262c12581330476 0x32406780ad00b2) (w 0x1ebc01e832d001a 0x2060e280d080b3 0x5dc112824b1396 0xf5c5638ac309da))) (q (q (w 0x1d9c1fb85c707b2 0x1ebc3cb82eb00b2 0xcb4309800302c6 0x16600a803d001a) (w 0x9243d98c430de9 0x1e3404e40ad8496 0x276215864b1856 0x56c1c886470f6d)) (q (w 0x10ac01980ad013a 0xf601e800d00b2 0x16600580330b7d 0xbe42ba864715d1) (w 0x164267830b0a1a 0x56402040598066 0x231426989c48083 0x2b643d2409d8562))))) (q (q (q (q (w 0x99c58b809c815b 0x146c4a0851e813b 0x5c17d8aa28263 0x80e22586f282c7) (w 0x18b211dc3b910c1 0x1eda126c6070c8e 0x1c9a04bc64b012e 0x25c01e425385d6)) (q (w 0x7d60fa800c84b3 0x1a3a139c1090f71 0x9d6064865f057e 0xa4a0c8c1910019) (w 0x12fa13bc0d704de 0x280213ec667101e 0x1874206845b08de 0x142c2bb85c10b8e))) (q (q (w 0xa0e0d3830b17be 0x3203cc0790019 0x2c6c3e241f183e2 0x1ee4181830b0f76) (w 0x714112428782f6 0x194c144c6990dbe 0x5ec143841101d2 0x26c43de800302f2)) (q (w 0x1c3a148c2670e12 0x99c4d887bd0006 0x194c14382888567 0x5e40bd829107ba) (w 0x2c4d887090566 0xa1e13387bd0006 0x25630385fd0129 0xa2637a800b0de5)))) (q (q (q (w 0x26ba069c64b01a5 0x5416e42918c0e 0xb0e23386e48567 0xacc2138b2311bd) (w 0x1b82162c6db0be2 0x1b6c16282cd8066 0xb1430882cc858b 0x1a22162c6db0566)) (q (w 0xd3a166c5fd01ea 0x126c0b642d58016 0x59629e816482db 0x3fa117c53d045d) (w 0xd1405f40ff8206 0x40e0ae8416817f 0xa020aec5ef0a0d 0x541c742818856))) (q (q (w 0xbee2fe85a085bb 0xe72188c53713ed 0x14e41a5431582be 0xce6158836c8667) (w 0x4c21a2c53708a9 0x17ec08041318bf6 0x3ee2ee80fa8203 0x321a4c0030ce5)) (q (w 0x62c006425b84b6 0xd2e295800c8317 0x321a7c5270019 0x97400643678a52) (w 0x95612a800c84bb 0x320e9c1d30019 0x1f4006407f80fe 0x1de03b800c80fb)))))) (q (q (q (q (q (w 0x320c7c18f0019 0x6bc00641e983d2 0x6c60d8800c835f 0x320d9c1b30019) (w 0x64c006418d831a 0x7660ec800c8327 0x320f0c1e10019 0xa8c00641d183a2)) (q (w 0x7b60f6800c8547 0x320f5c1eb0019 0x7bc00641f383e6 0x66e0df819a801b) (w 0x14c20f7c1bf04c1 0x6fc1524261837e 0xa962cb8364837f 0xd4c09c854506f5))) (q (q (w 0x1b6c00a8347069a 0xb3436e4139858a 0x13fa162c2e105be 0x66a1b2c5f70322) (w 0x66e27f84f90452 0x8a61a585f509fd 0x1ff41b6c4850515 0x17e21b7c6130856)) (q (w 0xacc09c836f0ffa 0xd4c1a382e102e6 0xcf4335416b82d6 0x2c121b7c547067b) (w 0x25740c181810162 0x5c41a8437390da 0x1b8430184271066 0x1b0c169892f0b9a)))) (q (q (q (w 0xdd609c84e114ea 0xdd21bfc4671151 0x60436182d306e6 0x2574436837f018a) (w 0x4e42708267017a 0xacc1b686e5055e 0xd4c1a382e10c26 0xac457c436d8272)) (q (w 0x2f6c2e08a33091a 0x150c18589ad034e 0x5cc1b7437384ce 0x17d41a5822909f2) (w 0x4e417182b306f6 0xdb405986e28453 0x2ce16f82e306f6 0x1b4c25a836d0dc5))) (q (q (w 0x2cc36e42df8452 0x1b4c1bd82df06ce 0x1b8a059c4b50452 0x1924052856b0242) (w 0x26cc5c480c50946 0x1b0c1338af3071a 0x4e415e82b306f6 0x10ac40485410dc2)) (q (w 0xd4c1a680b30dca 0x8a43698015068e 0x8a615e81f68167 0xb7e37080150589) (w 0x7dc395842b0585 0xb4c1b941f78272 0x66c29286e30d86 0xdec17182b30bea))))) (q (q (q (q (w 0xb0e16f81390166 0x9ec531817912f9 0x100415e80c504fe 0xc2c16186e50856) (w 0x149400a86e305c2 0x1b0c16985f50336 0x4e417182b306f6 0x7da0cdc2df0166)) (q (w 0x66c3698139057a 0x1c5c14540b38166 0xb841a383530802 0x2cc2f980e1002a) (w 0x2ce09c86130566 0x4e617582b715e9 0x54162800b0dc1 0x12fa059c0b30db2))) (q (q (w 0x17cc14a419b83c6 0x7de2c6810a83c7 0xa2e12d82550419 0x14e15080531609) (w 0x2ca159c08b0805 0xb40c342bd80f2 0x1ee454d87c0830f 0x3cc07780b28587)) (q (w 0xb4e2f585f8858b 0x53c25780f50b65 0xb7e3e0824b05a2 0x2f7c170c5751385) (w 0x257406283b285c7 0x13940c988be868f 0x18420d4353869e 0xdb617e861080c3)))) (q (q (q (w 0xa321b7c0dd0c49 0xa4a1b9c0dd031e 0xa8c33e826f0322 0x26ac0f843758be6) (w 0x96c0fa437f83ea 0xe3e1ad8a0084b7 0xc7a1c8c06f0391 0xbc40c439381c2)) (q (w 0x174c518439d8062 0x2cc1f28b9f0262 0x1a7c0b8819c8757 0xc2c3308331065e) (w 0x2bc1d587bb0a86 0x1e403e81130166 0x1f143bb800d00d6 0x1e641338b8f0562))) (q (q (w 0x2bcc01681730016 0xc843e182a30ffa 0x2e24052419d880e 0xd9c3dc87bb071a) (w 0x2bcc016819d0696 0xa8c15882670ffa 0x101c19087c30f7a 0x10fc36a8444833b)) (q (w 0x1ac198832f079e 0xeae185817303d6 0x1f40f082770165 0xa6405241e180f2) (w 0x278c17785550533 0x248c53a83ab1082 0xd9c3dc87bb09c2 0x165c3de87770696))))))) (q (q (q (q (q (q (w 0x2c20383210f86 0x1c4c06143ab833a 0x9bc2c0818b020a 0x2cc3fe83e506ea) (w 0x1e403e81731852 0x6741d581f303da 0xc843e1800b0f32 0x17cc18f40c3880e)) (q (w 0x1f40e880b304ee 0x248c3dd410580f2 0x6761a583670f72 0x5ac09f83e50cc5) (w 0x248c3dd81b311ba 0x1ee40c78b61085a 0xe4c0d182850322 0xc843e181730ffa))) (q (q (w 0x46c08a87c5080e 0x1ff41c9818f16c2 0xc843e181f502e6 0x90c0cf413f880e) (w 0x19d41c680eb16ee 0x41437b82b104ce 0x1ef43bb813f00fe 0xc843e181a31466)) (q (w 0x4cc10a4105880e 0xe340758b77013a 0xac41338af30cea 0x28cc0ce81050546) (w 0x1ef43bb80c30346 0x27620383210f86 0x101c190819f0f85 0x27412e823d0dee)))) (q (q (q (w 0xc843e18287013b 0x3c33740c3880e 0x257c113800f81aa 0x2e7c0d181059466) (w 0x2c04e87c50eee 0x69c082413f8186 0x2743bb813f0f76 0x115a082c0c30016)) (q (w 0x261c5178a3312be 0x165c3bb894b034e 0x4fe08287b9013a 0x194c27a8a870d1d) (w 0x28cc06a866d0ce2 0x10440a6891481ab 0x2edc1ee80e90912 0x3540d181a5001e))) (q (q (w 0x137c093400f8bf6 0x9c0d184f101ab 0x3c0be895f005e 0x4fc3dd85fb0afe) (w 0x30c00581050f72 0x2743e287bd0eee 0x1efc6248b28801f 0x170c2e383dd0542)) (q (w 0x1f0c3de87770b96 0x197a013c4070642 0xa842e4868f1892 0x1efc0d182271466) (w 0x1ddc2f086010a46 0xc843e1809d0f7a 0x1f142bf85fb080e 0x103c181848911ba))))) (q (q (q (q (w 0x2743e280270822 0x352013c4070642 0x17ec62482ef00de 0x68c1c8402f8afe) (w 0x892017c17d005e 0x1ef451381c702ee 0xbc14f87770cbe 0x1eec01380e901d6)) (q (w 0x2745c0809d0f8a 0xc145fb840c804f 0x180c23786a705ea 0xad430d861f0b86) (w 0x289c0e381890d66 0x197c32c869f0cee 0x1ef43bb86610ca6 0x1f0c519800b044e))) (q (q (w 0x1eea017c4070642 0x30e181830b1636 0x14940d189cd09fd 0xba06acb9f09ca) (w 0x3543dd81a71446 0x17cc04e832f05ca 0x1ee400587990186 0x1eea061c7c5004e)) (q (w 0xbc0d181a7173e 0x9c3dc80c300de 0xc42013c09d0f8a 0xce4462817b06c6) (w 0x9c158827f14c6 0x1f0c2cb809d001e 0x1de2007c4070642 0x1a7c17a8bdd0266)))) (q (q (q (w 0x107c3de87770d22 0x153c00582b11316 0xc843e1800f0f82 0xbe0bc8027880e) (w 0x262c01781330671 0x1f0c158800f0f82 0x2e12017c4070642 0x111c30e87390d2e)) (q (w 0x9a04ec2b11152 0xbc19e827f13fe 0x1f043bb824b013a 0xc843e182b1001e) (w 0x1ff43e14027880e 0x2bca017c4070642 0x1f0c3de821109a6 0x9c01784070642))) (q (q (w 0xb40998764813b 0xac43de826715e6 0x3c3e08027005e 0xc843e1809d1116) (w 0x27c0de4027880e 0xd3c0f086f703d6 0x87c11684fb0896 0xa3432085f703fa)) (q (w 0x7b2017c1910546 0x8cc11b81eb03c2 0x13dc017820d0c76 0x22c3ab80870c82) (w 0x1f1438f81910546 0x3c32887c10f86 0x17dc1c984070642 0x5ba017c7b9004e)))))) (q (q (q (q (q (w 0x21e37b809f058e 0xa9c5b086cf0165 0x27c136816f06de 0xa9437b8393010e) (w 0x9c2fb800b0f32 0x3c3e084070642 0x892043c7b9005e 0x2edc3728551004a)) (q (w 0x15d424483e50b3e 0x17ec5d788dd0a66 0x10415b82830f76 0x814307826d03de) (w 0x92c32887bd0eee 0x2c3cc82a50dee 0xc843e180270bee 0xbc00787c1080e))) (q (q (w 0x78a020c7c50f72 0x29a04ec199058e 0x17e41b483770226 0x16343dd40a78806) (w 0x178c1e9863b0fde 0x12a460b80a70bba 0x16cc2ab848909d2 0x1f140ac83930ca2)) (q (w 0x1e6415286f70122 0xc8401385f70016 0xbc00787c1080e 0xb4c04e40918f72) (w 0x2440838b6105fa 0xe4c38f8041041a 0xc84013800b0f32 0x10604387b9080e)))) (q (q (q (w 0xe6c2748c170899 0x17a431e863b036a 0x1ee402085df0bca 0x1944013800b0f32) (w 0x101c19087c5001e 0x305c5b08556810f 0x13940da85010256 0x8b414187bb0bf6)) (q (w 0x53c04381e30556 0x1bdc0208197095a 0xbc0058799054a 0x1ee401383930bee) (w 0x1f0c3e287bd0eee 0xc8400786510f82 0x5dc1c14027880e 0xb9422782b30546))) (q (q (w 0xb0c30f860302e6 0x1ef43bb8913052e 0x17cc3e0854909ce 0x9c00587990726) (w 0x101c19087c3001e 0x1ab40528680805f 0x2d240178975071a 0xb0c2e285c30062)) (q (w 0x139c3de8913052e 0x1f0c00787c1004e 0x1f0c15b84070642 0x2dea013c4070642) (w 0x2dc148402f894a 0x25fa018c5d50c0e 0x17f406d8399005e 0x1e6412987b8805f))))) (q (q (q (q (w 0x43c3e18321005e 0x1f0c190802f0f32 0x21041a889c6805f 0x7d2020c4e10c16) (w 0x6bc02d820d0316 0xd9c0d885ae80b7 0x7401080b2810f 0x11ec2398017802e)) (q (w 0x2a4435f86bc803b 0xaa42f0828b09f2 0x157400a882b1532 0x2eaa010c34b0bde) (w 0x772038c0710492 0x64427e40918aba 0x14943c3409d8696 0xd644438230814b))) (q (q (w 0x16c0f640a78afe 0x11c424a84d880b7 0x30e4888016816f 0x35610484a1002d) (w 0x3ae0c6856101e1 0x41603c807d0165 0x2532083c0270f51 0xb44127810f8e9e)) (q (w 0x181c2fe82af0f46 0x14d40aa80f5148a 0xb423387648227 0x1e8c3fe82b115e6) (w 0x4bc13385350f4a 0x2b643cc41138226 0xf0c16841138226 0x93c01a823b161e)))) (q (q (q (w 0x7341da81f902ae 0x14d43ce87a30f2e 0x44c0838003025e 0xbac2ad859c8227) (w 0x203c535838b02d2 0x199c55384c30862 0x49e1da800b0006 0x118459b412b82aa)) (q (w 0x3d42fe894d02b2 0xdc0aa8607095e 0x5a622f8ab4827f 0x56408a80c508a5) (w 0x5a437f80f500fe 0xa8c09f845f161e 0x1a8c01482da827f 0x152c556899712f2))) (q (q (w 0x138430582eb1586 0x1eb43d9805f0f56 0x4bc1518003027e 0xeec087412f8016) (w 0x1e8c3d286570c0e 0x17f452280f500ca 0x43e089812f0f46 0xb44245821b1501)) (q (w 0xd411d8b3f06c2 0x7e45578157049e 0x1e8c1da810f0f2e 0x44c001812f0f3a) (w 0x15d459f86f6821f 0x1f044a689c302b2 0x1ea425780f50bfa 0x9a2097c607004e)))))))) (q (q (q (q (q (q (w 0x9c3d484af0bfa 0x1e640978651006e 0x1062087c113021e 0x18fc2f185d9151a) (w 0x102089c5fd0c7a 0x117c0cd4041932e 0xd2c2be412f806e 0xbac020413f8c8a)) (q (w 0x26643d687ab0cce 0xc2cb8613027e 0x2b6409740418016 0x106001810f0082) (w 0x1eaa097c1650fc1 0x55402041578dda 0x5ae01880168083 0x178417d85a71385))) (q (q (w 0x12bc1b2809d024a 0x10cc21a41258696 0x5be1338b891066 0x66a0bcc999021d) (w 0x5543b7817b88ce 0x5e40c6c7a50313 0x203456441798082 0x91c27089f1088a)) (q (w 0xc2c2cb813f016a 0x6343cb876f02aa 0x1043ce810f02f2 0x1f0c322802e8083) (w 0x280c45681aa816b 0x23e405a413f8d1e 0x22ac1728124816b 0x9cc38f82b708da)))) (q (q (q (w 0x2d41518999006e 0x1043cc800b0f52 0x1adc01b4041821e 0x17e151805e816b) (w 0x2c05a86ef007a 0x201205acad90082 0x31408f811900fa 0x10a4005835502b6)) (q (w 0x2d456c82b70546 0x2f413a410f8082 0x2f606785c50b82 0x1eaa092cbe50571) (w 0xc044dd817980be 0x2c05a810f0f66 0x31400c40b595b2 0x28c214810512ba))) (q (q (w 0x1c62051c2af0033 0x56c07a833f0632 0x5421482a30a22 0x28e02080b50146) (w 0x2efa02cc0590f2d 0xee411d84eb0aa2 0x186c500840a821f 0xebc0d68599101a)) (q (w 0x14342bb810f03f2 0x12d4185876f0f3e 0x1643d2879d0f46 0x2d405187970082) (w 0x28c02c87a5056e 0x1bba051c041016a 0x266401b40b584b2 0x19242148112821f))))) (q (q (q (q (w 0x44e020849b0146 0xbcc00b83bf0b79 0x66e324834b0322 0x9643d581090ddd) (w 0x44c00582a300be 0x676051804115b2 0x19240cfc7f30a19 0x1e7408987970616)) (q (w 0x10602080a3033a 0x28e1ce882512f1 0x882089c5e30831 0x62c12d419d894a) (w 0x6d60a78336835b 0x91415b80bd06a9 0xe142d240bd88da 0x1ad20decbe51166))) (q (q (w 0x7462a481cd856e 0x19e0f8806706fd 0x5a0f6c4a5002d 0x179c16641ef8952) (w 0x2520f9c6ab062e 0xf1400b40958c8a 0x4842f080a70d56 0x7f630b86490936)) (q (w 0x28e00180a30d09 0xa32102c0ef0209 0x64427d88170c4e 0xa3210dc5d509ca) (w 0x13fc40b83711682 0xd3c0c885f709f6 0xb942eb422189ca 0x17dc27d84ff0a8e)))) (q (q (q (w 0x5a113c4e50322 0x36c32280310c72 0x83413682928463 0x6442fb8087102e) (w 0xd9c00a84e50342 0x21c40ce87308343 0x64410d86ab102e 0x6762ea84e5069e)) (q (w 0xa3a10dc1ff0f99 0x29ac000423384da 0x11840aa8bf107e2 0x101c282821b05d6) (w 0xa8c0ce81cb0006 0x8de0208ad9006e 0x166c32f8309115d 0x11641688083039e))) (q (q (w 0x32409b813313da 0x23dc10584f3019e 0x1d9a041c2eb0006 0xc0e780010266) (w 0x4ce235845905d6 0x2cfc0c2867900e5 0x264c18483870a9a 0x3441d38029115e)) (q (w 0x287c000407385d6 0x20c03981331126 0x8dc3e087b905d6 0x72c00184070a0a) (w 0x2b641518037033a 0x1cc00040d18082 0xbac449820b143e 0x1ce1a782268003)))))) (q (q (q (q (q (w 0x1cc151825f0435 0x34422f8ad90082 0x4de23680728267 0x3440c2cad90082) (w 0x1ee41518012833b 0x1f040688ad9033a 0x17ec52040138266 0x15fc118803681a3)) (q (w 0x178438241338bf6 0x4420cec5fb010e 0x43425f828d0556 0x16c03e844902aa) (w 0xa2c106818b035a 0x12bc0f988d3033a 0xd9c00182a301ea 0x4cc2fd857f08be))) (q (q (w 0x1040098ad9002a 0x8c409b87c2821b 0x1042fd8ad90afe 0xa8c0844111802a) (w 0x17ec2bf82310f86 0x2b6400981110f72 0x4e08680150082 0x1ebc3b984610001)) (q (w 0x141400581790f66 0x41c0098ad90082 0xde437740018026 0x602080010026) (w 0x1cc005883d02ad 0x1040098ad908be 0x600981070002 0x4e24d85fb0df9)))) (q (q (q (w 0xc740d9807700d1 0xa84073810080d3 0x9942f285eb0346 0xbfc01d8295001a) (w 0xdc42b88223045a 0x17dc27d84ff102e 0x104272834f0322 0x5415181d4801b)) (q (w 0xee0008ad90082 0x4039cc0f0081 0x1dc0c286ee80ef 0x4040e887aa8203) (w 0xec03b86ef0f66 0x225c0b5403b8016 0x74c0d040778c92 0x185c2fd8b9f0336))) (q (q (w 0x4362a381cc8203 0x5c32483c50b6a 0x1dc37781010ae6 0x15fc1b3861703fa) (w 0x1042fd80150076 0xbfa000c00115b2 0x13ec27c83570326 0x2ac2ce85470ab6)) (q (w 0xed4522810b0aea 0x13941a785ef04ce 0x1e8c3cc804109ce 0x2fda01dc0010f4a) (w 0x203c34883df1342 0x21b411780c70862 0x2bf455384c317e2 0x2e241da8155055e))))) (w 0x1e643b7879f04ce 0xec3cd84070f46 0x43cc81890002 0x77)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,140201960316968),(1,67),(2,32040297594293682069217299),(3,2150183032291505913033475779346436),(4,128108541542441),(5,712789),(6,5172638443254974575345936697294888),(7,132506184319063),(9,1148557008704381143),(10,163),(11,14631420108),(12,9408852905709556637736),(13,76473007717344430653481012),(14,139103322218702),(15,1148557009375502524),(16,633901773564567417596147302440),(17,1148536116372308118),(19,15033172055),(21,14647097636781151133702),(23,77380661380304522873405493),(24,633902378470275652668515172404),(25,16980287575),(26,6510329873),(27,16912449588),(28,1008923970584100949),(29,77077876446512518730784808),(30,139103523578070),(31,3911133129823106547716),(32,140203169316904),(34,77380661380305078804144288),(35,3911124121526621863942),(36,611607669334296373603484221588),(40,47834259169287),(41,262464749196994199849300803588),(43,1108005919353659542),(44,1139534415145893972),(45,4705979597358883394684320961953832),(46,4612194975768050679868),(47,1031441968183803944),(48,8486502191785355509910),(50,8389533793),(51,70126183936239890450153512),(52,1040449721154461736),(56,6912548881),(57,1148557008301621288),(60,9195020328),(62,9195003944),(63,9731907624),(64,30528513247583674531389477),(65,508965038787829796),(66,68009715026025071334457476),(67,9076883578784056729640),(68,140203907621071),(69,950360687451996212),(71,170161622551949545428512888567756608782358),(72,626470506440724837014913581108),(74,1148557009375576279),(75,9335137994716412035158),(76,17047003220),(77,67102983830884593691656326),(78,8892393618947298459688),(79,101165003055239),(80,123709353992325),(81,279805280065803178243910680582),(82,77380144857963515462033613),(83,5192928283823850728894325843427490),(84,222108932980768),(86,138552693194805),(89,9798992004),(90,8892344071106134507606),(91,77380661308244186030014624),(92,9408979020803109339222),(93,1085494519158989007),(94,4612194983466309951554),(95,8892371100950639321293),(96,67793163363561775000773786327532978220),(97,633898146196763218805878522016),(104,77380661366798129219485894),(105,1139543211977056444),(106,77379554494590914934702240),(107,10000425012),(109,1148557009375387855),(110,10000310324),(112,14295408692),(113,74357940935334443680751763),(114,1139532216122646624),(117,8892371100950303449128),(118,33854018603825024171868226),(120,8892393620049025999012),(124,8523395679932774629508),(125,1148548761023864902),(126,50583239294995),(127,959349742952816692),(129,1013430876934627473),(130,9799016488),(131,15034138720),(132,828731057691598900),(134,15905824853),(135,1148550410560045108),(137,9261373532570816012486),(144,9445881521099398504670),(146,2535581007550134876691204516741164),(147,4575301495318488195104),(148,9076798001586788524070),(149,558508483315245141),(150,1324114371378741267),(151,16912310325),(152,77077581330138584218648710),(154,6241558561),(156,68726255525973),(157,17114521813),(158,1135026966690889852),(159,2150190453584401429968608771063812),(160,563012081197359145),(161,46733807747091),(162,68727664648261),(164,123709756710964),(166,140203706310878),(169,65287897883853797883944969),(174,9335137995816192155860),(176,563012083211083817),(177,72846340952475784269037701),(178,8389484597),(179,53330340814865),(180,68727060832341),(182,1148541615004549206),(183,262473817321426603763747536949),(184,534854477731978009061391564837),(189,68725986836512),(195,10773348923201055662101),(198,138552692973652),(199,90718635196456),(200,125905154768936),(202,72846562326921515114274992),(203,125905692565556),(204,125905155432500),(207,9445881507346240954438),(208,609139345632466079587206856744),(213,262474420603564627680506822660),(215,96218475716648),(216,127005338427432),(218,12685025441),(219,68725181546556),(220,504464188275015724),(221,13221568582),(222,309519165960723330214404685868),(223,12415574057),(225,8388943889),(230,8389492821),(234,1040455223410622626),(235,15101190279),(236,101716033871912),(237,7181492262),(238,596759038729724023150615363636),(239,571997517233665424539738456211),(240,9003060547847702609960),(241,7859159749997756579892),(242,17614299425299583302709274226899599426),(243,9408924972111030304974),(244,128105520898088),(245,6789194543930004275240),(246,1148540514956067020),(247,140202699505868),(248,8560118003803140194344),(250,8560118009300698333224),(251,9408920468511067455663),(252,463918595744006160),(253,26911522860),(255,7584096341),(256,60480052076566),(257,954842294229278804),(258,10134560808),(259,477438192128532521),(260,9445746396066469290144),(261,55531511914532),(262,102266259734690),(265,414377900465774601),(266,68723033874464),(270,9076843046387410673871),(272,623994323872435739228702670888),(274,3910925940600546148356),(276,7969952775289411379241),(277,508965038519410754),(279,68177976090668),(280,631425893670518148125462642740),(281,9002857887516893413428),(282,9408920465212465315952),(284,9335137992517187469517),(285,7584186385),(288,7969714098256210960437),(290,8389607509),(294,9408979022453854183644),(298,132503030849576),(299,77380144857966262831407249),(300,1139543211977130070),(304,131957033582633),(305,1040450275608510599),(310,12550823988),(312,563017027187785773),(315,1098979475155214388),(318,2150175606163313081137780237025312),(320,9335133488917090312326),(324,117661972430864),(325,1085469776657268776),(326,846777896022474804),(329,9002839868169239298100),(331,563012082606768164),(332,3911173662219753021444),(333,623995533130310267332200071364),(334,1139514621251829812),(337,12415565864),(338,1099004210743418897),(350,80273543823400),(351,68727060791341),(352,139100906020916),(354,1237124),(362,8322375767),(363,34156065568772145859969028),(364,131949717749847),(366,8855477608954795319428),(367,5192928280498677459061951571656745),(368,1148555358832877679),(369,77078245372386786352349225),(371,17047388247),(376,68726255427661),(380,17047404756),(384,126458200227942),(392,504463088360718380),(393,8389492828),(394,73752777022234574898471045),(397,62128917020713),(406,139103523487844),(409,61029741084716),(410,192420978090061),(412,68726724927508),(413,120960709206068),(416,309517049787010576661472133124),(417,15053020595190753755202),(418,4612194985112154447876),(419,65289853135177458309890101),(420,387322213545590788),(421,132506789388328),(422,932334193106534532),(423,128108608659496),(425,1040457422299242536),(426,68725181480980),(435,132506789404712),(437,9003056068993060839629),(438,1031442526463107124),(441,846777893941313576),(442,7969952787936882098216),(444,140204713058535),(445,131951194325124),(447,70126183868674899044253736),(452,53332421566486),(454,3911164655021572136998),(455,262472306053471627632427253826),(459,1076479072627450006),(460,1148557009375371469),(463,135255031472341),(464,72846562295392469364818062),(468,16107003945),(473,65289853238766847614820412),(477,9335178535351878426641),(478,563003285440143392),(484,73752887734225868176916612),(487,56630687965263),(490,1013430327178862800),(514,9261364524272049627284),(525,999917878962077846),(528,77078356138423477672886324),(530,69219305198682468769243342),(539,14757823148216879308818),(541,68726255476821),(544,62129319518244),(546,277329702366427932968436203586),(549,8389533713),(561,67625804152854),(579,6510329941),(583,12913283854333041557564),(595,77380144799408472895103136),(606,563003285574164520),(615,139103657705574),(625,16912310364),(631,1148557008301678808),(641,13429734148748914237484),(646,60480052453446),(648,15101255878),(651,1031445275444158597),(666,6510256181),(669,127008694264015),(671,9335115478367811158180),(673,6912925703),(685,558506283889164332),(690,74357719601440902302318798),(691,633898146676441616215547707565),(696,1135039063399170220),(697,77078319244940828349309135),(704,959370087072161844),(706,123708950888593),(724,972859992817410181),(726,1108004270018969747),(731,60480052510807),(746,16980549684),(761,16443416628),(763,16443547700),(764,972894631594852404),(770,1148557009375502556),(773,59380540940373),(776,118211795779636),(779,1148550411634614491),(785,9445872477611964604468),(793,76473561182726933536538812),(795,1022420481855488052),(799,140754603065566),(800,1022418281489924148),(810,66498890031600237200572468),(811,134698496589876),(812,1787965337157812228),(813,6241755206),(814,26106216492),(815,1823994134176776196),(818,1013430323420250259),(821,68723033915428),(826,3557081110),(829,3252517),(830,1026939476591665204),(832,3911169134980357218310),(833,3252519),(834,30830043550556200395390980),(835,26374651948),(837,26575978540),(839,27112849452),(840,27448393772),(842,9445872500154771898583),(843,62128782958640),(846,3318085),(849,14942340130748496445506),(850,121504424476732),(851,14610298737421724516418),(852,81922609545268),(854,563012082606710829),(859,140204712927447),(861,3318111),(863,9335137996365679403184),(867,1157565307067269232),(868,1148550411231879313),(870,1139534415213010996),(875,7969961814928219332660),(879,11953940565910712549380),(887,138552828133500),(898,1148555359436914863),(902,626473226744648401480065556512),(906,2535563671553401951530278143426626),(910,9445746397715736666272),(912,631425893485965109305076252724),(916,3726679202636424126496),(918,8449622214436684669076),(919,74659729681894428019818548),(921,1002763471934474052089535889474),(924,4612240023311276949570),(925,56629546786838),(926,8302007711853611884596),(939,1112490274037334068),(942,7969822190144825884758),(943,73752887684684618646315140),(946,20771479608895618989079653221780463620),(954,262463237818372263475991855108),(957,1148557009039925461),(958,3557163040),(962,5839142919),(970,633901773527669425848832401556),(1011,3911101585933816078357),(1015,56631157776466),(1020,1139543212379906212),(1022,8389042212),(1024,9408852906269715611798),(1027,1013428675763421320),(1031,32040039506532928642973762),(1032,15101255751),(1033,1013428673481703560),(1035,73753035317191154599231637),(1043,88255274414892394825711620),(1047,139647976636468),(1048,32040039506532928508690498),(1051,972885833756622981),(1063,1148557008301629628),(1078,4026966052),(1083,4612194985114704920642),(1087,62129655382057),(1092,1148555905367113890),(1094,68727664943149),(1097,55531511914578),(1106,62128917102660),(1107,563009333827764284),(1108,68725651431484),(1113,62129655373872),(1115,140204243271899),(1116,122602056810528),(1129,1148553160883421371),(1133,9445746397715198877729),(1134,9408974522152426143966),(1136,11953940565911384195142),(1143,123314344747336099095494722),(1148,8389304373),(1149,1148557008704381135),(1151,4058770141607484596265),(1152,68727664713788),(1161,563017031214735420),(1164,972878685320429701),(1165,62126970511368),(1166,62126970707985),(1183,68727060865041),(1190,631424986976148929156377477270),(1193,77380661402831873436385442),(1194,138553900974141),(1195,77380661380308377741394082),(1198,4026966036),(1204,139653278244933),(1212,62128917086216),(1215,1153061709319946462),(1217,60480052543529),(1219,60480052568105),(1221,62126433837088),(1222,7584178217),(1226,17046888580),(1227,53332421550148),(1228,140204713058519),(1232,4501460462632102674469),(1233,224857241919541),(1235,1153061699252314153),(1238,56631426072617),(1244,508966137896763471),(1249,1148555359906676951),(1258,222108462686240),(1259,1148557009375445207),(1261,60480052543575),(1262,68725651152941),(1267,138553432137852),(1273,1153061708514517214),(1277,139652406370436),(1281,3911160127781102460932),(1293,262463237449396846306686713860),(1296,9445818460806795624557),(1299,222108462751785),(1300,981902380337037398),(1302,9335151509363249086651),(1303,56631627472937),(1304,73752887684684622807072900),(1306,563017029335531597),(1309,73752444949314401466892296),(1313,1576312102623821902),(1314,122609976639572),(1316,563012082606932016),(1328,56628070391844),(1333,53331616104480),(1340,463924644199129120),(1348,631423777164367615204283351078),(1352,9335137996365948010660),(1355,9335065929974743072916),(1360,135255031472338),(1363,62128917299232),(1366,62129319985231),(1367,56630687957060),(1369,972878685320413319),(1370,7584096348),(1374,9003096605238333579428),(1381,68725651120160),(1382,52232909922324),(1383,14315123789751604518916),(1387,68725986992195),(1388,696373),(1390,1085498917339742412),(1394,1153061708514443439),(1396,140754603065569),(1398,140754603090127),(1401,8389042196),(1402,563003285440069692),(1406,3557179412),(1411,9335065929974743187604),(1414,9076770979996205965462),(1415,6510313489),(1418,9002984002601856114836),(1419,563000534513369133),(1421,1148550411634647238),(1425,1220661),(1429,567041827846159105529970335794),(1433,4026925073),(1438,10000244789),(1441,9076798003793396162695),(1442,62129789599785),(1444,47834259144711),(1446,9261373532570748764310),(1447,9445881505696973373481),(1460,1040455223477985427),(1472,56631627538473),(1476,55528894382125),(1478,119687567288493311217205314),(1482,68726725247027),(1490,3020234784),(1493,56628070391816),(1498,9999712309),(1501,972878685320413331),(1504,46732801286149),(1505,1108007568621101266),(1514,6510051376),(1517,56631157776425),(1519,60480052314153),(1521,19663765548),(1528,6510190624),(1530,62125964075040),(1532,119989097627484737488863255),(1533,141304224686176),(1534,999912927468372113),(1538,62127776047141),(1547,1031444175731146949),(1549,1031441426817859781),(1558,139104395993301),(1562,55529364168745),(1564,56628405936150),(1571,1153061708514320559),(1574,1765472633493430313),(1582,262463237449396847957095129094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1e8c3b7879f0455 0x1e6401d879700ef 0x4b432c403b8002 0x2540c640ab8d06) (w 0xec00087990afe 0x12f43d240958082 0xec3cc804106f2 0xee00080950f2e)) (q (w 0x401d86b700b1 0xec1588018812b 0x170c02886808033 0xac43568913071a) (w 0x4d410a8a0280a3 0x1e8c579802d0eca 0x1e94335879f0562 0x1e7c282805104ce))) (q (q (w 0x643cb87a50f46 0x404a87a50082 0x19ac0288a028033 0xa2c2b3405184ce) (w 0x128c469895701a2 0x185c1b3857f0bf6 0xec00c80958c92 0x45200cc0150082)) (q (w 0x3d40ac80690d52 0x17541dd86f300fe 0x10400c82a30c0e 0x1e640c680010f46) (w 0x1dc3cc403b8002 0xee000803b0f2e 0xa8c214873d05b9 0x1e6c3d1893f0de6)))) (q (q (q (w 0x126c00987a5001a 0x402080190076 0xee039803a801b 0xc141d389b90819) (w 0xbbc3c280ab0d4e 0x229c2e1860305d2 0x8843cd85491226 0x10428282a3056e)) (q (w 0x1e5c00c876f0f3e 0x1e8c01d87a5001a 0x1041bc800d8002 0x60008799031a) (w 0x200cc3790319 0x54020800d012a 0xc0c5a6863c8003 0x17f461c8b4f01ce))) (q (q (w 0x178c18182e2801b 0xee2fe841d0836 0xea034c0cb01f9 0x1de61c807381ce) (w 0x752015c02b0ee9 0x15a412640ab837e 0x2c3d940cb8bde 0x262c0a7894c81a3)) (q (w 0x42e16581268203 0x69c17181290425 0x402088c5fd1756 0x17f425780f50216) (w 0xdc30380010752 0x151c319410b95b2 0xc9c088887f089e 0x3d417181010556))))) (q (q (q (q (w 0x42c3dd8bab095e 0xdc2ea86070bfa 0x42e56c80010496 0x44600083a90255) (w 0x83400d812306f5 0x156c31a820f0886 0x2d142cf835d0a8e 0x52c0a38575011a)) (q (w 0x92c2ea86071386 0x8c273829d095e 0x139415286f702b2 0x12bc07a81f70baa) (w 0x2b6401b810b0222 0x50a00dc0150002 0x5dc0be82250192 0x6c3dc82eb0106))) (q (q (w 0x412583a90222 0x8e17082008037 0x6a041c3450379 0xad4041408d82d2) (w 0x2a22041c24b1316 0xb7c1a2820f024a 0x2eac01480830596 0x194412581a70882)) (q (w 0x1ef43bb86130bfa 0x6c0008ad90f76 0x180446e4083811a 0x20c00d8613048a) (w 0x3d401d401b895e 0x25542f181008107 0x126c2fe803b1002 0x26a046c42901ea)))) (q (q (q (w 0x16a418b85e30e0a 0x3742888aa101ea 0x404682dd0022 0x10a435b849b0bfa) (w 0x6c0ad8ad90036 0x6e31b88168023 0xd5406480cf0449 0x11b415f824b056e)) (q (w 0x8e0398022811b 0x2d3c01183030225 0x2f8c41340238bfa 0xca4064865f034a) (w 0x265c566889305da 0x2e943c5827d07ae 0x118426184870702 0x2b643ee815513aa))) (q (q (w 0x400887c1080e 0x126c214808280e7 0x3d42d440838fae 0x3740e186ff0137) (w 0x1fa424d842905ba 0x4456c80830026 0x1ea2008c00100e6 0x4e008800b03fe)) (q (w 0x11041ae82190ab5 0xc042d1859f130e 0x25fc57485fb0aea 0x1bbc32380010496) (w 0x23400880130946 0x400580110f5e 0x1e8a008c01101a2 0x554008800117ea)))))) (q (q (q (q (q (w 0x92c303870c8027 0x55400880010f46 0x1e6400986570f4a 0xadc18d40138022) (w 0x1e6400087a30026 0x2ac3ce40138022 0x126c00a842900ee 0x1ce00080110026)) (q (w 0x4c00886b70f49 0x37404d820280ef 0x3d401d879d05ba 0x4c214849b0f46) (w 0x4008807700e6 0x4400980590077 0x103a02cc0110f4a 0x21fc459861f071e))) (q (q (w 0x22342a885c30c06 0x2fe2039c24b056a 0x1a5c2474077853e 0x186c18288768107) (w 0x103c20985c307b6 0x1aec03b82b70106 0x12d43cf868f0d16 0xec3cb80590496)) (q (w 0x4c000876f0f46 0xd6c35340838022 0x21fc459861f00ee 0x22342a880730c06) (w 0x12d43cf8083056a 0x1e5c00980590496 0x443b787a30076 0x2e437740118002)))) (q (q (q (w 0x1661b581948027 0xc94260838b17bd 0xb2c1fa88ef0652 0xd2401583d900d2) (w 0x5d434586911436 0x69c02581db038e 0x2f040018bab1872 0x26643ec402b84ce)) (q (w 0x36c01881ec80d3 0xc62fe864513ae 0x4400a8ad9006e 0x1de32e8ace80e7) (w 0x117c57a85030c3d 0x23615b8bd48107 0x313403b40ab80e6 0x85c5ea40b98d0e))) (q (q (w 0x71c014802b0172 0x4c3d78bab034e 0x400885970016 0xd22015c08d0156) (w 0x2c4150404b8096 0xbc018408d84d6 0x2c3e187a90c8a 0x1eea017c011002a)) (q (w 0x190c46e85751306 0xc42018c6010b82 0x2ae30e861b08d2 0x184c25780311201) (w 0x4015802f0bfa 0xac01787a9056e 0x236c30e402b8016 0xda017c2b705a2))))) (q (q (q (q (w 0x2c624d87d9001a 0x5c05883c5005d 0x18f42bf86010c1a 0x17f435b849b0c7e) (w 0x400880890c92 0x1dc57986ee805f 0x1eac0148a1b012e 0x261c0e3804f0b92)) (q (w 0x2eac0d38b4f0a12 0x2ba42ba857f0602 0x192401787af0946 0x2c00080030022) (w 0x126c4a9402f8056 0x1bba03bc6490bfa 0x71c04b8219039a 0xc044c381a70f56))) (q (q (w 0x128c57489570aea 0x1924017820f00ee 0x400a802b0016 0x28d4188402b8022) (w 0xe94060402f972a 0x20c16783bd0986 0x117c32e86910d8a 0xa7203bc13915ae)) (q (w 0x17f400f82310b0e 0x4400a8ad9006e 0x1a4257800c8107 0x1f4a006c0010022) (w 0x14dc29c87c911fe 0x1f6410387ce80d3 0x1a4008800d0c8a 0x20c08780010056)))) (q (q (q (w 0x1224572400d8022 0x7c56c829d0072 0x44322800b002a 0x28bc0dc89868073) (w 0x1ebc37780390f56 0x165c11f800d0f5a 0x2c000802b0022 0x184c2718076801b)) (q (w 0x165c015845f13ba 0x172c01740398022 0x12bc018402f8b8a 0x17f430982c90156) (w 0x10ec3514031847e 0x289c01882f1145e 0xe43de87bb0f52 0x442cb800b001a))) (q (q (w 0x3600080030056 0x237400b85d100b1 0x2ec1bc89e7116e 0xac11e852509ca) (w 0x44006857f0bf6 0xdc1648c348063 0x4401883790f9e 0x4c000800d0056)) (q (w 0x2c00685050022 0x4a018c8f90027 0x11b400940398072 0x10ec040871480b3) (w 0x16417882eb0416 0x129446e40598f72 0x7742af80170c1a 0xc402c857f0176))))))) (q (q (q (q (q (q (w 0xe43bb87bd0f52 0x400580130c26 0x36008800d0056 0x139c30580091441) (w 0x2c03980b48013 0x1bea009c00d0022 0x192436484290046 0x92424d80010022)) (q (w 0x27cc006802b0002 0x3424d80110c92 0xbc62e80468047 0x2d3c227830f060e) (w 0x2425181a709b2 0x4c324823d0b2e 0x2c3b987af047e 0xac12482890796))) (q (q (w 0x3418080010022 0x924144815f0046 0x8c006802b0002 0x15fc08685ba8013) (w 0x4c324823d0012 0x92401182890796 0x44006802b0002 0x444eb818c8013)) (q (w 0x1e640048a450012 0x19144d3400d8012 0x1e5c000879d0022 0x1e640c68009001a) (w 0x64008400d8012 0x3600680090f32 0x19242518811169d 0x4e0008011001a)))) (q (q (q (w 0x2d3c009830b0f2d 0x3432480090946 0x2ba2000c0010022 0x24000879d0afe) (w 0x6008800d0c92 0x192430b80a5002d 0x4ec00040098afe 0x4623a8016801b)) (q (w 0xb72009c15502f5 0x21c4444019884e 0x542bf88dd029a 0xae06f80b28047) (w 0xf8421380e11629 0x14d43d3402f8be6 0xe623087a68063 0xc2023c04d065d))) (q (q (w 0x6a40e44059801a 0xd3c27d406980da 0x1ce2b4801680db 0x1de1e083c7002d) (w 0x20624984990849 0xa72041c0150419 0x541a64089802a 0x29600a8420812f)) (q (w 0x3e2055c0150e41 0x540ef40b1802a 0x2e600a8654816b 0x16a060c0150515) (w 0x54053405b802a 0x5600a8094814f 0x5a04ac07709b5 0x20624c808108ee))))) (q (q (q (q (w 0x25e04b80f71619 0x1012064c4df1359 0x17d403640cf8ba2 0x60c01f406d89ca) (w 0x364015403f8302 0x34625b81e48057 0x111206dc75f0165 0x19d206fc48b091a)) (q (w 0x229402780a30096 0x1f62025c0c712f2 0xc14470404f899e 0xbe401987ec8147) (w 0x343d640f9880e 0x2fc00b41018fb6 0x192c0ae8020817f 0x1fb400687b48043))) (q (q (w 0x43600687c48217 0x343f2410f8f52 0xe2c3f741118f5e 0x17042e1834113b6) (w 0x2c5c138817f0cb6 0x99c2a1886d01d2 0x286a074c2bb0616 0x1ff401681138532)) (q (w 0xc133854315e6 0x3a42318270822b 0x42074c30b04ce 0x61c4ae401188fa) (w 0x343d5412390da 0x139429f41258fa2 0x343f54127869e 0xb543d741298f66)))) (q (q (q (w 0x4b600082f88257 0x33a099c0010f4d 0x33e32186010d4a 0x1ed209bc2b1068d) (w 0xe7a09cc10704b2 0x29c090413b8bfe 0x2cc39680e2814f 0xf8404182630056)) (q (w 0x10a42fa835301d6 0x17fc27280870176 0x2da408281168057 0x21e21480f502b6) (w 0xd4c00c84930101 0xac01080ac8033 0x174c1e440218252 0x10ac00b85650142))) (q (q (w 0x185c2fd857f0ae6 0x257406287b70002 0x184c3d683670562 0x41c3d981390f66) (w 0x2bcc06280868057 0x1afc0da84dc8103 0x5c00e83c501a6 0x42c5fd86950a76)) (q (w 0x4a41b384290102 0x7608781010056 0x2ed2015c42b026d 0x191c42787950556) (w 0x1eac2cb802b0f6a 0x41c3db80010856 0x98c140402b803a 0x1e9a043c42907c2)))))) (q (q (q (q (q (w 0x42c04380ad95b2 0x342cb81010102 0x76087802b003a 0xae1df849f014d) (w 0xd3c3db81e70c92 0x21e00e87ad0f66 0x21c08080810041 0x83c5014021803a)) (q (w 0x5cc016806d0ae2 0x2574062872d10da 0x10ac27386130562 0x23ec27780728103) (w 0x10ac04087b50ef6 0x1ebc3d687b70002 0x1ce0108597003a 0x3408080190159))) (q (q (w 0x74010859700e6 0x10ac1ea4019821e 0x1a141868046803b 0x314002802d02e2) (w 0xac4579838d10da 0x1f4407c80219712 0x99c2158003002a 0x2c0998033025e)) (q (w 0x11a00ac019004e 0xb40b8868500aa 0xe345c4886d000a 0x1fa2023c95d018a) (w 0x543ee87cd0042 0x10ac019800304ce 0x64013800b0266 0xe8c6028050802b)))) (q (q (q (w 0x128c3b2844f09aa 0x2bcc43687d1005a 0x99c21582b1068e 0x2c0998033025e) (w 0x8600c802702b6 0x4642e981d90261 0x3641f280ef1462 0x146082807900fa)) (q (w 0x1342e985e71475 0x68c340813100aa 0x45c07380f30cea 0x7a45dd405180a2) (w 0xe9c3514073820a 0x1345a4833107b6 0x1a0435d833500aa 0x19d4012868f05ae))) (q (q (w 0x1cc08b80e7058a 0x1fb43e78b8900a2 0x101c001815b0042 0x54591812f04ce) (w 0x2c09980330856 0x246a00ac019004e 0xa6c035870105ca 0xb1439681170482)) (q (w 0x22010cb2302b6 0x412004c6490056 0x26541ff811707ca 0x187c062844f02b6) (w 0xac403685470672 0x2c00480f90132 0x10ac1a985f5069e 0x90410e83d08013))))) (q (q (q (q (w 0x56c162844f09aa 0xbdc062861f046a 0x1b427f8af30a8e 0x17ec15887fd02e6) (w 0x13941a787eb0fd2 0x10ac1a985f50066 0x4bc04040258012 0x9c00a80090066)) (q (w 0x2401280210032 0x17d401984e5069e 0x9c215801506a6 0x6400581330032) (w 0x1f1c13380468013 0xc0421587d30006 0x2402782b1004e 0x1a00ac019080e))) (q (q (w 0xffc22781511596 0x41437d80af07ca 0x56c16281170482 0x2cac01680c505fa) (w 0x17d413387fd15e6 0xc158801509ce 0xc04215804f0fa6 0x6401384070012)) (q (w 0x260ac8240800f 0x12f4001822b0fd1 0xe540114015825e 0x17ec58d81e701d6) (w 0x12d425e87ed002a 0xcc2828007080e 0x6625e8006802b 0xfc0aa8bf10e65)))) (q (q (q (w 0xe3414f868f0712 0x99c5c4800304f2 0x643e782af000e 0x1414019812f002a) (w 0x660018012802b 0x8e2828021800e 0x1fe4172804b0251 0x9ec0b9802d09fe)) (q (w 0x1414003826704f2 0x17d4157834f09ca 0x8e00a80230216 0x12c11784371341) (w 0xb40038267154e 0xf842ff8bc2804b 0xd43db8489084e 0x94094825106f2))) (q (q (w 0x1df432e81fb0d26 0x9e413d800502aa 0x99c5c480210216 0x14141f68111000e) (w 0x540118125055e 0x1c02c812d000b 0x48a002c0050a0a 0x268c43682d10422)) (q (w 0x37c5c683430cf6 0xc1da84bb075a 0x5ba00ac48b091a 0x2c3c1af80d109c2) (w 0x123400a81f90656 0x3b200ac30b0006 0x7e41e783b5075a 0x1fbc2db803507b6)))))))) (q (q (q (q (q (q (q (w 0x4bc25e804f002a 0xcc1f680050006 0x1c0748114802b 0x212010c033025e) (w 0x4f403f809305fa 0x1cb4380801d0802 0x1f3c11d83a30bea 0x44c0c08219180a)) (q (w 0x1434363857501f6 0x9ec436802d033e 0x150c185815b055e 0x4bc01087ed1646) (w 0x1c01982670006 0x1e00a81070856 0x4fa00aca430985 0x9ec436802d018e))) (q (q (w 0x1ebc1338003055e 0x7600380050202 0xab4436821117a9 0x57c37a401d803a) (w 0x151c0b6823b09ae 0xf4323877b0196 0x4e43da812901ca 0x863d4842b0f6e)) (q (w 0x1924022871d1451 0x41422586650252 0x56c12081170dea 0xb42011c7b70946) (w 0x6ac58b8211026a 0xb4063802301ce 0x2cf41588af310da 0x743d4842b0042)))) (q (q (q (w 0x4043d782670006 0x5a003c005000e 0x56c10484a7008a 0xb9a00ec6490856) (w 0x8e00280070082 0x1c0118ad90f2d 0xb44108813e800f 0x1f940018155018e)) (q (w 0x21b44ae802d0fb6 0x1c002800d055e 0x56c0248aa0800b 0x14087851101ea) (w 0x109c157895d018a 0x16003840707c2 0x14003800d0159 0x1c0c07a8008800b))) (q (q (w 0xabc4ae8167018a 0xc2003c005001a 0x340868007084e 0x6fc5da8118800f) (w 0x3d40ad82af000a 0x1b7a003c0070852 0x1a740e281c100a6 0x30d443680c7019a)) (q (w 0x2bf44ea877d174a 0x4ac0018155055e 0x1400383ed04ce 0x1fb400e87e88013) (w 0xcc61681288047 0x2ccc38040238046 0x47c162807b055e 0x56c2158b230232))))) (q (q (q (q (w 0x82012c007020e 0x8c12580250066 0x140df8009020e 0x8600c8009800e) (w 0x2cac0ad82fd0eb9 0x2cf415882290f56 0x99c2158005000e 0x2bcc3f3886c8047)) (q (w 0x6fc01180050562 0x41c004800502ca 0x4b2002c0070042 0x2c1a002c005000e) (w 0x2ca003ca971836 0x2dc00b400980ea 0x863248045094e 0x8e3e880f10fb5))) (q (q (w 0x78c31482570111 0xe8c1db85df0e06 0x5542618b0d072e 0x3841f6809913f6) (w 0x4422783e1084e 0x1400680370676 0x1401b836d0aba 0xdd43ab8096804b)) (q (w 0x109c07081910546 0xae002836d07c2 0x3436680250f89 0x2ca012c005006e) (w 0x17fc13183170b5a 0x113c55a87ea805b 0x1f14002800d0676 0x3401b86cd004a)))) (q (q (q (w 0x311c0084025800a 0x191400f86050112 0x9401b80330f6e 0x1a5c248401f800a) (w 0x2a9c26186bb0862 0x92c1da815513aa 0x1a018c0330f66 0x10ac28b80b903ae)) (q (w 0x7c018810701ca 0x384019812b00be 0x1e0028025006e 0x5c059843d1685) (w 0xcec1b6875704ee 0x384151802b084e 0x96002805e803f 0x140c885f7003d))) (q (q (w 0x46a00fc005005e 0x2cc03c81eb00c6 0x9b416382fd043e 0x22c14982770bf2) (w 0x384151842b051a 0x64400386130bee 0xb460b402b800a 0xf8413180b3016a)) (q (w 0x141b68611084e 0x128424b80be805b 0xac00c8106806b 0x1a00fc007003e) (w 0x3d45fe402b8032 0x7425087b70e06 0x140a4801702b6 0xb400e87b6807f)))))) (q (q (q (q (q (w 0x1cb401f80710202 0x384015810f0856 0x1940034041800a 0x892022c0410252) (w 0x54c2e2826b111a 0x11045d5802902b6 0xa6094824b0222 0x172023c44b000d)) (q (w 0x1dc26a82b7089e 0x56c0b680470dea 0xa4080802d0f6e 0x524396801706fa) (w 0x4a4022810f0856 0x1c07080030082 0x16143814029800a 0x56c39d802101ce))) (q (q (w 0xefc21580710616 0x135422783128043 0x8c01a815b0a8e 0xfb427380990fb6) (w 0x1cb400b83bf000e 0x140a480e10856 0x1cb400b8021003a 0x140a480e10856)) (q (w 0xa6c0dd81168043 0x26b439d84df01ce 0x1414185826102b6 0x172011c0050bee) (w 0x1bec081844f12aa 0x184c2fb87d7054a 0x14003837d0006 0x35404a8702805b)))) (q (q (q (w 0x1fac32682a502b6 0x52400386130bee 0x14070842b0e5a 0x162c15b80ce806b) (w 0xb401a849f0bf6 0x1cb400b86130046 0x1c0a480e10856 0xa401580270042)) (q (w 0x1cea003c005003e 0x17040a2401f8616 0x2f6c55789ad03ca 0x861da80030616) (w 0xccc2a7869d0145 0x5045a2887f0d1e 0xa600282a28047 0x95402d80d70165))) (q (q (w 0x190404482c10086 0x1574548809d0c6e 0xae002834b0322 0x205c2f388b90845) (w 0x3040aa826d0526 0x1e407b81f500ce 0x1cbc0d084670bee 0x14003834b0322)) (q (w 0x2cc03e837e805b 0x1cbc0d0802d006b 0x64400385f704ee 0xac01b80050696) (w 0xae00280250052 0x6bc04482330105 0x1e40fa81f10c46 0x6c4044402d800a))))) (q (q (q (q (w 0xd403e837303e2 0x1413b802d0166 0x1fac01c8ab4805b 0xec01580070083) (w 0x96012802b000e 0xae0028019006d 0x140201dc0070071 0x265c17283230192)) (q (w 0x121c261838104fa 0x15742fb803b02aa 0x20a01dc0050fca 0xec3d34043945a) (w 0x2af408080070002 0xee002855d0bee 0x1bc32f808d01f9 0x724513803900d2))) (q (q (w 0x1e9c0d38a6103b6 0x10a022c1010002 0x57404885830112 0xec0b98197008a) (w 0xc2fb802b0aba 0x960128005000e 0x94015c0010f6d 0x40204025800e)) (q (w 0x7c2012c025000e 0x101c096403b835e 0xa32012c025000e 0x1400385f70036) (w 0x10600381328037 0x372021c0050519 0x142f94045800a 0x12600285f6808f)))) (q (q (q (w 0x1842025c0050331 0x14044404d800a 0x146002867c809f 0x1b5a029c0050675) (w 0x140524055800a 0x16e00280aa80b3 0x160202ec005105d 0x14070405f800a)) (q (w 0x196002810880c7 0x3fa01bc005006d 0x143664067800a 0x1ae002814880d3) (w 0x63a036c0050321 0x1413b406f800a 0x1d600281e080e7 0xba03dc0050441))) (q (q (w 0x1e401d4005800a 0x1cc00d8035009e 0xbe03680490052 0x94007c00f021d) (w 0x12740ad8060806b 0xee214850501ea 0xec030c0070259 0x43f54035806a)) (q (w 0x1f0201ac035000e 0x58a007c025001e 0x127402b80b10096 0x2ec292842901ea) (w 0x2c01a81010bfe 0x3e030800f0082 0xd3c01686270035 0x1240368029024e))))))) (q (q (q (q (q (q (w 0x1c014807a8037 0x3c0058128805b 0x10a4403400f8082 0x1d407a80290f6e) (w 0x1edc024801b005e 0x6e00380010052 0x42c01680bd0fb5 0x3c2cb80030036)) (q (w 0x4cc00380010222 0x2c012810f000e 0x43a00dc0070266 0x11404d4027804e) (w 0x127401d87db0162 0x4152802d8e06 0x3c21480070092 0x4b401280270036))) (q (q (w 0x20dc5184007800e 0x18c026842701ea 0x3e00383e1008e 0x1ca200dc013006d) (w 0x1bc021402588ba 0xbe02f80630166 0xd6003832d0f9d 0xee08c8205023d)) (q (w 0x15408e89190579 0x10a4014815b01ea 0x192c34a80c28083 0x10a424e815b0472) (w 0x10ac031803a8087 0x19c06d403b82b6 0x56c08f8ab30232 0x1c023842b00c6)))) (q (q (q (w 0x10ac0318812808b 0x12e014803a8093 0x1ee2026c0070079 0x401480450026) (w 0x1c3e8800d006a 0x12c40f740358006 0x18c3db805b0732 0x2ab400a4055801e)) (q (w 0x2a435d83b5154e 0x154013812902aa 0xd42708111008a 0x5601b80330052) (w 0x29e44078969132d 0x9c0aa8487004a 0xc08880010082 0x4cc005812d09c2))) (q (q (w 0x560038015006a 0x4400b84a900b1 0x461cc864515da 0x4ca00cc0190029) (w 0x64087803b00ca 0x660148035002a 0xc009804b004d 0x640058133002a)) (q (w 0x4c01d8026802b 0x1edc00781328033 0x29ac13e400f8052 0x9c4cb803902aa) (w 0xfb43db87e50082 0x1c001800f12d2 0x1140098026801f 0xa409980330fda))))) (q (q (q (q (w 0x3e001800f0016 0x1c14027809f005d 0x2a9c1dd84890dea 0x9c0aa80110252) (w 0x4040238607009a 0x340318029002a 0x1ed200ac00f0002 0xc01480150032)) (q (w 0x56007800d0002 0x4c013804b0001 0x5401980370006 0xb62007c00f0002) (w 0x26c38140138026 0x14c518844f161e 0x1c02383e1084e 0x1edc019801a802b))) (q (q (w 0x1743e28793002a 0xc008801a8033 0x460998019004e 0x1f04094878b0025) (w 0x1c401f40118022 0x1edc09d80050fb6 0x16a40044005801e 0x118a004c42b0092)) (q (w 0x24c1d0861d0606 0x5c56e844f0942 0x39c4ca80a1062a 0xadc0e187030012) (w 0x1ac0238b810fb6 0x3c3e8842b00a2 0x101c01e8037000e 0x443d3805d000a)))) (q (q (q (w 0x740994005800e 0x23a002c011000a 0x187c454861d06fa 0x1354050844f002e) (w 0x2403b80e7058a 0x128c15b81c30dfe 0x10ac02882d902b6 0x12d4094806300d6)) (q (w 0x1f343ee878b0fd6 0x143d18007001e 0x5dc19940058022 0xeca008c2b7052e) (w 0x540184013856e 0x142cb87e500ba 0x49200ac00f004e 0x4ac0184017800e))) (q (q (w 0x165c01b800f001a 0xdc0028027002a 0x92c5248016801b 0x560078027076a) (w 0x263452480210045 0x3c00283b50496 0x14013800d002a 0x1a4026400d8266)) (q (w 0x10ac0094015806e 0x5400b80630027 0x5e002800d0266 0x543e8805d0025) (w 0x1c002800d0266 0x187c1d387388027 0x7c22780230c3a 0x2403b80e709aa)))))) (q (q (q (w 0x128c15b844b0df2 0x1ac215805102b6 0x5400187c900c6 0x5c002800d0266) (w 0xe003800f0026 0x15244598b810021 0x3c00a81610496 0x3400280170006)) (q (w 0x161f680038266 0x121c0aa8bf11061 0x25a44cb87930fca 0x43c00380030016) (w 0x6da004c0030016 0xbac02187ed056e 0x3600380030fa2 0x343f5891d0059))) (q (w 0x2c015842905d6 0x14001800f0fa2 0x140008009000e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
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
  have u95 := (R u31 Z1553 31)
  have u29 := (R u32 (R u31 (R u27 Z1554 27) 31) 32)
  have u23 := (R u32 (R u31 (R u27 Z1558 27) 31) 32)
  have u63 := (R u32 (R u31 (R u27 Z1560 27) 31) 32)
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
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1062 85),Z2167,Z3105⟩,⟨(R Z190 u100 100),Z1316,(R Z2377 u78 78),Z3500⟩,⟨(R u76 Z598 76),(R Z1761 u100 100),Z2592,Z3916⟩,⟨Z901,(R u37 Z1960 37),Z2838,Z4090⟩⟩,⟨⟨(R u65 Z32 65),(R u85 Z1105 85),Z2221,Z3187⟩,⟨(R Z378 u136 136),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u79 Z2417 79),Z3644⟩,⟨Z618,(R Z1814 u100 100),Z2645,Z4001⟩,⟨Z934,Z2009,(R (R Z2882 u52 52) u184 184),Z4119⟩⟩,⟨⟨(R u65 Z69 65),Z1195,(R u101 Z2310 101),(R Z3262 u95 95)⟩,⟨(R u65 Z450 65),Z1533,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3773⟩,⟨(R u79 Z768 79),(R u37 Z1885 37),(R u101 (R u85 Z2742 85) 101),Z4021⟩,⟨Z990,Z2046,(R u57 Z2923 57),Z4137⟩⟩,⟨⟨(R u65 Z127 65),(R Z1230 u96 96),(R u14 Z2342 14),Z3327⟩,⟨(R u76 Z501 76),(R u101 (R u65 Z1703 65) 101),(R u57 Z2490 57),Z3870⟩,⟨Z830,(R u37 Z1911 37),Z2792,Z4042⟩,⟨Z1031,(R u121 Z2093 121),(R u121 Z2939 121),Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u85 Z1069 85),Z2183,(R u121 Z3137 121)⟩,⟨(R (R Z298 u69 69) u78 78),Z1330,Z2382,Z3519⟩,⟨(R u76 Z603 76),(R u36 Z1772 36),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3983⟩,⟨Z908,(R u37 Z1971 37),Z2842,Z4094⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1109 85),(R u76 Z2256 76),Z3200⟩,⟨Z403,(R u85 Z1482 85),(R u79 Z2424 79),Z3668⟩,⟨(R (R Z669 u69 69) u78 78),(R u36 Z1831 36),Z2680,Z4005⟩,⟨Z946,Z2019,Z2890,Z4124⟩⟩,⟨⟨Z88,(R u32 Z1199 32),(R u101 Z2320 101),Z3298⟩,⟨(R u14 Z466 14),(R u32 (R u31 Z1608 31) 32),Z2472,Z3816⟩,⟨(R (R u79 Z774 79) u95 95),(R u101 Z1891 101),Z2764,Z4026⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2053,(R u57 Z2927 57),Z4142⟩⟩,⟨⟨Z139,(R u57 Z1245 57),Z2346,Z3359⟩,⟨(R u27 Z528 27),(R u36 Z1724 36),Z2551,Z3899⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1933 101),Z2796,Z4046⟩,⟨Z1035,(R u121 Z2106 121),(R u121 Z2943 121),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1077 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3150 121)⟩,⟨(R u79 Z334 79),Z1337,(R (R Z2408 u15 15) u63 63),Z3525⟩,⟨(R u76 Z610 76),Z1782,Z2625,Z3991⟩,⟨Z924,(R u101 Z1986 101),Z2852,Z4100⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1156 85),(R u37 Z2278 37),Z3207⟩,⟨(R u1 Z408 1),(R u32 Z1513 32),(R u79 Z2428 79),Z3703⟩,⟨(R u14 Z683 14),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R (R Z2698 u100 100) u124 124),Z4009⟩,⟨Z969,Z2025,Z2902,Z4128⟩⟩,⟨⟨(R u1 Z102 1),(R Z1205 u23 23),Z2330,(R (R Z3316 u96 96) u124 124)⟩,⟨(R u14 Z478 14),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2478,Z3822⟩,⟨(R u32 (R u14 Z791 14) 32),(R u101 Z1896 101),Z2768,Z4030⟩,⟨Z1018,(R Z2060 u100 100),(R u121 Z2931 121),(R Z4147 u63 63)⟩⟩,⟨⟨(R u36 Z160 36),(R u121 Z1280 121),Z2356,Z3418⟩,⟨(R u76 Z542 76),Z1729,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3905⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1937 101),Z2803,Z4082⟩,⟨Z1039,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2978 121),Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1083 21),Z2217,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z346 79),(R u31 (R u27 Z1352 27) 31),Z2413,Z3632⟩,⟨(R u76 Z614 76),Z1809,Z2641,Z3997⟩,⟨Z929,(R u101 Z1997 101),Z2862,Z4115⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1171 85),(R u37 Z2290 37),Z3258⟩,⟨(R u65 Z437 65),(R u14 Z1517 14),Z2439,Z3754⟩,⟨(R u14 Z691 14),(R u37 Z1875 37),(R u37 (R u21 Z2716 21) 37),(R Z4015 u63 63)⟩,⟨(R Z984 u91 91),(R u36 Z2030 36),Z2908,Z4133⟩⟩,⟨⟨(R u65 Z116 65),Z1220,(R u14 Z2336 14),Z3321⟩,⟨(R u76 Z489 76),(R u37 (R u1 Z1677 1) 37),Z2485,Z3854⟩,⟨(R u79 (R u76 Z808 76) 79),(R u37 Z1906 37),Z2777,Z4037⟩,⟨Z1023,(R u57 Z2074 57),(R u121 Z2935 121),Z4152⟩⟩,⟨⟨(R u76 Z175 76),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2367,Z3489⟩,⟨(R u79 Z551 79),Z1756,Z2588,Z3910⟩,⟨Z897,(R u101 Z1941 101),(R (R Z2828 u23 23) u63 63),Z4086⟩,⟨(R u21 Z1048 21),Z2161,(R u121 Z2982 121),(R u21 Z1048 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1064 85),Z2168,(R u57 Z3111 57)⟩,⟨(R u14 Z261 14),Z1319,(R Z2378 u78 78),Z3501⟩,⟨(R u76 Z599 76),Z1765,Z2593,(R Z3917 u63 63)⟩,⟨Z903,(R u37 Z1961 37),Z2839,Z4091⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1106 85),Z2222,Z3197⟩,⟨(R Z379 u136 136),(R u76 Z1434 76),(R u79 Z2418 79),Z3661⟩,⟨(R u79 Z656 79),(R u36 Z1819 36),Z2646,Z4002⟩,⟨Z936,Z2011,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4120⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1196 32),(R u101 Z2311 101),(R Z3263 u95 95)⟩,⟨Z455,Z1544,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3774⟩,⟨(R (R u79 Z771 79) u95 95),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101),Z4023⟩,⟨Z992,Z2047,(R u57 Z2924 57),Z4139⟩⟩,⟨⟨(R u65 Z128 65),(R Z1232 u96 96),Z2343,Z3328⟩,⟨Z505,(R u101 (R u65 Z1704 65) 101),Z2511,Z3871⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1913 37),Z2793,Z4043⟩,⟨Z1032,(R u121 Z2096 121),(R u121 Z2940 121),Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u85 Z1073 85),Z2188,(R u121 Z3138 121)⟩,⟨Z300,Z1331,Z2383,Z3521⟩,⟨(R u76 Z604 76),(R u36 Z1773 36),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3984⟩,⟨Z920,(R u37 Z1972 37),Z2849,Z4095⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1110 85),(R u76 Z2262 76),Z3204⟩,⟨Z404,Z1500,Z2425,Z3670⟩,⟨(R u14 Z677 14),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2686,Z4006⟩,⟨(R u27 Z956 27),Z2020,Z2896,Z4125⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1200 32),(R u101 Z2322 101),Z3304⟩,⟨Z469,(R u32 (R u31 Z1609 31) 32),Z2473,Z3817⟩,⟨(R (R u79 Z775 79) u95 95),(R u101 Z1892 101),Z2765,Z4027⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2057,(R u57 Z2928 57),Z4143⟩⟩,⟨⟨Z141,(R u57 (R u27 Z1251 27) 57),(R u14 Z2347 14),Z3372⟩,⟨(R u27 Z532 27),(R u36 Z1726 36),Z2560,Z3900⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1934 101),Z2797,Z4048⟩,⟨Z1036,(R u121 Z2109 121),(R u121 Z2944 121),(R Z4164 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1078 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3158⟩,⟨(R u79 Z335 79),Z1338,Z2409,Z3545⟩,⟨(R u76 Z611 76),Z1785,Z2626,Z3992⟩,⟨Z925,(R u101 Z1987 101),Z2855,(R Z4101 u63 63)⟩⟩,⟨⟨(R Z61 u130 130),(R u85 Z1159 85),(R u37 Z2281 37),Z3208⟩,⟨(R u1 Z414 1),(R u32 (R u14 Z1514 14) 32),Z2429,Z3706⟩,⟨(R u14 Z684 14),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R (R Z2699 u100 100) u124 124),Z4010⟩,⟨Z972,Z2026,Z2903,Z4129⟩⟩,⟨⟨(R u1 Z103 1),Z1214,Z2332,Z3317⟩,⟨Z479,Z1659,Z2482,Z3823⟩,⟨(R u14 Z792 14),(R u101 Z1898 101),Z2770,Z4032⟩,⟨Z1020,Z2064,(R u121 Z2932 121),Z4148⟩⟩,⟨⟨(R Z162 u12 12),(R Z1282 u91 91),Z2358,Z3424⟩,⟨(R u79 (R u76 Z543 76) 79),Z1732,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3907⟩,⟨Z883,(R u101 Z1938 101),Z2804,Z4083⟩,⟨Z1040,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2979 121),Z1040⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1085 21),Z2218,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z349 u69 69),(R u31 (R u27 Z1353 27) 31),Z2414,Z3635⟩,⟨(R u76 Z615 76),Z1810,Z2642,Z3998⟩,⟨Z930,(R u101 Z1998 101),Z2875,Z4116⟩⟩,⟨⟨(R u65 Z65 65),(R Z1180 u95 95),(R Z2299 u173 173),(R Z3259 u95 95)⟩,⟨(R u65 Z440 65),Z1518,Z2444,Z3755⟩,⟨(R (R u14 Z692 14) u142 142),(R u37 Z1878 37),(R u37 (R u21 Z2719 21) 37),(R Z4016 u63 63)⟩,⟨Z985,Z2031,Z2909,Z4134⟩⟩,⟨⟨(R u65 Z117 65),Z1221,(R u14 Z2339 14),Z3322⟩,⟨Z495,(R u37 (R u1 Z1678 1) 37),Z2486,Z3865⟩,⟨(R u79 (R u76 Z810 76) 79),(R u37 Z1907 37),Z2778,Z4039⟩,⟨Z1024,(R u57 Z2076 57),(R u121 Z2936 121),(R Z4153 u63 63)⟩⟩,⟨⟨(R u76 Z178 76),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2369,Z3491⟩,⟨(R u79 Z556 79),Z1757,Z2589,Z3911⟩,⟨Z898,Z1957,(R (R Z2830 u23 23) u63 63),Z4087⟩,⟨(R (R (R u21 (R Z1059 u5 5) 21) u23 23) u29 29),Z2164,(R u121 Z3036 121),(R (R (R u21 (R Z1059 u5 5) 21) u23 23) u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1066 85),Z2169,(R (R Z3129 u29 29) u63 63)⟩,⟨(R Z270 u5 5),Z1325,(R Z2379 u78 78),Z3505⟩,⟨(R u76 Z600 76),(R u36 Z1770 36),Z2594,Z3981⟩,⟨Z904,(R u37 Z1969 37),Z2840,Z4092⟩⟩,⟨⟨Z35,(R u85 Z1107 85),Z2250,Z3198⟩,⟨Z400,(R (R (R Z1442 u91 91) u96 96) u124 124),Z2420,Z3663⟩,⟨(R u79 Z657 79),(R u36 Z1822 36),Z2674,Z4003⟩,⟨(R u27 Z944 27),(R u36 Z2016 36),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4122⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1197 32),(R u101 Z2316 101),Z3292⟩,⟨Z459,(R (R Z1547 u78 78) u96 96),Z2466,Z3810⟩,⟨(R u79 Z772 79),(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101),Z4024⟩,⟨Z1001,Z2051,(R u57 Z2925 57),(R Z4140 u63 63)⟩⟩,⟨⟨(R u65 Z129 65),Z1235,(R u14 Z2344 14),Z3351⟩,⟨(R Z510 u78 78),Z1712,(R u121 Z2516 121),Z3872⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1931 u166 166),Z2794,Z4044⟩,⟨Z1033,(R u121 Z2100 121),(R u121 Z2941 121),(R Z4160 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u85 (R Z1075 u69 69) 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3143 121)⟩,⟨(R u79 Z331 79),Z1335,Z2387,Z3522⟩,⟨(R u76 Z606 76),(R u36 Z1774 36),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3989⟩,⟨Z922,(R Z1983 u167 167),Z2850,Z4096⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1111 85),(R (R Z2270 u100 100) u124 124),Z3205⟩,⟨Z405,(R u32 Z1511 32),(R u79 Z2426 79),Z3689⟩,⟨(R u14 Z681 14),(R (R (R u36 Z1840 36) u44 44) u164 164),(R (R Z2694 u100 100) u124 124),Z4007⟩,⟨(R Z959 u23 23),(R u36 Z2022 36),Z2897,Z4126⟩⟩,⟨⟨(R u1 Z91 1),Z1201,Z2325,(R (R Z3312 u96 96) u124 124)⟩,⟨(R u14 Z476 14),(R u32 (R u31 Z1614 31) 32),Z2475,Z3820⟩,⟨(R (R u79 Z776 79) u95 95),(R u101 Z1894 101),Z2766,Z4028⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z2058 u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4144⟩⟩,⟨⟨(R u36 Z151 36),(R u121 Z1268 121),(R u14 Z2348 14),Z3412⟩,⟨(R (R Z534 u12 12) u15 15),(R u36 Z1727 36),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3901⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1935 101),Z2798,(R Z4049 u63 63)⟩,⟨Z1037,Z2117,(R u121 Z2945 121),(R Z4167 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1080 21),Z2200,Z3166⟩,⟨(R u79 Z343 79),Z1339,Z2411,Z3547⟩,⟨(R u76 Z612 76),Z1791,Z2627,Z3995⟩,⟨Z926,(R u101 Z1995 101),Z2856,(R Z4102 u63 63)⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1167 85),(R u37 Z2284 37),Z3209⟩,⟨(R Z429 u137 137),(R u32 Z1515 32),Z2435,Z3752⟩,⟨(R u14 Z687 14),(R u37 Z1873 37),Z2700,Z4013⟩,⟨Z981,(R u36 Z2028 36),Z2906,Z4131⟩⟩,⟨⟨(R u1 Z104 1),Z1215,(R u14 Z2333 14),Z3318⟩,⟨(R Z483 u12 12),(R u37 (R u1 Z1666 1) 37),Z2483,Z3824⟩,⟨(R u32 (R u14 Z793 14) 32),(R u101 (R Z1904 u69 69) 101),Z2771,(R Z4033 u63 63)⟩,⟨Z1021,(R u57 Z2067 57),(R u121 Z2933 121),Z4149⟩⟩,⟨⟨(R u76 Z172 76),Z1288,Z2361,Z3430⟩,⟨(R u79 (R u76 Z545 76) 79),Z1737,Z2583,Z3908⟩,⟨Z894,(R u101 Z1939 101),Z2806,Z4084⟩,⟨Z1041,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2980 121),Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1103 85),Z2219,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z353,(R u27 Z1355 27),(R u79 Z2415 79),Z3639⟩,⟨(R u76 Z616 76),Z1811,Z2643,Z3999⟩,⟨Z932,(R u101 Z1999 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4117⟩⟩,⟨⟨(R u65 Z67 65),Z1182,(R u101 Z2304 101),(R Z3260 u95 95)⟩,⟨(R u65 Z443 65),(R u14 Z1519 14),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3756⟩,⟨(R (R u14 Z695 14) u142 142),(R u37 Z1879 37),(R u37 (R u21 Z2720 21) 37),Z4017⟩,⟨(R Z988 u91 91),Z2035,Z2910,Z4135⟩⟩,⟨⟨(R u65 Z118 65),Z1227,Z2340,Z3323⟩,⟨(R u76 Z499 76),(R u101 (R u65 Z1692 65) 101),Z2487,Z3866⟩,⟨(R u79 Z812 79),(R u37 Z1908 37),Z2790,Z4040⟩,⟨Z1027,(R u57 Z2080 57),(R u121 Z2937 121),Z4154⟩⟩,⟨⟨(R u76 Z181 76),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2372,Z3495⟩,⟨(R u76 Z594 76),Z1758,Z2590,Z3913⟩,⟨Z899,Z1958,(R (R Z2832 u23 23) u63 63),Z4088⟩,⟨(R u85 Z1060 85),Z2165,(R u121 Z3037 121),(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u85 Z1068 85),Z2170,(R u121 Z3132 121)⟩,⟨Z286,Z1328,(R Z2381 u78 78),Z3517⟩,⟨(R u76 Z601 76),(R u36 Z1771 36),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3982⟩,⟨Z906,(R u37 Z1970 37),Z2841,Z4093⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1108 85),(R u76 Z2253 76),Z3199⟩,⟨Z401,(R u85 Z1481 85),(R u79 Z2421 79),Z3665⟩,⟨(R u79 Z660 79),(R u36 Z1825 36),Z2677,Z4004⟩,⟨(R u27 Z945 27),(R u36 Z2017 36),Z2887,(R Z4123 u63 63)⟩⟩,⟨⟨Z87,Z1198,(R u101 Z2317 101),Z3293⟩,⟨(R u14 Z465 14),(R (R Z1550 u78 78) u96 96),Z2467,Z3813⟩,⟨(R (R u79 Z773 79) u95 95),(R u101 Z1890 101),Z2753,Z4025⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2052,(R u57 Z2926 57),Z4141⟩⟩,⟨⟨(R u65 Z130 65),(R u57 (R u27 Z1239 27) 57),(R u14 Z2345 14),Z3352⟩,⟨Z512,(R u36 Z1723 36),Z2541,Z3898⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1932 101),Z2795,Z4045⟩,⟨Z1034,(R u121 Z2102 121),(R u121 Z2942 121),(R Z4161 u63 63)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1076,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3144 121)⟩,⟨Z333,Z1336,(R (R Z2406 u15 15) u63 63),Z3524⟩,⟨(R u76 Z607 76),(R u36 Z1775 36),(R (R Z2620 u59 59) u179 179),Z3990⟩,⟨Z923,(R u101 Z1985 101),Z2851,Z4099⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1112 85),Z2276,Z3206⟩,⟨Z406,(R u32 (R u14 Z1512 14) 32),(R u79 Z2427 79),Z3694⟩,⟨(R u14 Z682 14),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R (R Z2697 u100 100) u124 124),Z4008⟩,⟨Z968,(R u36 Z2023 36),Z2901,Z4127⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1202 32),Z2329,(R (R Z3315 u96 96) u124 124)⟩,⟨(R u14 Z477 14),(R u32 Z1620 32),Z2476,Z3821⟩,⟨Z777,(R u101 Z1895 101),Z2767,Z4029⟩,⟨Z1016,(R Z2059 u100 100),(R u121 Z2930 121),Z4146⟩⟩,⟨⟨(R u36 Z157 36),(R u121 Z1271 121),(R u14 Z2349 14),Z3417⟩,⟨(R u79 (R u76 Z539 76) 79),(R u36 Z1728 36),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3904⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1936 101),Z2802,Z4081⟩,⟨Z1038,Z2135,(R u121 Z2977 121),Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1081 21),Z2214,Z3168⟩,⟨(R u79 Z344 79),Z1340,(R u79 Z2412 79),Z3613⟩,⟨(R u76 Z613 76),Z1808,Z2639,Z3996⟩,⟨Z927,(R u101 Z1996 101),Z2859,Z4114⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1168 85),(R u37 Z2287 37),Z3210⟩,⟨(R u65 Z434 65),(R u32 (R u14 Z1516 14) 32),Z2437,Z3753⟩,⟨(R u14 Z690 14),(R u37 Z1874 37),(R u37 (R u21 Z2710 21) 37),Z4014⟩,⟨(R Z983 u91 91),(R u36 Z2029 36),Z2907,(R Z4132 u63 63)⟩⟩,⟨⟨(R u65 Z115 65),Z1218,Z2335,Z3319⟩,⟨(R u76 Z488 76),(R u37 (R u1 Z1672 1) 37),Z2484,Z3825⟩,⟨(R u32 Z797 32),Z1905,Z2776,Z4036⟩,⟨Z1022,(R u57 Z2070 57),(R u121 Z2934 121),Z4150⟩⟩,⟨⟨Z173,Z1305,Z2366,Z3488⟩,⟨(R u76 Z547 76),Z1755,Z2586,Z3909⟩,⟨Z896,(R u101 Z1940 101),Z2812,Z4085⟩,⟨(R u21 Z1045 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2981 121),(R u21 Z1045 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1104 85),Z2220,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z369,(R u31 (R u27 Z1358 27) 31),Z2416,Z3641⟩,⟨(R u76 Z617 76),(R Z1813 u100 100),Z2644,Z4000⟩,⟨Z933,(R u101 Z2000 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4118⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1193 32),(R u101 Z2307 101),(R Z3261 u95 95)⟩,⟨(R u65 Z446 65),(R u14 Z1520 14),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3757⟩,⟨(R u79 Z754 79),(R u37 Z1882 37),(R u101 (R u85 Z2736 85) 101),Z4020⟩,⟨Z989,Z2045,Z2911,Z4136⟩⟩,⟨⟨(R u65 Z126 65),(R Z1229 u96 96),Z2341,Z3325⟩,⟨(R u76 Z500 76),(R u101 (R u65 Z1698 65) 101),Z2488,Z3868⟩,⟨(R u76 Z821 76),(R u37 Z1910 37),Z2791,Z4041⟩,⟨Z1028,Z2086,(R u121 Z2938 121),Z4155⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2376,Z3496⟩,⟨(R u76 Z596 76),(R Z1760 u100 100),Z2591,Z3914⟩,⟨Z900,(R u37 Z1959 37),Z2837,Z4089⟩,⟨(R u85 Z1061 85),Z2166,(R u121 Z3039 121),(R u85 Z1061 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
