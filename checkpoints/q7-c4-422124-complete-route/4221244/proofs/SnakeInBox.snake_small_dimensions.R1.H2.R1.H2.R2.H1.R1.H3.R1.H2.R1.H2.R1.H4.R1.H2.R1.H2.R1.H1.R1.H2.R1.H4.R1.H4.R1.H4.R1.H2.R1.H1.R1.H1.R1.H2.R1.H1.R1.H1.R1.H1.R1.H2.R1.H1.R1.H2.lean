import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1968572 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 57349) (lf 57349)) (lf 53330676293649) (lf 9298010295745849426076) (lf 1053968771944571074)) (node (node (lf 92919001325703) (lf 109961766567966) (lf 92919001325703) (lf 92919001325703)) (lf 15503581351) (lf 918844288368394372) (lf 16980484301)) (node (node (lf 15944596496389) (lf 15435874371) (lf 15944596496389) (lf 15944596496389)) (lf 11879702695) (lf 14027432133) (lf 16846119099)) (node (lf 10404369013426366930962) (lf 104465954128038) (lf 119311441666201) (lf 3309861))) (node (node (node (lf 4630618117) (lf 9664225296) (lf 4630618117) (lf 4630618117)) (lf 123705863938201) (lf 12953575583) (lf 56631493189671)) (node (node (lf 9887797121271134789636) (lf 15301640227) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8560118009301034123428) (lf 127007083520135) (lf 16040911055)) (node (node (lf 99516339626117) (lf 15435874388) (lf 99516339626117) (lf 99516339626117)) (lf 106114751783081) (lf 5302181903) (lf 1139544861982818492)) (node (lf 51131384602653) (lf 4094124083) (lf 68725718605909) (lf 3277107))) (node (node (node (lf 2617319431) (lf 10201096216) (lf 2617319431) (lf 2617319431)) (lf 29139809902597) (lf 106115691421857) (lf 7047274569)) (node (node (lf 783713206245908614) (lf 105565196386356) (lf 783713206245908614) (lf 783713206245908614)) (lf 128655344124076) (lf 119311039013061) (lf 129757943038128)) (node (node (lf 10671562903) (lf 15772450916) (lf 10671562903) (lf 10671562903)) (lf 1466419) (lf 123709085573265) (lf 3260675)) (node (lf 17044242358287) (lf 68723570860085) (lf 139103322218653) (lf 3227975))) (node (node (node (lf 13745036271623) (lf 10469531676) (lf 13745036271623) (lf 13745036271623)) (lf 125906229436549) (lf 1630403) (lf 1049465172316979368)) (node (node (lf 1543675923) (lf 123158187999296) (lf 1543675923) (lf 1543675923)) (lf 15906218149) (lf 1695949) (lf 16980549861)) (node (lf 13745371906056) (lf 32988906012692) (lf 6174711828) (lf 3227925)) (node (lf 53328528793629) (lf 103916399665309) (lf 53332690051105) (lf 3162463)))) (node (node (node (node (lf 286727) (lf 3244411) (lf 286727) (lf 286727)) (lf 88521357631641) (lf 1432179870104240174) (lf 59930162274341)) (node (node (lf 110510650499205) (lf 125354929586206) (lf 110510650499205) (lf 110510650499205)) (lf 1384489) (lf 47834058006599) (lf 139104127590573)) (node (node (lf 46730922074117) (lf 16912449603) (lf 46730922074117) (lf 46730922074117)) (lf 11745419407) (lf 15906480325) (lf 68727732019293)) (node (lf 120407194837147) (lf 104465551376534) (lf 119311374549144) (lf 3227943))) (node (node (node (lf 9463472261) (lf 117657408552976) (lf 9463472261) (lf 9463472261)) (lf 106113677861009) (lf 12819226783) (lf 4353927054535982366758)) (node (node (lf 112710479093893) (lf 98967321215016) (lf 112710479093893) (lf 112710479093893)) (lf 8560118009301034107016) (lf 7896134315035445444742) (lf 16040960209)) (node (node (lf 810733704834072708) (lf 123159664394326) (lf 810733704834072708) (lf 810733704834072708)) (lf 12953460911) (lf 16040730831) (lf 2048190)) (node (lf 103914654638235) (lf 3959840795) (lf 53332555767837) (lf 3309885))) (node (node (node (lf 4764917767) (lf 117657945423896) (lf 4764917767) (lf 4764917767)) (lf 55528894275589) (lf 106115557105825) (lf 57731139051561)) (node (node (lf 44533509398537) (lf 12080283700) (lf 44533509398537) (lf 44533509398537)) (lf 7315267629) (lf 8560226109437932765320) (lf 67078128943154)) (node (node (lf 14429659287) (lf 16912449643) (lf 14429659287) (lf 14429659287)) (lf 11289668610479358230546) (lf 123709085556881) (lf 3350935)) (node (lf 52231030431767) (lf 68723839311925) (lf 1135030266232520860) (lf 3195211))) (node (node (node (lf 22541666164741) (lf 117658213859356) (lf 22541666164741) (lf 22541666164741)) (lf 25841275035655) (lf 46734412161093) (lf 1007723)) (node (node (lf 225194276496244755) (lf 15772155968) (lf 225194276496244755) (lf 225194276496244755)) (lf 8707709976289488437388) (lf 1695939) (lf 974935)) (node (lf 88520954929289) (lf 101716973625493) (lf 52232641372183) (lf 3227927)) (node (lf 35736342749201) (lf 106115557138589) (lf 123709890961569) (lf 3342687)))) (node (node (node (node (lf 1597573) (lf 3342721) (lf 1597573) (lf 1597573)) (lf 88521357598865) (lf 12953575611) (lf 486445941139210276)) (node (node (lf 92919001391241) (lf 11274616867) (lf 92919001391241) (lf 92919001391241)) (lf 468400752277372964) (lf 56630687948871) (lf 1957999)) (node (node (lf 46732801122309) (lf 123158724870216) (lf 46732801122309) (lf 46732801122309)) (lf 1450033) (lf 15906480269) (lf 8389369917)) (node (lf 981886983818403986) (lf 12953526441) (lf 8255152219) (lf 3162411))) (node (node (node (lf 11074117765) (lf 9664552976) (lf 11074117765) (lf 11074117765)) (lf 7084274890716363292816) (lf 1581121) (lf 1071984270166999206)) (node (node (lf 25840603750407) (lf 109962437656616) (lf 25840603750407) (lf 25840603750407)) (lf 385059) (lf 44535120453701) (lf 16040730801)) (node (node (lf 17044108140551) (lf 138552827412566) (lf 17044108140551) (lf 17044108140551)) (lf 11879686313) (lf 1071971074416623758) (lf 1024065)) (node (lf 8117288054694580748428) (lf 16845873339) (lf 68725718556701) (lf 3326271))) (node (node (node (lf 13355786375) (lf 10201423896) (lf 13355786375) (lf 13355786375)) (lf 95119098552453) (lf 869299194305052832) (lf 128108608659625)) (node (node (lf 2951695242168969052168) (lf 126455917625396) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 7315365933) (lf 647245) (lf 2007219)) (node (lf 14429708439) (lf 1532083) (lf 14027399313) (lf 3326217)) (node (lf 7010483411371519295630) (lf 68723570810909) (lf 53332690001999) (lf 3342667))) (node (node (node (lf 40134926016521) (lf 10469859356) (lf 40134926016521) (lf 40134926016521)) (lf 10847144904496058220550) (lf 55531042086981) (lf 2056427)) (node (node (lf 14161207443) (lf 688195) (lf 14161207443) (lf 14161207443)) (lf 3288719375) (lf 1053962173398220994) (lf 8389615675)) (node (lf 7969714099905612644488) (lf 9002857885867424759956) (lf 119311441649815) (lf 3244315)) (node (lf 35736342732825) (lf 139101174472861) (lf 123709823844512) (lf 3309923)))) (node (node (node (node (lf 106662426886276) (lf 9663963152) (lf 106662426886276) (lf 106662426886276)) (lf 123705863954577) (lf 12953575583) (lf 9003056068993060733092)) (node (node (lf 7379454313395251101828) (lf 13422362659) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128104984289447) (lf 118211393167559) (lf 16040911023)) (node (node (lf 99516339626131) (lf 138551887888456) (lf 99516339626131) (lf 99516339626131)) (lf 35737416605737) (lf 6376005711) (lf 1139548161054703804)) (node (lf 51129237069845) (lf 106115288703129) (lf 14698569883) (lf 3326251))) (node (node (node (lf 13221798021) (lf 10200834072) (lf 13221798021) (lf 13221798021)) (lf 811043) (lf 4362575905) (lf 1908841)) (node (node (lf 113809185431687) (lf 125355600674856) (lf 113809185431687) (lf 113809185431687)) (lf 1433773) (lf 468414498119122952) (lf 130857723297968)) (node (node (lf 47830836371463) (lf 15772418144) (lf 47830836371463) (lf 47830836371463)) (lf 106114751733905) (lf 12396644407632502292496) (lf 3187075)) (node (lf 8117414157133615890572) (lf 9224227824150620029082) (lf 123709890977949) (lf 3260741))) (node (node (node (lf 11208417415) (lf 10469269532) (lf 11208417415) (lf 11208417415)) (lf 125905424130181) (lf 565315) (lf 15638241481)) (node (node (lf 7674638256168252850316) (lf 13087801408) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686285) (lf 745551) (lf 1859795)) (node (lf 18143619768341) (lf 33538661834773) (lf 14698569875) (lf 3211535)) (node (lf 1318945) (lf 95509714816837451367415836) (lf 12913153249393756454942) (lf 3195229))) (node (node (node (lf 79791760605869319544422404) (lf 98966650126366) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 127005338443943) (lf 125907840344261) (lf 13429788191944845393964)) (node (node (lf 15944596496403) (lf 15033172035) (lf 15944596496403) (lf 15944596496403)) (lf 7449468967) (lf 6241755205) (lf 16980599003)) (node (lf 7969822190145161560200) (lf 12819308711) (lf 118761685827734) (lf 3326241)) (node (lf 53330676293661) (lf 139100905906333) (lf 1859683) (lf 3342701))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (lf 87046201075363972919820312) (lf 1564735) (lf 1876069)) (node (node (lf 110511187370119) (lf 10603888670) (lf 110511187370119) (lf 110511187370119)) (lf 127005338427527) (lf 1026930679425286276) (lf 16980484269)) (node (node (lf 29139004497941) (lf 15436636262) (lf 29139004497941) (lf 29139004497941)) (lf 12819243183) (lf 14832771277) (lf 2072701)) (node (lf 10404369013426501148690) (lf 104465954128022) (lf 123709622395033) (lf 3326245))) (node (node (node (lf 2483200005) (lf 13087408144) (lf 2483200005) (lf 2483200005)) (lf 106113677893777) (lf 12819325087) (lf 4353927054535982596166)) (node (node (lf 86321394720901) (lf 15435874339) (lf 86321394720901) (lf 86321394720901)) (lf 8560081976655523119240) (lf 127008023109831) (lf 16040911023)) (node (node (lf 702645114753925252) (lf 876628) (lf 702645114753925252) (lf 702645114753925252)) (lf 97318524493969) (lf 7449862223) (lf 16846282943)) (node (lf 51129237020685) (lf 8254890043) (lf 51133398294557) (lf 3309875))) (node (node (node (lf 4764803079) (lf 13087473688) (lf 4764803079) (lf 4764803079)) (lf 55528894308389) (lf 106115691389089) (lf 7047274537)) (node (node (lf 927837190414786694) (lf 12080144436) (lf 927837190414786694) (lf 927837190414786694)) (lf 1417261) (lf 114912455598217) (lf 1007715)) (node (node (lf 118208171548823) (lf 138553766936676) (lf 118208171548823) (lf 118208171548823)) (lf 3959857203) (lf 123709085556937) (lf 3293443)) (node (lf 34636696870935) (lf 68723570860061) (lf 139103053652125) (lf 3260743))) (node (node (node (lf 22541666164743) (lf 13087506460) (lf 22541666164743) (lf 22541666164743)) (lf 810742502202318980) (lf 1728707) (lf 893035)) (node (node (lf 1812111379) (lf 125357211287616) (lf 1812111379) (lf 1812111379)) (lf 12684992653) (lf 1679555) (lf 16980549813)) (node (lf 17593863946248) (lf 29140413874196) (lf 5704810516) (lf 3277077)) (node (lf 18144022437905) (lf 139100906021045) (lf 6510338081) (lf 3211615)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277179) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88521357631633) (lf 1432179870104240158) (lf 486445941139456068)) (node (node (lf 92919001325701) (lf 126454441230366) (lf 92919001325701) (lf 92919001325701)) (lf 26940786663461) (lf 56630151028807) (lf 130307497500845)) (node (node (lf 46732801155093) (lf 16913031292) (lf 46732801155093) (lf 46732801155093)) (lf 16040452263) (lf 13758931085) (lf 68727731888189)) (node (lf 120407060603027) (lf 12953526453) (lf 123159866572952) (lf 3260711))) (node (node (node (lf 10000343173) (lf 123154966773776) (lf 10000343173) (lf 10000343173)) (lf 123705863905425) (lf 1564847) (lf 131407277777063)) (node (node (lf 918828891648401540) (lf 105564391079976) (lf 918828891648401540) (lf 918828891648401540)) (lf 385069) (lf 8486430125394151096454) (lf 16040960177)) (node (node (lf 810733705035423876) (lf 125358687682646) (lf 810733705035423876) (lf 810733705035423876)) (lf 11879702673) (lf 16040714439) (lf 1949886)) (node (lf 86322065875085) (lf 8254873627) (lf 68725987057693) (lf 3326269))) (node (node (node (lf 4765048839) (lf 123155503644696) (lf 4765048839) (lf 4765048839)) (lf 88253503491431971867082756) (lf 7121298999747529801888) (lf 7047028777)) (node (node (lf 2951623176328392572936) (lf 117659824472116) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 4094009381) (lf 8560262138234951729288) (lf 2056437)) (node (node (lf 10671546515) (lf 16913358972) (lf 10671546515) (lf 10671546515)) (lf 1482931) (lf 14027432081) (lf 3178761)) (node (lf 2287540397372235497486) (lf 35738221912093) (lf 1135028616763637916) (lf 3244363))) (node (node (node (lf 40133852209157) (lf 123155772080156) (lf 40133852209157) (lf 40133852209157)) (lf 56628003282983) (lf 55531042054213) (lf 1941739)) (node (node (lf 10134659219) (lf 138551351017536) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 1794255) (lf 7986798679)) (node (lf 119307817394327) (lf 134702322458773) (lf 64877494984774) (lf 3277079)) (node (lf 53328528793617) (lf 139101174472885) (lf 123709622460577) (lf 3162467)))) (node (node (node (node (lf 1204359) (lf 83572547584016) (lf 1204359) (lf 1204359)) (lf 106113677910169) (lf 106115691405471) (lf 9003074085041039229124)) (node (node (lf 110511187435657) (lf 12080021539) (lf 110511187435657) (lf 110511187435657)) (lf 468396903785332744) (lf 56630687883271) (lf 1648378493627121710)) (node (node (lf 83417800140907063963435012) (lf 125357748158536) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35737416622121) (lf 8707854109071898083468) (lf 68726792364093)) (node (lf 981886983952621714) (lf 12953526425) (lf 8255168603) (lf 3195179))) (node (node (node (lf 13221601413) (lf 138548129792016) (lf 13221601413) (lf 13221601413)) (lf 303139) (lf 35738356260897) (lf 1044962122311188646)) (node (node (lf 9961593105863934074886) (lf 11274977320) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 483375) (lf 40136939708425) (lf 15906709713)) (node (node (lf 47830836387863) (lf 125359358771296) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766673) (lf 1712209) (lf 794689)) (node (lf 8117414157133615939732) (lf 12819325083) (lf 105181121531399715726917660) (lf 3350935))) (node (node (node (lf 10134610055) (lf 15771828248) (lf 10134610055) (lf 10134610055)) (lf 125905692598437) (lf 869299194036617376) (lf 15638257865)) (node (node (lf 97316511015049) (lf 12080472116) (lf 97316511015049) (lf 97316511015049)) (lf 3984766962290204639244) (lf 745549) (lf 2056419)) (node (lf 14429642887) (lf 1466515) (lf 15101206673) (lf 3178765)) (node (lf 720663361889681550) (lf 68723570745373) (lf 53332690001951) (lf 3211601))) (node (node (node (lf 40134926082057) (lf 138548935098396) (lf 40134926082057) (lf 40134926082057)) (lf 10847144907794593103878) (lf 55531042021381) (lf 1941613)) (node (node (lf 14161240211) (lf 1597524) (lf 14161240211) (lf 14161240211)) (lf 7449485359) (lf 1679437) (lf 8255135803)) (node (lf 7969822190145161576596) (lf 9002839869819446395028) (lf 118761685926086) (lf 3326235)) (node (lf 53328528777241) (lf 103915996946589) (lf 123709823778976) (lf 3342691)))) (node (node (node (node (lf 1089541) (lf 92368640737296) (lf 1089541) (lf 1089541)) (lf 123708011454623) (lf 1581247) (lf 9003074083391570215076)) (node (node (lf 7379454317793297612932) (lf 688163) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 101716168335497) (lf 127007486189767) (lf 1958095)) (node (node (lf 86321931657349) (lf 14362001492) (lf 86321931657349) (lf 86321931657349)) (lf 26941055115281) (lf 7449747535) (lf 1139548161054572732)) (node (lf 51131384569883) (lf 101716973658265) (lf 1126020867820241050) (lf 3211569))) (node (node (node (lf 7231862348606289805445) (lf 92369177608216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1351717) (lf 4362477601) (lf 7047274597)) (node (node (lf 96217938927759) (lf 126455112319016) (lf 96217938927759) (lf 96217938927759)) (lf 1532077) (lf 468418346611163144) (lf 1071986469257216176)) (node (node (lf 10256524826167014998022) (lf 138553498501216) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12953460905) (lf 123709085573321) (lf 3195139)) (node (lf 1302559) (lf 1548349) (lf 139103053766813) (lf 3293509))) (node (node (node (lf 13355901063) (lf 92369446043676) (lf 13355901063) (lf 13355901063)) (lf 99517413499013) (lf 581699) (lf 15638241449)) (node (node (lf 7674638256168252850312) (lf 109964048269376) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906250925) (lf 745539) (lf 1859763)) (node (lf 13745439023113) (lf 29140480991253) (lf 981902380672499858) (lf 3244303)) (node (lf 18144022470681) (lf 106115557187765) (lf 1843297) (lf 3277149))) (node (node (node (lf 84122371432583) (lf 105563719991326) (lf 84122371432583) (lf 84122371432583)) (lf 11342766215) (lf 112713432342661) (lf 16980484325)) (node (node (lf 46730922074131) (lf 15033983072) (lf 46730922074131) (lf 46730922074131)) (lf 7449600047) (lf 7315497029) (lf 16980598971)) (node (lf 17044376608787) (lf 12819308695) (lf 118211594469526) (lf 3178789)) (node (lf 35736342700049) (lf 7084401006900703232156) (lf 6913040483) (lf 3211631))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (lf 87046201075363972919820304) (lf 35738356244511) (lf 59930162520133)) (node (node (lf 84122371432581) (lf 117658348077086) (lf 84122371432581) (lf 84122371432581)) (lf 15503515783) (lf 1026932878448541828) (lf 15906480301)) (node (node (lf 46731190542357) (lf 1925187) (lf 46731190542357) (lf 46731190542357)) (lf 16040468655) (lf 15906513101) (lf 8389615709)) (node (lf 87421711769747) (lf 101167016493206) (lf 123159866687688) (lf 3162407))) (node (node (node (lf 4630683653) (lf 109960827043856) (lf 4630683653) (lf 4630683653)) (lf 123705863938193) (lf 1564859) (lf 4353927054535982596134)) (node (node (lf 95118293082253) (lf 1925155) (lf 95118293082253) (lf 95118293082253)) (lf 8560118005452542083208) (lf 118211393151111) (lf 16040714415)) (node (node (lf 810733705035423890) (lf 1925204) (lf 810733705035423890) (lf 810733705035423890)) (lf 11879702697) (lf 6375989263) (lf 2048238)) (node (lf 2213753419977885646860) (lf 4228341811) (lf 53332555767885) (lf 3178813))) (node (node (node (lf 4764852231) (lf 109961363914776) (lf 4764852231) (lf 4764852231)) (lf 55528088969221) (lf 106115557171377) (lf 7047258185)) (node (node (lf 927837191354310790) (lf 13087703092) (lf 927837191354310790) (lf 927837191354310790)) (lf 3288703013) (lf 8560262142083443769540) (lf 1007667)) (node (node (lf 10268893319) (lf 15435915366) (lf 10268893319) (lf 10268893319)) (lf 3557187603) (lf 14027432137) (lf 3318163)) (node (lf 34636696838159) (lf 35738221977645) (lf 1135030266232520908) (lf 3342663))) (node (node (node (lf 40133852209159) (lf 109961632350236) (lf 40133852209159) (lf 40133852209159)) (lf 1026915284316102788) (lf 1859779) (lf 909419)) (node (node (lf 3422724115) (lf 126456722931776) (lf 3422724115) (lf 3422724115)) (lf 15906349229) (lf 1794253) (lf 16443547829)) (node (lf 17593863929864) (lf 32988905898004) (lf 50583239688212) (lf 3293461)) (node (lf 35736342749209) (lf 139100906021021) (lf 6510321697) (lf 3277151)))) (node (node (node (node (lf 1106053) (lf 3309947) (lf 1106053) (lf 1106053)) (lf 106113677910173) (lf 1432179870104141854) (lf 486445941139456036)) (node (node (lf 110511187370117) (lf 10604077086) (lf 110511187370117) (lf 110511187370117)) (lf 22542605918217) (lf 56630687899719) (lf 139104127393965)) (node (node (lf 46731190509573) (lf 13422461000) (lf 46731190509573) (lf 46731190509573)) (lf 16040583343) (lf 15906611405) (lf 8389501021)) (node (lf 120409073885339) (lf 12416622761) (lf 1794139) (lf 3309863))) (node (node (node (lf 11074084997) (lf 125353990062096) (lf 11074084997) (lf 11074084997)) (lf 123708011454617) (lf 1564831) (lf 131407143297191)) (node (node (lf 17043571204103) (lf 11274838056) (lf 17043571204103) (lf 17043571204103)) (lf 483373) (lf 8486466157489704943750) (lf 16040927441)) (node (node (lf 1237015) (lf 126458199326806) (lf 1237015) (lf 1237015)) (lf 106114751766697) (lf 13893165199) (lf 16779165886)) (node (lf 121508719730843) (lf 12819341499) (lf 68725718556749) (lf 3211583))) (node (node (node (lf 10134560903) (lf 125354526933016) (lf 10134560903) (lf 10134560903)) (lf 88255274414894044026257412) (lf 869299194305118384) (lf 15638257893)) (node (node (lf 2951695233922430500872) (lf 123157382692916) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 3020201997) (lf 8560262142083443769480) (lf 2007267)) (node (lf 14429642899) (lf 12550840499) (lf 15101206729) (lf 3211529)) (node (lf 3468267126628559306766) (lf 33538661785629) (lf 1135030266232406172) (lf 3260747))) (node (node (node (lf 22541666230281) (lf 125354795368476) (lf 22541666230281) (lf 22541666230281)) (lf 56627600613383) (lf 46734143692805) (lf 1958123)) (node (node (lf 14161191059) (lf 13422362691) (lf 14161191059) (lf 14161191059)) (lf 3288719399) (lf 1925327) (lf 2056315)) (node (lf 119307817394325) (lf 6936804533563976614036) (lf 64877494984726) (lf 3293463)) (node (lf 53330676293663) (lf 106115557073053) (lf 123709823844560) (lf 3195235)))) (node (node (node (node (lf 1597575) (lf 85771570872336) (lf 1597575) (lf 1597575)) (lf 123705863954585) (lf 12953575611) (lf 9003074085041039229092)) (node (node (lf 110512261177481) (lf 12885426211) (lf 110512261177481) (lf 110512261177481)) (lf 468400752277372936) (lf 98530627489893313900199942) (lf 1958119)) (node (node (lf 86321931657363) (lf 126457259802696) (lf 86321931657363) (lf 86321931657363)) (lf 26941189333009) (lf 1695823) (lf 563017030879117372)) (node (lf 1286173) (lf 12416524441) (lf 549490837760466970) (lf 3244331))) (node (node (node (lf 11074183301) (lf 85772107743256) (lf 11074183301) (lf 11074183301)) (lf 319523) (lf 35738221944865) (lf 1071984270166769830)) (node (node (lf 9961593105864873598982) (lf 117659019165736) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 876603) (lf 468418346611163204) (lf 15906513073)) (node (node (lf 47830433718279) (lf 126458870415456) (lf 47830433718279) (lf 47830433718279)) (lf 12953460909) (lf 53331750363153) (lf 211114554818624)) (node (lf 8117414157133615939724) (lf 16845889723) (lf 105181121517887267174711324) (lf 3178821))) (node (node (node (lf 11208351879) (lf 138548666662936) (lf 11208351879) (lf 11208351879)) (lf 99517145063557) (lf 869298094524989600) (lf 15638257833)) (node (node (lf 6493974569610265067656) (lf 138550545711156) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686309) (lf 876621) (lf 2056403)) (node (lf 7895918115861830975622) (lf 12550824083) (lf 14698602707) (lf 3244301)) (node (lf 855771900802187414) (lf 95507501207548606221221916) (lf 52232909938719) (lf 3342673))) (node (node (node (lf 79791760533807327459983364) (lf 10603487262) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11745435815) (lf 97926090784102505085681668) (lf 68726792429613)) (node (node (lf 7748434236364146507923) (lf 14362001475) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243495) (lf 5436448837) (lf 13946297033705294348346)) (node (lf 7969822186296669536392) (lf 9002857884217955877012) (lf 118761685926038) (lf 3211553)) (node (lf 35736342732817) (lf 139100905971885) (lf 123709555343520) (lf 3178861)))) (node (node (node (node (lf 1409359877) (lf 98965710602256) (lf 1409359877) (lf 1409359877)) (lf 88521223381137) (lf 106115691307167) (lf 9003074085041038983332)) (node (node (lf 24740957921293) (lf 14362001443) (lf 24740957921293) (lf 24740957921293)) (lf 128105521160359) (lf 127008023060679) (lf 1958063)) (node (node (lf 99516339658901) (lf 15033172052) (lf 99516339658901) (lf 99516339658901)) (lf 35737416572945) (lf 6375989319) (lf 1139548160517701820)) (node (lf 33537319477269) (lf 106115288604825) (lf 1810525) (lf 3244337))) (node (node (node (lf 1105927) (lf 98966247473176) (lf 1105927) (lf 1105927)) (lf 29140078370853) (lf 292768064666468384) (lf 57731273498697)) (node (node (lf 113810124972175) (lf 11275165736) (lf 113810124972175) (lf 113810124972175)) (lf 1925293) (lf 468418346611146760) (lf 130857723101360)) (node (node (lf 10268893331) (lf 126459138850916) (lf 10268893331) (lf 10268893331)) (lf 11879653521) (lf 14027448521) (lf 3227907)) (node (lf 52229017165851) (lf 35738222026805) (lf 139103322218701) (lf 3342661))) (node (node (node (lf 13356032135) (lf 98966515908636) (lf 13356032135) (lf 13356032135)) (lf 125906229502117) (lf 811075) (lf 128108474212521)) (node (node (lf 7674638256168252833928) (lf 12885590080) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684992677) (lf 876635) (lf 1728691)) (node (lf 18143619751945) (lf 33538661720085) (lf 51132995510293) (lf 3326223)) (node (lf 18144022470673) (lf 106115557187741) (lf 53332690051153) (lf 3293533))) (node (node (node (lf 92918464454791) (lf 10603749406) (lf 92918464454791) (lf 92918464454791)) (lf 15503532199) (lf 125907571875973) (lf 15906676941)) (node (node (lf 46731190509587) (lf 15301640259) (lf 46731190509587) (lf 46731190509587)) (lf 7449468943) (lf 5167947789) (lf 2056411)) (node (lf 32437673631771) (lf 12416508055) (lf 123709622509769) (lf 3195173)) (node (lf 53328528744465) (lf 9298023808194401697964) (lf 106993846205060452603936802) (lf 3244399))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (lf 87046201075363972785569808) (lf 35738356146207) (lf 55531981545509)) (node (node (lf 92918464454789) (lf 123155906297886) (lf 92918464454789) (lf 92918464454789)) (lf 1035923583082487942) (lf 1630279) (lf 139104127590605)) (node (node (lf 29138736029701) (lf 1597547) (lf 29138736029701) (lf 29138736029701)) (lf 12819226791) (lf 14832738501) (lf 8389615677)) (node (lf 102815008792731) (lf 104465954029718) (lf 123159866687640) (lf 3211559))) (node (node (node (lf 4630814725) (lf 9664364560) (lf 4630814725) (lf 4630814725)) (lf 123708011454621) (lf 12819325087) (lf 4353900032388126785574)) (node (node (lf 112710479126669) (lf 16912449571) (lf 112710479126669) (lf 112710479126669)) (lf 8560118009301034123400) (lf 127008023044231) (lf 16040960233)) (node (node (lf 810731505810817156) (lf 16912449620) (lf 810731505810817156) (lf 810731505810817156)) (lf 106114751783057) (lf 14027448519) (lf 16779165886)) (node (lf 3394471143134332141580) (lf 8254906427) (lf 68725987057749) (lf 3244349))) (node (node (node (lf 2617434119) (lf 10201235480) (lf 2617434119) (lf 2617434119)) (lf 55528894341157) (lf 106115557171361) (lf 7047258153)) (node (node (lf 1187857) (lf 109963242962996) (lf 1187857) (lf 1187857)) (lf 4094042157) (lf 7969930299079227113608) (lf 811059)) (node (node (lf 118207768879239) (lf 138553901154406) (lf 118207768879239) (lf 118207768879239)) (lf 3959840787) (lf 15101206733) (lf 3326211)) (node (lf 52228882882575) (lf 35738221977629) (lf 1008927827197264028) (lf 3162443))) (node (node (node (lf 40134925950983) (lf 10469670940) (lf 40134925950983) (lf 40134925950983)) (lf 1368103) (lf 1613893) (lf 876643)) (node (node (lf 3422740499) (lf 12885778496) (lf 3422740499) (lf 3422740499)) (lf 15906218125) (lf 1925325) (lf 974951)) (node (lf 88520954929301) (lf 103916265447589) (lf 1761367) (lf 3211543)) (node (lf 53328528793625) (lf 106115557138605) (lf 436900847076114464) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3342715) (lf 1204357) (lf 1204357)) (lf 123705863954589) (lf 1432179320012783646) (lf 468429893160960036)) (node (node (lf 110512261111941) (lf 138549069316126) (lf 110512261111941) (lf 110512261111941)) (lf 26940786647049) (lf 47833655336967) (lf 9298226494919463764140)) (node (node (lf 46732801187861) (lf 117661166649416) (lf 46732801187861) (lf 46732801187861)) (lf 16040452239) (lf 14832738445) (lf 8389500989)) (node (lf 837756402579759250) (lf 12416622745) (lf 6376104027) (lf 3326247))) (node (node (node (lf 13221568645) (lf 126453501706256) (lf 13221568645) (lf 13221568645)) (lf 123708011454609) (lf 12819226783) (lf 1071984270166999238)) (node (node (lf 25840603766799) (lf 13087604776) (lf 25840603766799) (lf 25840603766799)) (lf 876589) (lf 1646665) (lf 16040927409)) (node (node (lf 47830433718291) (lf 15772336214) (lf 47830433718291) (lf 47830433718291)) (lf 97318390276241) (lf 16040714383) (lf 1024097)) (node (lf 6936696433977169445004) (lf 12685107355) (lf 51132995575837) (lf 3244351))) (node (node (node (lf 11208302727) (lf 126454038577176) (lf 11208302727) (lf 11208302727)) (lf 99517413531813) (lf 869299194305118368) (lf 128108608659657)) (node (node (lf 2951695242168969052172) (lf 125356405981236) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 7315234853) (lf 8560262142083443753096) (lf 2007251)) (node (lf 10671546503) (lf 12148170899) (lf 123709085524113) (lf 3227913)) (node (lf 88521357615255) (lf 68723570810925) (lf 53332690034775) (lf 3293515))) (node (node (node (lf 40133852274697) (lf 126454307012636) (lf 40133852274697) (lf 40133852274697)) (lf 10846892702916925472774) (lf 55530236715013) (lf 1925347)) (node (node (lf 10403111059) (lf 13423370312) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 1794243) (lf 8389615707)) (node (lf 6789122479188201341064) (lf 9002857885867424759972) (lf 64877025083414) (lf 3326231)) (node (lf 18143888220177) (lf 139101174472877) (lf 1013430876934635680) (lf 3228003)))) (node (node (node (node (lf 1597587) (lf 86871082516496) (lf 1597587) (lf 1597587)) (lf 106113677910161) (lf 12953575599) (lf 8707908163813707907236)) (node (node (lf 110512261243017) (lf 1597475) (lf 110512261243017) (lf 110512261243017)) (lf 468400752277356552) (lf 98531217785703672605851654) (lf 16040911055)) (node (node (lf 99516071190675) (lf 13422649416) (lf 99516071190675) (lf 99516071190675)) (lf 35737416622097) (lf 5436465223) (lf 1139548161054703836)) (node (lf 33537051025429) (lf 106115288703145) (lf 14832853147) (lf 3309867))) (node (node (node (lf 13221666949) (lf 86871619387416) (lf 13221666949) (lf 13221666949)) (lf 417827) (lf 4362575921) (lf 1071983720075411622)) (node (node (lf 87420906365063) (lf 123156577386536) (lf 87420906365063) (lf 87420906365063)) (lf 10994736881380318609442) (lf 360328107062231048) (lf 130857723298000)) (node (node (lf 47830836371475) (lf 15033262176) (lf 47830836371475) (lf 47830836371475)) (lf 11879686289) (lf 12396576851988690042896) (lf 3162371)) (node (lf 8117414155484147122316) (lf 16845856923) (lf 139103322218715) (lf 3227973))) (node (node (node (lf 13355835527) (lf 86871887822876) (lf 13355835527) (lf 13355835527)) (lf 125906229469349) (lf 1597507) (lf 128108608430249)) (node (node (lf 7674566190327676371080) (lf 12885450816) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12685025453) (lf 647235) (lf 2056371)) (node (lf 1253401) (lf 1482805) (lf 14430134419) (lf 3260685)) (node (lf 855771900802154638) (lf 95509714830349899919622172) (lf 52232641437727) (lf 3178845))) (node (node (node (lf 79791760605864921497911300) (lf 92369580261406) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 96218610196615) (lf 97926681079912863791333380) (lf 13429720636300764741676)) (node (node (lf 1220629) (lf 14362894422) (lf 1220629) (lf 1220629)) (lf 3154436111) (lf 6241787981) (lf 2072827)) (node (lf 7969822190145161576584) (lf 9002857885867424645268) (lf 972895731106496662) (lf 3244321)) (node (lf 53328528777233) (lf 139100905971869) (lf 1013430876934635680) (lf 3309933)))) (node (node (node (node (lf 4630585349) (lf 105562780467216) (lf 4630585349) (lf 4630585349)) (lf 106113677893785) (lf 12953575599) (lf 1892455)) (node (node (lf 9887797121270329483268) (lf 15033172003) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 6789194545579406164104) (lf 118210990497927) (lf 16040714415)) (node (node (lf 99516071190661) (lf 15301640276) (lf 99516071190661) (lf 99516071190661)) (lf 11215908654132681342992) (lf 7449731143) (lf 9335178535360133824700)) (node (lf 51129505521685) (lf 864792845361676440) (lf 53332555817045) (lf 3162419))) (node (node (node (lf 1543577607) (lf 105563317338136) (lf 1543577607) (lf 1543577607)) (lf 55528357437477) (lf 106115691421873) (lf 57731273498665)) (node (node (lf 113811198713999) (lf 138549740404776) (lf 113811198713999) (lf 113811198713999)) (lf 1532079) (lf 114912455614661) (lf 130857454665904)) (node (node (lf 118207768879251) (lf 15301697636) (lf 118207768879251) (lf 118207768879251)) (lf 12953460881) (lf 15101206735) (lf 3252619)) (node (lf 52229017165847) (lf 35738222026781) (lf 123709890863261) (lf 3211591))) (node (node (node (lf 1122313) (lf 105563585773596) (lf 1122313) (lf 1122313)) (lf 125905692565637) (lf 1614019) (lf 15638012073)) (node (node (lf 1204243) (lf 117660629778496) (lf 1204243) (lf 1204243)) (lf 11611185293) (lf 12175328519692063703106) (lf 1126034062429536434)) (node (lf 17593863946260) (lf 32988906012708) (lf 6174711876) (lf 3178773)) (node (lf 35736342749213) (lf 139101174472891) (lf 6510338141) (lf 3342685))) (node (node (node (lf 110510650499207) (lf 13087522846) (lf 110510650499207) (lf 110510650499207)) (lf 11745419399) (lf 125907840311429) (lf 15906676909)) (node (node (lf 46732801122323) (lf 15302418532) (lf 46732801122323) (lf 46732801122323)) (lf 4058562945784431820814) (lf 7315628109) (lf 2056379)) (node (lf 50029859676187) (lf 12819161239) (lf 123709622509721) (lf 3260709)) (node (lf 53330676293657) (lf 9298023808194401632412) (lf 15504023779) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15aa37ac6690de9 0x17442b5494d891a 0x1b441bb494f8922 0x96c1f9836d86da) (w 0xd2c1c143778242 0x48412a836c92a3 0xb7416f81ae92a7 0x105420f82c092ab)) (q (w 0x1c84365871c882b 0x1c8608583608e3b 0x255e1f4839906e1 0x10ac393830b0711) (w 0x1c741f283f90582 0x185c366861c92b3 0x187618780c28c2f 0x1c924adc6db0c61))) (q (q (w 0xebc0c9495d8daa 0x1c5a4afc1b10372 0x4640d749618dee 0x12642bc4963830a) (w 0x259e081836092cb 0x233a3c5c7ff0f15 0x247a4b4c8d50cf6 0x223a4b5c9270cf6)) (q (w 0x25b649d88eb0436 0x25be1cd83991155 0x104e209841d0581 0x1c6a20ec5fb0c45) (w 0x84c44349718dee 0x15342f64973845a 0x25de1f5897092eb 0xfac4bcc6e312e1)))) (q (q (q (w 0x1bdc1fa871a92f7 0x25fe21782c092fb 0x260648e85831219 0x1c9a4c1c4210e51) (w 0x223c37b841b0d2a 0x10b41c349859116 0x26262168382930f 0x22ac46d865d11c5)) (q (w 0x263633d86129317 0x263e1c983951155 0x263c41d8391107d 0x264e24e85769323) (w 0x25bc41d8397107d 0x236c2c188e0932b 0x22042c18886932f 0x266e37b87189333))) (q (q (w 0x24ca4cec49f0af1 0x1d9c09d499f8c76 0x268619682c08ecf 0x17da4d1c33b08a9) (w 0x160c43549a58a9a 0x19ec38e49a790ca 0x1d163a2876c9353 0x25bc460839d1151)) (q (w 0x26ae37188c88edb 0x137c3cb87e70f9d 0x1a7416049ad856e 0x26c613d8384935f) (w 0x624d9c33b0899 0x93c1b649b5893e 0x26e634e86b8936f 0xfac38d49bb8cf6))))) (q (q (q (q (w 0x108422949bd8dc6 0x1d243cc49bf8426 0x9ec1c34799856e 0x270e21081d69383) (w 0x1c6a4e2c6c70c1d 0x1da24e3c3f70dc6 0xe5445447699006 0xe5442d49c9871e)) (q (w 0x132c28084cc9397 0x1dbe3a4876e939b 0x22f24e7c2d50581 0x1a0438e49d1872a) (w 0x1bdc4e349d38b86 0x275e1fb837093ab 0xb024ecc275070d 0x8b446049db884a))) (q (q (w 0x11844da49dd919a 0x24a411688de936b 0x88410f88e093bf 0x884104888693c3) (w 0x2796339871c93c7 0x166a4f3c6dd0709 0x16f42f649e98df2 0x1e5e3cb82b693d7)) (q (w 0x1ada4f6c5c1138d 0x1b4438b49ef8a12 0x166a4acc95913e3 0xaa20c5c5590316) (w 0x93c15449f38662 0xcec22949f5865a 0x1a0c19886c093ef 0x270e10d89c293f3)))) (q (q (q (w 0x275a43fc87f0031 0xa9a4ebc34b0dc6 0x27f632f89fb8676 0x27fe10f83f108a9) (w 0x5e2500c24306c9 0x1c0436f4a038236 0x281e0f68836940b 0x1cf2504c6f70e49)) (q (w 0x2c3ca8a0b9006 0xf8c1fa82c0941b 0x2c50587ca941f 0x1b5c3964a0b89be) (w 0x284e40187ca9423 0x35a50ac3bb06e1 0xfe41604a17814e 0x1d243a34a1987ca))) (q (q (w 0x108c16e82c08e8f 0xd2c4a8837306e2 0x286e1a886de8e93 0x28762af84670c25) (w 0xb0250fc2430521 0x1be436f4a2186a2 0x289608785609447 0x19243074a278b52)) (q (w 0x10442274a298486 0x238c23588da9457 0x149c34284f0945b 0x28be23086bf0d72) (w 0x28c635f82db0d6d 0xb02519c6b70d1e 0xfb42094a358dfe 0x28de106845508a6)))))) (q (q (q (q (q (w 0x217251cc46b0abd 0x1cf40054a3b820a 0xc04226473d8e7e 0x11ac432473f860e) (w 0xc042284a3d90da 0x14143474a3f860e 0x12e2520c6b90d7e 0x61c0ea4a438c92)) (q (w 0x291e0368162948b 0x290a502c5551409 0x11ac4674a4380e6 0x4b40af4a49918e) (w 0xa0451083829497 0x293e01c8482949b 0xdba528c0f70ac9 0xed436f4a538696))) (q (q (w 0x295613c82c0876b 0x294a506ca0d056d 0x1e5415b4a5784ba 0x1f2e3e584de8f2b) (w 0xb0252cc3db0581 0x217c1f0c3f307c2 0x6242cd4a5b91d2 0xb741b84a5d8dfa)) (q (w 0x2986085836294bf 0x185251dc10b1475 0x7cc42f4a638d12 0x16942af4a6583fe) (w 0x1ce439b800a94cf 0x1ce62d485608e6f 0x106c3934a6990e6 0x28d63388a3494d7)))) (q (q (q (w 0x29b6119823714c1 0x1c9a537c4670abd 0x1ac0b24a718dee 0x29d6216872c94e7) (w 0x362083c10702c9 0x109c3964a77814a 0x29ee07b856094f3 0x35253eca2d0abd)) (q (w 0x1bfc53c4a7f8612 0x2a0618480c294f3 0x15ba541c09702f1 0x28444c44a85825a) (w 0x2962543c141085a 0xb741ff4a5987ce 0xd8c363860c9513 0x1afc28286b89517))) (q (q (w 0x2a3e18480c4951b 0x1582548c0730529 0x5fc4d64a938b62 0x1a9c1744a9582fa) (w 0x340aa46a7866a 0x1a8c1604a97801e 0xb5c1ee82c09533 0x15ca54dc453089e)) (q (w 0x155c2bb4a9d8aaa 0x11ac2b14a9f829a 0x115416a836c9543 0x2a9620d87289547) (w 0x2a9e039806d1049 0x252e1f5894b14b1 0xb02554c1331105 0x158a1eec3dd07da))))) (q (q (q (q (w 0x262443d4aab945a 0xdba556c12d0266 0x2abe15d834d04ca 0xe12558c22708a9) (w 0x18c2559c05b00ba 0x99c3124ab58bfe 0x115420b83dc956f 0xf745154ab988a6)) (q (w 0x2ae419a83290582 0x2af6375856e9577 0x113c22a83350825 0x12bc5248562957f) (w 0x2b0e29f85f49583 0xa1a562c5b90be1 0xe041c18301028a 0x280e0468a02958f))) (q (q (w 0x106c393862b0701 0xdc41d68a889593 0x1b5c1b84a8986e6 0x158c2ce80f70e36) (w 0xcd41604acb8abe 0x113c22a8411082e 0x2b3e2438626959b 0xe02568c1870771)) (q (w 0x190c48a4ad38836 0x19ec38c4ad58c96 0x2b662bf817695af 0x273a56dc48d0add) (w 0x121c25d49cf8606 0x2b7e374856c95bb 0x2b8636686db06e5 0x1afa282c5050bed)))) (q (q (q (w 0x2a571c6590a9a 0x193431947478e8e 0x1c425e4ae58bfe 0x2ba61948a5895cf) (w 0xe12535c6cb14d5 0x105c52c4aeb850a 0x75a576c45508a6 0x10ac4ed4aef8176)) (q (w 0x1b94130837293b7 0x2bce185838095e3 0x2bd637b842b0e4e 0xd2c4a883070709) (w 0x189257cc2c115ef 0x297c1b94afb8bf6 0xec61d886de94bf 0x254257ec301070d))) (q (q (w 0x17ec3134aff93b6 0x2c0e375848d1603 0x283a582c41b12a1 0x1c9a583c34b15ea) (w 0x194c2664b09946a 0x15406a4b0b8a9a 0x104c2294b0d809e 0xf7c16044138436)) (q (w 0x43c5494b0f87de 0xae415f84009623 0x2c3c1828a708803 0x2c562ff862e9627) (w 0x2bf620b8afd08a5 0x223a58bc419070d 0x1a7451a4b198e62 0x1eda58dc72b0e52))))))) (q (q (q (q (q (q (w 0x284e23b84df1426 0x2c761a581411311 0x1a5453c897f1635 0x2bb45748acc92ff) (w 0xf9c19a845494f3 0x2bb6369861a95d3 0x109c3944b1f8e2e 0x250a590ca350582)) (q (w 0x992591c91908d6 0x1872592c03105be 0x154547461d8a5e 0x2a0602a8a80951f) (w 0x12aa256c4610959 0x119430044ab88c2 0x12a623084a88c03 0x12122adc4630ab5))) (q (q (w 0x117c240448588be 0x120e22f84828903 0x1a3a4b2c57d12c9 0x117c527468f8cd6) (w 0x2c161c58b04949f 0x255a58ec38f1639 0x198c33c4957823a 0x19de33186768cf3)) (q (w 0x9ba138c23504e1 0x8d4139426f846a 0xd2611b834884e7 0x125223bc45908ed) (w 0x116c24b449588b6 0x92e119824a892f 0x11d2349c6650d25 0x199c2fe447588b2)))) (q (q (q (w 0x936119824c8bfb 0x26724bec6e312f9 0xe5c4fa4b278afa 0x298e3708a6293eb) (w 0x2532581c63d1605 0x1bac4a7494d8dd6 0x2c7e3708b1e929f 0x18a215ec2bd145d)) (q (w 0x2bdc3a44a2f8dd6 0x256637b89588e93 0x2b6a565c6e31595 0x1d0c0054adb8dd6) (w 0x1cee39d800a8e87 0xada005c7410015 0x1e4c15b47418f22 0x1e463d08348856f))) (q (q (w 0xd223c9c7a30691 0x1f1c26f43498f3e 0x1e863e484de8f3f 0x137a3d1c7cd09bd) (w 0x1f4426f47c78f9e 0x1f263f785fc89bf 0x17f23e6c7f30bf9 0x1fc42fe47cf8fda)) (q (w 0x17f63f585fc8fa3 0x1bd23f5c80b0de9 0x203437a47ed901e 0x1bd640486f48fdf) (w 0x1f823c2c8050f09 0x20143a047e1900a 0xd2640283488e83 0x17f23cfc8050f3d))))) (q (q (q (q (w 0x201c3be45fd900a 0x1f6640387d88efb 0xada39dc8070e75 0x201c3d042b7900e) (w 0x1f3e40387ce8f43 0x1d823a7c8030e9d 0x200c3c447619006 0x1ede40187b68f13)) (q (w 0x1f223e0c8030f81 0x1ffc3bf47c99006 0x1ee63ff87b88eff 0x1f0a3abc7ff0ead) (w 0x1ffc00547c38ffe 0x1e8e3ff87a28017 0x1eea3b2c7e70ec9 0x1f9c3ee47bb8fce))) (q (q (w 0x1d0e3f387428fbb 0x1ec23e3c7e70f8d 0x1ecc3ae47b18f66 0x1e0e3d987828ebb) (w 0x1e3a3b9c7b30ee5 0x1ecc3a8478f8f66 0x1eae3d987aa8ea3 0x623bcc7b30ef1)) (q (w 0x118c00c44e989d2 0x117e22f801888c7 0x623d9c8970031 0x115c00c47e7920e) (w 0x1186230801888af 0x62232c4650031 0x13bc00c44e389c6 0x1fc6457801889df)))) (q (q (q (w 0x623f9c8ff0031 0x23cc00c47ff91de 0x201646c80189007 0x62403c90b0031) (w 0x240c00c480991ee 0x203642180189017 0x62407c8fb0031 0x208c00c4843918a)) (q (w 0x6643180189047 0x13c200bc01709e1 0x5427840118022 0x13c611c87cc802b) (w 0x17f23e6c2390fa1 0x8e43e745fd8472 0x1f2611c87c88f9f 0x2c4a3e8ca4d070d))) (q (q (w 0x90c545443f887e 0x51409e880490c7 0x22be1218610912f 0x231612189c506bd) (w 0x23661e383c910e5 0x23be1a283431419 0x23ce1b283610482 0x19642a6847d099d)) (q (w 0x23ee13e863291ef 0x1b0437d833107f5 0x1b8433d871d0e2e 0x151c35b48ff8cb6) (w 0xffc1b849038cfa 0xffe36b86ff14be 0x158a483c9db0705 0x197c266490b821e)))))) (q (q (q (q (q (w 0x13ec4d649c58a9a 0x183430786630592 0x231c24688d0949b 0x2c4e34a86b89517) (w 0x17543e34b298caa 0x9541b94b2b8bae 0x2cbe371834b165b 0x2cc648f86451219)) (q (w 0x17b21ffc6cb07fd 0x191448c4b338a7e 0x10944e74b359286 0x256c15382a50702) (w 0x256e13e86950caa 0x2cde34a827d0c61 0xd7a59cc06d052d 0x107c2294b3b8486))) (q (q (w 0x2cf62278b0f087e 0xd3459fc03506dd 0x2c940dc4aaf955e 0x4142b24b4186da) (w 0x2d1608281649687 0x2836135826d1419 0x9925a3c6f70e51 0xdbc1b8803505c2)) (q (w 0x2d2638e871b0dae 0x2abe1a68aaf06e1 0xc9e19983270581 0xdc199c5070909) (w 0x2b461a68ad09697 0x2d3611a82330521 0xe0a5a7c1050ac1 0xd2c1c581510832)))) (q (q (q (w 0x2d4e2cf855e96a3 0x10325aac59d13c9 0x1b22205c40b0566 0xe2c529440d8c0e) (w 0x2d6637d871a96af 0x217a315c62b0991 0x1d0a5adc81f0416 0x5c4024b5d81f2)) (q (w 0x12f25afc011002a 0x2d8e0398b6188d6 0x2d96051808901b9 0x11425b3c59d0ac1) (w 0xe2c2254b698842 0x2db61c5838296d7 0x2c125b7c41916d5 0x18344504b71825a))) (q (q (w 0x21ea5b9c2330472 0x83440b4b7582a2 0x1e941ea4b778446 0x2de612d803a87ab) (w 0xdd25bdc4590abd 0x1a0c20a4b7d8696 0x2e062168b4696ff 0x19e25c1c20d16d1)) (q (w 0x2e16331879f0fea 0x943084b878592 0x2e2e16486789713 0x9423a87470f79) (w 0xe2c1b8447588b2 0x1a545044b8d8696 0x116c22c8a42971f 0x2e4e333860c9723))))) (q (q (q (q (w 0x2e56336830b141d 0x106c22683e71635 0x5344034b978716 0xfa45b54b9982a6) (w 0x11c42af4b6b8836 0x2e765a889849737 0x21ea5cfc0490c4d 0x2e8e4758ba19702)) (q (w 0xbb457d4b9d973a 0x4240b24ba585e6 0x17ec3064ba780d2 0x2eae4a5836c9753) (w 0x21ca5d6c5230c45 0x2e325d7c3eb07d2 0x11325d8c6e307d6 0x11c5cf4bb38836))) (q (q (w 0x2ed63978926973f 0x266c335c66b16fd 0x2ede34a86be96ff 0x17ec3054bb98ca6) (w 0x2ef60c081cc9777 0x2e225dfc0730525 0xfac5294b89848a 0x29c25e0c38b0dc6)) (q (w 0xa4a5e1c69d0856 0x13fc3084bc584ce 0x3e42da4bc789f2 0x1e8c39e87db01f6) (w 0xe2c43d40f98f96 0xd2c1c4838102a2 0xdd436b871a8b6b 0x11d62ae84749793)))) (q (q (q (w 0x2f225e5c4ff0c15 0x1a543954bc98dc6 0x2e8c20d8b6c979b 0x12743174bcf8696) (w 0x2e7a5e8c6950ca6 0x6925e9c6e70bf6 0x1b9c5804bd5877e 0x2f5e03984ba9603)) (q (w 0x2db25c9c6631725 0xe422f4b6d8696 0x2f6e039816497b3 0x25c25eec5350979) (w 0x543f94bdf87ee 0x2bea5f0c011002e 0x1a5431a4be38dce 0x217c4ea88ea97cb))) (q (q (w 0x2fa6106819297cf 0x69a5f5c73311b9 0x23a45af4bed813e 0x2fbe27a855e96bf) (w 0x2fc6399872f11d5 0x2fce33186670c15 0xa1a5fac69b1411 0x16d4447815315ea)) (q (w 0xd2c1c58b51179e 0x16d65ce841b0c3e 0x266a5a8cb7102c5 0x1b8c1fa8b9d8d06) (w 0x2f3c4ed8b1b179f 0x1ccc5f888e917ef 0x20cc19f8b9691d3 0x994170899a97f3)))))))) (q (q (q (q (q (q (q (w 0xfac5e08bb1006a 0x2d440368bf90dc6 0x996474872f0512 0x2e8a474caaf0581) (w 0x79c0ff8aaf8e5e 0x1cbc2da4b5184ca 0x9940f381ff0512 0x99c1c4426596a2)) (q (w 0x2d4600b84608b6b 0x2c6c5fcc33508a1 0x15ea5fdc421041a 0x1b643968bfd86fe) (w 0x2f9434a862f0da6 0x1b4c3924bff893a 0xc4c18c87969803 0x1a6414086309807))) (q (q (w 0x99439988de980b 0x2e5c19a8b1a84cb 0x544044b978836 0x24be49780170022) (w 0x23a2132cb9704c9 0x105458d48e9941e 0x18343618714980f 0xb2616482c5058e)) (q (w 0xcd419484151611 0x11be23784b89813 0x11425ffc65317fd 0x2a3210bc33f042e) (w 0x1a5460486530d2a 0x303637d87189817 0x2d1c504830d1641 0x1a0c38c4c0f979e)))) (q (q (q (w 0x2f62608c2c1141e 0x10bc58d4bd9802a 0x2b3e567857a9827 0x26225e4c3f71791) (w 0xca41604c1582a2 0x19c43924c17866a 0x2f3c20a46718cda 0x306e36b83729833)) (q (w 0x15ea60ec6a30e55 0x115260fc12d090e 0x127c5a84c21867e 0x2c940d74b518932) (w 0xcac06c4c2386ea 0x309e23d84ce984b 0x27364e684850995 0x18025b2c31116c9))) (q (q (w 0xbc26246018cde 0x1214262466f899a 0x2cfe59f83709853 0x30ae24f81530af1) (w 0x28ca60ac34b1829 0x1a743934c2d8d36 0xd3e1a78374985f 0x2a4a5eec06f17b9)) (q (w 0x2dec4784c31820a 0x146c28b86229867 0x30d624384b48a37 0x9d461bc42b0701) (w 0x116425a88ec9873 0x9d41c04c3b88b6 0x169c2d58866987b 0x2cde32a8b368b57))))) (q (q (q (q (w 0x30fe23981090ac9 0x1722620c0ef0325 0x4ea2e4c5cd09ca 0x17d22e6c00b0ed6) (w 0x47c0bc4c438a76 0xf9c5514c45811a 0x19ec38b4aa3882a 0x2cf620d8b3c988f)) (q (w 0x2a6a624ca9310b5 0x302254dc41b15fa 0x11ac25c4c4b8d2a 0x1b02627c48d189b) (w 0x443f84c518cfa 0x5d262ac01718a7 0x182a62bc385009e 0x5242ba4c598ce6))) (q (q (w 0x1134355899a98b7 0x1aae538869d161e 0x174185862d050d 0x317604281788c5b) (w 0x317e1a58a5f15fd 0x318645886411175 0x11da570cae10c31 0x1cb2631c7370f6a)) (q (w 0x4b456f4c658c3a 0x31a620d838298cf 0x112a632c6d718c9 0x16742af4c6b87da) (w 0x19fc12e861498db 0x31c62ff861498df 0x1fc2579c30d15e5 0x1bac2b64c738232)))) (q (q (q (w 0xe041338b0298eb 0x31e620d8b4698ef 0x2b4a5a1c46b1685 0x31ee14086a31422) (w 0x158263ec059050d 0x4d43a34c7f8216 0x320626f856d025e 0x113c395830507b9)) (q (w 0x28de51b820d0842 0x1cac3948af31469 0xb8457c4c8393b6 0x294c38d871d0df6) (w 0x3216180828695f3 0x295a643c54d0d81 0x4845784a5787e6 0x322e23585649913))) (q (q (w 0x17d2639c12118e5 0x323e2be8c8d8a9a 0x2082648c58f0ac1 0x14cc2a984b700de) (w 0x158a25bc45908b6 0x325622c8c938216 0x273a64bc3971345 0x326622a844f0766)) (q (w 0x2dea5a2c1f31689 0x40c0af4c9b8b4e 0x327e2d88b7a993b 0x17b2650c69d0e55) (w 0x182a651c54d0afa 0x154c2f94ca58c76 0x32a62a688ec994f 0x18ba655c26106e9)))))) (q (q (q (q (q (w 0x183a24dc6a10936 0x1a543924cad8c8e 0x257e054895e995f 0x23c2658c45b0add) (w 0x1caa659c0f70ac6 0x4422b4cb58d36 0xf1c1b04cb7802e 0x90c6564cb9821e)) (q (w 0x1c72656c45d08b2 0xcec4ff4cbb87e2 0x32fe19d89be997b 0xdb2660c09702e9) (w 0xe5c1b64c999932 0x4140af4cc384ae 0x331e5808900998b 0x3326480899311d9))) (q (q (w 0x1c62614c66f1851 0x1a2437086f707de 0x12de25b8ca89997 0x424f6c6f713d9) (w 0xa40b84ca98d36 0x5ba014c11b0372 0x188a108c2110122 0xecc3944ccd8d22)) (q (w 0x89c2f943b7876e 0x15cc02d8574999f 0x334e252857899a3 0x242266ac06f02c5) (w 0x1b846234cd79936 0x336636a8cd0988f 0x330a66dc22d0be1 0x19ec4b04cdd87d2)))) (q (q (q (w 0x1b40b249618dc2 0x32de00a8cb699bf 0x32da606c67b1819 0xc0c35e4cb7920a) (w 0x334e0a38cd299c3 0x267247bc08d11ed 0x3dc0b8499d828e 0x116422d84b899c7)) (q (w 0x2b5e3708ad699cb 0x166a673c2210be1 0x14a43954ce98dfa 0x33b62aa8cd099d7) (w 0x5ca677c3c906bd 0xfdc56b4cf1823a 0x14f435f4cf38dee 0x32ce22c8cb299eb))) (q (q (w 0x198234fc69f0d71 0x22c22b4cf78512 0x12ac2b94cf98102 0x87c08e81b299f7) (w 0x33fe2d3855e99fb 0x329622e84591949 0xa52680c5550ae9 0x155c2ba4d0384ce)) (q (w 0xe1c1a889ce9a0b 0xe5415282a7070a 0x192c48088ad04fa 0x1aaa683c9050c82) (w 0x24241c9841b0dc2 0x2414399872f11ae 0x33e41a983849a13 0x192c48088ad04fa))))) (q (q (q (q (w 0x15342674cf98c82 0x1ba422d8a849a17 0xcec1a88ac69a1b 0x106c2298c4b182e) (w 0x20c0bb4d0f920a 0x51462b4d11828a 0x344e374856e98af 0x116c096814911ea)) (q (w 0x345e20d88d69a2b 0x23b2658c6e91961 0x15bc47a4d198b06 0x346e096845b0292) (w 0x341a68ec0f702dd 0x8ac68e4cf999f2 0x2cf2683c8210ac6 0xe4c6874d1d8726))) (q (q (w 0x1a6c65b4d0f845a 0x1c5c2de85b70e4a 0x242437086f70cf6 0x23e468788d70e62) (w 0xbe43494d099a12 0x262436b87289a3f 0x9f46634d21885a 0x1a545434cc784ce)) (q (w 0x24042b585d310fa 0x21f2543c6e908b6 0x174c0968267130e 0x116c2b5856f1602) (w 0x2a1e543863b0dd2 0x22b2691cd0911fa 0xe544618d25995a 0x23f46918d27871e)))) (q (q (q (w 0x106c1c34d239a12 0x191431d8cc89a53 0x34ae04b8d249993 0x17c4618ce511da) (w 0x2424430817513ae 0x158c64d85a901ee 0x52422c8cc91866 0x2182664c8f11a4e)) (q (w 0x2424339871f1432 0x326c305859d0b52 0x117422c89051866 0x9f4456471f91e2) (w 0x1c7c31d86471202 0x1b744f38383060e 0x52466486d50d9e 0x1ccc68b43079a4e))) (q (q (w 0x349413a871e93cf 0x254436b86d11186 0x1c7e4f383870706 0xc1c2c088ed0c8a) (w 0x348c47a8d270292 0x133a4f3cd0911fa 0x23b4456854d012e 0x342447e86450c8e)) (q (w 0x235a664c9e711f2 0x34ac47e4d0f9a1e 0x1cc46874d179a12 0x3492687c9e711f2) (w 0x1a3438b4d23872a 0x276c2958cb70b7a 0x1b544828b471412 0x343c48485550d9e))))))) (q (q (q (q (q (q (w 0x3322346c9e711f2 0x1a342bc4cb78c72 0x1a360a485750292 0x17c68b84b911d9) (w 0x332665b845908b6 0x342447e8d2302ed 0x242c4784cc99992 0x1164664822110c2)) (q (w 0x23d468689e711f2 0x8842f9468d8d1a 0x1674087853310c2 0x116461985631876) (w 0x160c476864511e2 0x23f44f388f90d1a 0x9f41c2468d9a12 0x191468c8cb69867))) (q (q (w 0x279c47c8d0911fa 0xf8468a8af693cf 0x1b8c4848c9f10c2 0x8ec1b6837311e2) (w 0x11644828cb30c1e 0xd2c68488fd08ba 0x279c34688c3071e 0xbc01b81748d1b)) (q (w 0x279e22d8cc6920b 0x33e264fc34106c1 0x1c46834cb38c72 0x11646598ce500be) (w 0x1b941b94cb391e2 0xc7421e4cb78696 0x332604b8176998f 0x1c7c47c4ce58b06)))) (q (q (q (w 0x191424189050afe 0x342447e868d095e 0x1c7e37488f50292 0x23b42c0849d0af1) (w 0x23d448081490e3e 0xc1a38fc6e90dce 0xc1e68488fd0b02 0x23f41838a8711e9)) (q (w 0x1c7c68d43079a12 0x140428385ec950f 0x12165438905090a 0x342418388f90b06) (w 0x342424243078d1a 0x279c1c244858d1a 0x23f4476864502d6 0x3424183834b090a))) (q (q (w 0x116c542816e8a03 0x120c01b802f0e3e 0x1c7e3468d09060e 0x5ac2808cb31159) (w 0x23d418388ed0e3e 0x5ba280c4850afe 0x242c09688610442 0x23d428088c31962)) (q (w 0x23c422c84850afe 0xc1c2418037005e 0x2082242c68d1a12 0x30ec14f8535067a) (w 0x22b4476864513ce 0xbc47e8a4f195a 0x1a3468483070906 0x335a280c48511f2))))) (q (q (q (q (w 0x230c1a583730dc6 0xdc24288f90a02 0x34241838483149e 0xc1e69388f10d1a) (w 0xc1e1838d0911f9 0xe22242c2df04c5 0xe341b84501885a 0xe3412b8cb68d1b)) (q (w 0x20861f488608e3f 0x2416270853f1859 0x19ec56b843f0d71 0x4400b8802887f) (w 0x2b42492c925002a 0x29c0d84427884e 0xc844d041b18b7e 0x1a6419286b89343))) (q (q (w 0x12b24f3c71d1432 0x1314267852b00a2 0x13fc2c784de949f 0xe601c826289ff) (w 0x9ba543c3f710bd 0x9be311862705f2 0x205a17cc5ff11f5 0x281a568c20103da)) (q (w 0x4443a34a0783fe 0x5c4064c2d81fe 0x30ee4298011002a 0x27a62db855513d1) (w 0x52656c6d50e51 0x29c2659c53b0a86 0xeb41604cd793b6 0x33e638d871705ca)))) (q (q (q (w 0xd82683c1db1939 0x47c52f48ef91de 0x1ba4099856c9a13 0x5cc04985849a1b) (w 0x9c2e64d0f82de 0x15741b08365068a 0x5242bf85788b9b 0xbe632882f89a2b)) (q (w 0x125a328c3931575 0x8dc6774d178a2e 0x1f1c3f74cef8466 0x224438f88a09a33) (w 0x1eca68dc6430c76 0xa7a691c37101d6 0x105c61e4d2585ae 0x34ae0a485769a4f))) (q (q (w 0x2efe1198235177d 0x1af24d8c1531361 0x19cc37386250d22 0x194c2a88b731146) (w 0xc4418e88190cb2 0x20e45df8899169a 0xe2c1c78891112a 0x18e411c8235071a)) (q (w 0x34be13d87b29a5b 0x8cc698c46b0c1d 0x2cfc6914d338472 0x8b4397889e9a47) (w 0x76466288391a6b 0x22941f4885914f2 0x2c140968d2d1136 0xa1a662c731112a)))))) (q (q (q (q (q (w 0x1b2c569873f1592 0x2b4c02c8cc51a46 0x2254582834b1a5a 0x29642264ac98e62) (w 0x2b4c56482750532 0x34b439888950836 0x23a214cc34b114a 0x2c1c57a8bcf15ae)) (q (w 0x1bdc371834b114a 0xa2414c88a711d3 0x2f3c3488cd69593 0x194c45186e70c4a) (w 0xe3c41c8bbf1132 0x8e445282351592 0x2b2614c88a70c72 0x229412b8b0706dd))) (q (q (w 0xa6445386e30696 0x2c1c4cd4cc5871a 0xa6445386e3114a 0x3314450860d0ce6) (w 0xe3431c82390466 0x2cba14ccac91122 0x1eca564c38d023e 0x2252662c145027a)) (q (w 0x9d452c8d238e62 0x2b241b682a5114e 0x331408f82550116 0x34b61c68299114a) (w 0x2964691cd23114d 0x22941b9836d0dc6 0xe341a58d2d15ee 0x34dc1278afe9a6f)))) (q (q (q (w 0x34de1c68d2d114a 0x34dc08b811f0f65 0xd2c696838504f6 0x18041da4d2d871a) (w 0xdac12782570582 0x2c1444a436b914a 0xed637188a70e62 0xaa40f8805f02c9)) (q (w 0xdbc52c82d7112a 0xdac21282c1076a 0x2294076811910b2 0x3dc69688390532) (w 0xe1413e895115ee 0x2cfa1b5c38d0696 0x109416082d7076a 0x1ecc12a802b0552))) (q (q (w 0x2bdc4a8827b06d6 0xa641a588a5070a 0xac152436b871a 0x93c4ed43b584aa) (w 0xed43d9804d054a 0xe3414c88a506fe 0x1cc44534d3781d6 0x34ee0f8815e9a73)) (q (w 0xaa469d833b1129 0x954090802b10b2 0x34dc1c080590f66 0xd2c1b5812d01d6) (w 0x34b441c838d0532 0x30c442c436b81ee 0x226c1b688a707c2 0x9d43d98255165e))))) (q (q (q (q (w 0x10b41c0814b029e 0xe341a588a51312 0x34de1b58d2d1072 0x21640af81051135) (w 0x79409988a507c2 0x34b441c8d3710ea 0x9ec07781549a7b 0xb041c083b91a7f)) (q (w 0x1b2c1278aff13b6 0x229469e837106da 0x159c1b5838d0696 0xd2c61c8d2d1a6e) (w 0x9541504c39871a 0xe040a683030f66 0x26c414c827515ee 0x2162150c34b071a))) (q (q (w 0xdb41f0815f020a 0x1ecc0f282551136 0x4b40a8814d10ea 0x26c46968839114a) (w 0x2274150834b071a 0x34e243ac36b1872 0x34b61c6836b165e 0xb0452f86e31a71)) (q (w 0x1ecc2ab80f50766 0xa8443a89511a5a 0x229461c889d1362 0xa861b5838d0696) (w 0x25441c080ef1a5d 0x93c16084110772 0xdc41b686cb04aa 0xe341a588a514b2)))) (q (q (q (w 0x349c150889506d6 0xd2c1c682a1112a 0x10ac579872a8543 0x1544267436b8696) (w 0x21d65df88988f67 0x30da4d8c2811569 0x15442644ab58502 0x226423384871032)) (q (w 0x158c313831d00be 0x226c5a68293177e 0x8e411982350c86 0x225415088910532) (w 0x20e437480f70716 0x183261bc36b071e 0x26c435d88a10ce6 0x226440c86990aa2))) (q (q (w 0x2d345df8311063a 0x26c235dc2390466 0x191c4508c398d32 0x30dc35dc8a30d76) (w 0x225415088910532 0xdac1c788390716 0x228424e8ae4986f 0x34b632586471132)) (q (w 0xa6431a849d10e9 0x34b41b5838f1072 0xa84448889d0502 0x1f043fe48758d46) (w 0x189428f8693092a 0x2411a8bbf0c4e 0xe3c41c82b10472 0xa8444886430dce))))))))) (q (q (q (q (q (q (q (q (w 0x30dc004c8751146 0x241b542b186d6 0x20642a886be8013 0x1894188831d0d22) (w 0x1ba411c8235169a 0xa6468d8bbf1132 0x2415882a11122 0xe2c44a838f1072)) (q (w 0x225441c86bb06d6 0xa641b5838b071e 0x2272004c2a11122 0x1b2214cc6e917a2) (w 0xa6411c82370dda 0x226432388a10bfe 0x224432188a30c96 0x257436f42998542))) (q (q (w 0x228c2ff86950532 0x191c45086e50c86 0xa661a582a11122 0x36a158c22d1599) (w 0x1b7a1b5c5530456 0x2c044514495946a 0x1aee11a8487093a 0x229452c8a0f1a45)) (q (w 0xac444f40098012 0x2294398872f112a 0x226c5b38af88563 0xdc459f80f7198a) (w 0xe3c15888a70dc6 0xac6004834b114a 0xa4a3fec2a111d1 0x2b34117881900da)))) (q (q (q (w 0x1cc43978895113e 0x229411a87fd114e 0x20e400482990466 0x2615088910562) (w 0x22943988bf7114d 0x22541c580088533 0x1a044cd40098532 0xa862018b468533)) (q (w 0x17d2158c6dd06e5 0x298a3fec22b0aa6 0x1a54538481984ba 0x23a6284848090eb) (w 0x298e11c82370d91 0x592566c5a70ac1 0x16044ce4af983de 0x2efe20d89f6933b))) (q (q (w 0x30de0a2808102dd 0x33160048cef1125 0xaa2677c69b19e9 0x1c1c1af4cf584a2) (w 0x224c119823714c6 0xd441c047078012 0x229c62388a094c7 0x29b44494d1b8dda)) (q (w 0x16745374a6d8012 0x19ec2ff87170c26 0x190c45088a30dc2 0x27fa537c6390c8e) (w 0x43c44a88590726 0xd7c1b18311086e 0x229c1198a6f169a 0x8dc36486ed0e0e))))) (q (q (q (q (w 0x20e400488930472 0x28ac4d04a6f94da 0x28ae45289ff043e 0x2b5c2e089e516e5) (w 0x28ac44a8733113e 0xeec0878859072a 0x8cc11b835f06c6 0x244498707114e)) (q (w 0x289c65e8858969b 0x2dce1ce80091126 0x28ae1ce83f11455 0x22644d2c5831349) (w 0x15842ce8d1b0c8a 0x8b45158859021e 0x244498b73113e 0x160c6854a2b914e))) (q (q (w 0x346c3228899012e 0x15842b1859d08ce 0x19ec4f34b738c72 0x190432288a31142) (w 0x8842e089a51132 0x227c5b9810f10b2 0x18e451588950e66 0x22945378891169a)) (q (w 0x1b243768707114e 0x244498239046e 0x34ca383ca6d1072 0xeec4f248918c8a) (w 0x28ae2c18a8293cf 0x5cc0b780970b09 0x8cc11b836294db 0x1c6a537c0091126)))) (q (q (q (w 0x43c1dd88590b82 0x8cc11b836306be 0x2c3a42cc0091126 0x10fc56b8a838d3a) (w 0x5c221fc8a50dee 0x106c3554b4d812e 0x229439988950726 0x2dce21481d68d57)) (q (w 0x1c1e37487071135 0x18ec44c89931145 0x1aec44c49938c8a 0x264c383889d1a66) (w 0x1c1c44e81490aee 0x226c37088a10d9e 0x264e1dd8b548d77 0x2d5638381491139))) (q (q (w 0x226c42c86d50ae9 0x1aac44f8707113a 0x2282355cb550d76 0x1ccc44a843f1122) (w 0x226444d857f113e 0x1c1c44e86ab0b02 0x29bc085889a887f 0x20e400488930d77)) (q (w 0x1a5466b443f887e 0x1a0c38e48598d06 0x27fe18889fe913f 0x29be3738b8f1145) (w 0x193436a8acf1145 0x22441dd88a115ae 0x8dc11a814906be 0x2444982390466)))))) (q (q (q (q (q (w 0x2264537843f0c72 0x1c1c44e889b0b02 0x1aec41c42338d56 0x244498233046b) (w 0x8de6628233914e 0x114c1c18351182d 0x22941c9841b0292 0x1c1c44e8237112a)) (q (w 0x8dc44a82331a6a 0x260048893046a 0x1f32119c3071081 0x11743e4423588ba) (w 0x8e622e84f0846f 0x1f3a183c45d0bf9 0x3254119443f88ba 0x17f61c68b2e89e3))) (q (q (w 0x2f8a355c63b1601 0x18ec5e946bb8c76 0x1f265c882328e0f 0x8ca3e6c6e514ad) (w 0x1b8460644b7896e 0x20e62c188f68f9f 0x6c2420c3e919f9 0x198c27f41b1844a)) (q (w 0x22461ca8c3689ff 0x2ea21ffc6f707fd 0x13b448248938c76 0x22561c58a7889db) (w 0x2d22324c64916c5 0x87c32848998dc6 0x226e3718c108ca3 0x4aa44ec2271535)))) (q (q (q (w 0x302a092c125001e 0x16b45cd412b89ce 0x228627b8bee89cf 0x2732451c42b18f5) (w 0x24f2452c4cb006e 0x206a453c6430c8e 0x137a03fcc7300fe 0x183a47bc59f0b4a)) (q (w 0x2d72482c5fb0486 0x2f62080c0090202 0x2b5463049cd802e 0x29be31d890494af) (w 0x231451c8993115d 0x1a843924a9b8c8a 0x9241b14acf8d96 0x2cbe0048c629603))) (q (q (w 0x217a5a4cb670e2d 0x142438e4b558b82 0x1234097856e96bb 0x15342c44b638dd6) (w 0x225a5c8c5f10be6 0x12343114b9b823e 0x2f825ecc5fb17a7 0x1bdc36f4be19282)) (q (w 0x16dc2de8be097c7 0xb9467c8b1a97df 0x25c438b8a090d3a 0x1bdc4a08bf517de) (w 0x215458e888e9283 0x1b1c1b14bef91aa 0x20413d82a49817 0x4c0068128981b))))) (q (q (q (q (w 0x4bc2488a0a8253 0x282e0048c750ad6 0x1e84608c7e30bb1 0x31862aa857a986f) (w 0x137c631c5a10abd 0x243a38b2f18f7 0x1cdc3af8112992b 0xb141264cc58012)) (q (w 0x317608f8c5c99fb 0x24d268dc30b053d 0x7dc42b4d238bf6 0x7ac40a41f7902e) (w 0x2a620fbc1f703c2 0x17ca336c6370cda 0xe1a54cc5470b7e 0x17ca696c4190722))) (q (q (w 0x9f45694d2f8a76 0x42c4314d338722 0x1a361a5868c9a6b 0x34de02680510af1) (w 0x34e609985d50ad9 0x17ba69ec7c5092d 0xd0c3904d4196ce 0x350e34487168e43)) (q (w 0x351609981e502c5 0x23ca54ac0091529 0x2450648f38012 0x29360048a4c941b) (w 0x2a39bc0090e6d 0x2439d400b8012 0x1d1e00487468e77 0x1d0a39ec0090e79)))) (q (q (q (w 0x243cb47438012 0x1e6600487988f2f 0x1d023cac0090f29 0x2415b47418012) (w 0x26b600489ac856f 0x11d2601c0091805 0x2407c44758012 0x32060048c8081f3)) (q (w 0x23ba2e6c0090b99 0x2461648ef8012 0x20413d82a68013 0x351e1ca8854985b) (w 0x7326a4c7430f2d 0x90c45a4d4b8166 0x14d44194d4d9256 0x13ec33c4d4f9232))) (q (q (w 0x90c2fd89050c1a 0x1dc417e8bbc920b 0x2ef63a1873d0f2e 0x34626a8c7370e95) (w 0x346636485610b22 0x203a3f5c7eb0d91 0x24e400b8011002a 0x354e3a384de9273)) (q (w 0x301a558c3dd1561 0x1142429cbcf10a6 0x5342ba4bcf8446 0x141c5ae4d558aae) (w 0x2a0e5418a7096bb 0x219a4f8c6d713e1 0x35660858d578206 0x356e17382e50371))))))) (q (q (q (q (q (q (w 0x5c26aec38f15ed 0x11426afc1471a6e 0x311216dc2e505b6 0x2411c4c458732) (w 0x1d9a6b0c48d091e 0x4cc0af47678e76 0xe345294d6383ca 0x35960708cc494a7)) (q (w 0x359e2e885cf0f95 0xe1c48382751441 0x47c1c78af09443 0x35ae4ed872c9ad3) (w 0x354a282c50d0a09 0x157c08680fd08d2 0x35b624784891526 0x125a6b7c64d0c61))) (q (q (w 0xe126b8c7cb0f82 0x1cbc49c4d738292 0x58a6bbc57f1aeb 0x42c0b04d7983c6) (w 0x35f623385649af7 0x35fe1c08c7d0705 0xd2c5b68c7d0701 0x34f63a38d3c98fb)) (q (w 0xe630a80390c25 0xdca6c0c12d1a25 0x360e1a586e3071e 0x18326c2c34b0701) (w 0x28326c3c2cb05a2 0x33ea6c4c343068a 0x90414b4cfb99a2 0x35466a880749b17)))) (q (q (q (w 0x338a6c6c4030e55 0x338e56f8561025a 0xa5a6c7c149070d 0x28341484d9180e6) (w 0x9bc3a1878c9b27 0x365e11d83649b2b 0x2a8202bc0570955 0x99c35d4d998216)) (q (w 0x36761a1835e9b37 0x318a125c7810495 0xc6414b4c6388d6 0x3ec0b04d9f847e) (w 0x11cc3074da1825e 0x124c3554da3848a 0x4d43a3426d84da 0xe344a84da5825e))) (q (q (w 0x32ee2e08cba9b4f 0x5c26d4c0710975 0x18926d5c05f0b0a 0x16d26d6c2f505f6) (w 0x36be1af82910682 0x28a2660c5811981 0x28a6121846b1816 0x5826d8c2ed1359)) (q (w 0xa526d9c063026a 0x125c0218db58096 0x15ac0248d649b6f 0x36e611986e915be) (w 0x91600e8245052d 0x36ee0218d450bb1 0x61438084230771 0x1fc41f082c1002e))))) (q (q (q (q (w 0xd2c05b80bb017a 0x14742b740bd8ce2 0x36f61dd89708e03 0x36943a384930add) (w 0x11dc2c7855e9b7f 0xa1a6e0c7bd09be 0x370e0eb80550612 0x37161078501085a)) (q (w 0x24d443789ed128d 0x37261d485949b8f 0x1bcc30586c908ea 0x1fe42fd8a0b0cf2) (w 0x11d607d81091b7e 0x2f2e2388bcb0abd 0x367c14a84751419 0x3ec0848c7502b6))) (q (q (w 0x21cc6e2888e88eb 0x140442b4c758e62 0x99c63a85c11b97 0x7940ae85f3052a) (w 0xe941d0843d03b2 0x2af20aec3410f26 0x1f2c21e849102b2 0x164c37a83a70746)) (q (w 0x5762a6815c8deb 0x57463acbf71275 0x12bc23a86f50d92 0x17ec5e583570dd2) (w 0x9b4084873d0e86 0x3ec08287311b8e 0x1e44364415d8ce2 0x57437ac669056a)))) (q (q (q (w 0x4241ab86e90016 0x371c13685fb01f6 0x25020aec1050e62 0x250649989430dc6) (w 0x2bec355851f0d25 0x20045c588930516 0x1c726e6cba50ff2 0x24242ce867307ee)) (q (w 0x2dee5bd8ca510c2 0x32963748dbf1b99 0x3ec084810516f6 0x2f226e7c5fb1796) (w 0x11dc63d4bc98b82 0x15342f94c7b8f7a 0x374428088869ba3 0x1a4c0ec8afb04ce))) (q (q (w 0xe941d082b3087a 0x164436483410f26 0x1f7c40085b309b2 0xd5c3748dbf0e86) (w 0x1f5a6e8c5fb0b3a 0x14742d985d90fc2 0x4bc2b6856f1922 0x11646b186e91ba2)) (q (w 0x158c239856109f2 0x374e2c886c89ba3 0x19945c9828d15f5 0x37461368dd09bab) (w 0x2eb650584911759 0x369400586f509be 0x7c42d1815f025e 0x17ec13687311ba2)))))) (q (q (q (q (q (w 0x13e422c83570dd2 0x37462b184730ac2 0x329a6ebc34b1b89 0x1b44178dd98432) (w 0x375c43781f102ca 0x37761078b909bb7 0x224a6efc1fb00ed 0xa3c648851d170e)) (q (w 0x4bc6d0856d0ade 0x13e422c86e9194a 0x2e1e2b184730ac2 0x1cf437a8bad0f95) (w 0xd1c3644bad8016 0x14744498a4d0e12 0x36842b6856f051e 0x2e1c2d08bad025e))) (q (q (w 0x116437485fb04da 0x158c239856109f2 0x1f6c2d943478626 0x16746ed47098f46) (w 0x24d46b1888b0ac2 0x37644454a4d9ba2 0xc741a3882f126a 0x16746b18357149a)) (q (w 0x1f7c2d943478ac2 0x15bc2b58da51922 0x15842b184f908b2 0x13242a68586905f) (w 0x2e3c4194a4d8996 0x8645c7888e970f 0x159c5c3cb91170e 0x161c3d9882a994b)))) (q (q (q (w 0x7c40b2806d194a 0x159c5268487105e 0x16746b181570dd2 0x194c2b184670ac2) (w 0x329626c85b28f67 0x1f7c4178dd19b6e 0x5946d281f10f8a 0x1ba43d9805f02c2)) (q (w 0x15842b184f908b2 0x11cc23587310c3e 0x1f7c6e847b38ac6 0x2e1c63a4dd18f8a) (w 0x358c33881570ace 0x1cc418e85610b3a 0x21921a3c3470f66 0x16740b281f113aa))) (q (q (w 0x8642fb47b38ac2 0x2c8c3d98aa70aa6 0x15842ce86030e62 0x22040ab85670b12) (w 0x158c23589111ac6 0x1f842ec4347868e 0x1cc42d947b38a3a 0x13e46b187b30fae)) (q (w 0x324439985630ac2 0x15bc0af81f10f67 0x1ccc1a3812d0ada 0x2fdc45f43478dd2) (w 0x377442d47e18ce2 0x55c2b387e11526 0x358c43b85610b3a 0x22fa1a3c347116e))))) (q (q (q (q (w 0x1ccc1a347e18e62 0x24445e48b22868f 0x3dc301815d1b96 0x5763988347020a) (w 0x10b43958ca9100d 0x2a645e4814b029e 0x21ca553c6710e62 0x1cc45538b879702)) (q (w 0x215c5e4888e954f 0x57463a8731154e 0x2bec0ec823b04ce 0x19e4349843d1126) (w 0xe9415682b30742 0x157c36483410f26 0x3dc23a858f0b26 0x20043fc87430c3e))) (q (q (w 0x163426e84d91b7e 0x1cc45bd8bad1a72 0x42413680fb020a 0xd5c2fd8bcb068e) (w 0x313a0aec6710dd2 0x1cc46e7447580e6 0x57623a834702ba 0x1d1c2b780631b69)) (q (w 0xf6421e4aa79b4a 0xa5413982b305ea 0xf660ac815b1b3e 0x2dee2b7851d092d) (w 0x1e9c3c383d90ada 0x1f14082873d0e76 0x313e08480fb154e 0x15b42b7851d1b6d)))) (q (q (q (w 0x4d43988c4e98eb 0x1ba455387c518ea 0x1402627c0fb0212 0x4cc14a887d04ce) (w 0x32c41a5812d02b6 0x163c1ec856c98eb 0x137c3d387870b42 0x123c244873d0e76)) (q (w 0x28e44508bf31486 0x2a9c627864908d6 0x4141ab86e918ea 0x251a1ecc0fb0212) (w 0x1caa3d3c86f1792 0x223c63ac695085a 0x367e21688749953 0x1e9c6548bc910ae))) (q (q (w 0x24ec6cf89348f4f 0xa4c11d87a7110e 0x367e0ad81330f4f 0x36d608280f715be) (w 0x367a6e7c6670de9 0x9cc6da8b7b01ee 0x1d1c39d87c50f0e 0x3ec08481050dd2)) (q (w 0x12c3d343138626 0x4d4031856f1a8a 0x41407b86e90626 0x14e2189c73107b2) (w 0x123c24487470faa 0x192423588a11486 0xc7407d81090626 0x12dc5dc431387b2)))))))) (q (q (q (q (q (q (q (w 0x1f2447c890111da 0xc4e1ec83110626 0x22845f9858f01f1 0x19242358a39091e) (w 0xc4a07cc51d0212 0x576399834702ba 0x1f1426f8c63092d 0x1f821ecc7470627)) (q (w 0x41442d88b713da 0x576399815d068e 0x3e44508bf307b1 0x147469e864908d6) (w 0x340a1a3c0fb0212 0x2dbc20c83870622 0x23ac447838b175e 0x2ebc1c58898896f))) (q (q (w 0x1e9e30189d510be 0x1f260b281d9096e 0x223c5d7833f16dd 0x1e9c4b688eb1066) (w 0x168c2d087c900da 0x5742b0859d0b3e 0x1e9e56f8133025a 0x1e4a3e4c3eb150d)) (q (w 0x217a476c6c51b92 0x2f142804901960a 0x2df41a5823b1487 0x1f245d88a8790f6) (w 0x3dc56f812d0dc6 0x21cc10684b696f7 0x1b2225bc8eb111e 0x16845dcc6ef11da)))) (q (q (q (w 0x4140ad8b7b096e 0x2f2c3a18bad0f4e 0xd5c37485fb1b46 0x4d4097812d02ba) (w 0x2e823d3cadf0266 0x1e4a4bbc6e312ee 0x10645b643a5874a 0x4cc0ae897696db)) (q (w 0x2dee56f85610b3a 0x30c5f9c54f0be5 0x14040eb82850502 0x169c470820f085a) (w 0x21ec47588e50696 0x16743018a2d10be 0x153c659861c9a07 0x7542f9872b0312))) (q (q (w 0x1876338821b1386 0x367e4758b6d111d 0x367c5498b051a05 0x11cc69e851516f6) (w 0x5742b0856308d6 0x4bc09686e90ad6 0x1e9c56f8133026a 0xa5c176827296f7)) (q (w 0x1f245be4d038526 0x3dc0ae8db58dc6 0x1e1c681823b020a 0x56c09781090e76) (w 0x2b7c09a87a716f6 0x29740538b5e9b93 0x16fc5af4dd98372 0x179c4708ddb8b72))))) (q (q (q (q (w 0x2df43678dd90b3a 0x2d6c280828107c2 0x21ec472881f0696 0x32c58286711202) (w 0x28428a85170a42 0x37246cf84e707b2 0x373c681823b047e 0x1cdc00587870ea6)) (q (w 0x4240ac815b0e76 0x1e9c5bd80f7020a 0x4b409781350266 0xd5c3748adf0ad6) (w 0x329c47043d982ba 0xd409147a7903e 0x16cc0ca8bb11782 0xd62ce87030f4e))) (q (q (w 0x2aac40f8bf311c1 0x48e0ec85610b3a 0x5543d3c05915a5 0x3a41a0838b160a) (w 0x159c10281bb037a 0x24ea0ddc5e101be 0x2a4c48c883317e6 0x1f5c01a81230376)) (q (w 0x375426f879f0ef2 0x1b428e81d90bc2 0x4bc6d0856f02be 0x32442ce8bad01be) (w 0xd5c0ab86e90ac2 0x9b41ec815d0c06 0x17ec5e58da308ea 0x1f245c68ba0806b)))) (q (q (q (w 0x2a6400841238dc6 0x53c39588050d36 0x83c6e2842d0296 0x1634470885f10f6) (w 0xe2c56941bb8ce2 0x99c3498afa837b 0x1e4c15981bb037a 0x164c3fd86c90682)) (q (w 0x1d0c26c85cf1a72 0x41407d8bad0e76 0x9b46d18bcb006a 0xd5c374861f0bf6) (w 0x1e7a01ac3d902ba 0x16cc41787d70a3a 0x15842b184f91922 0x57c6d288f6837b))) (q (q (w 0x11d62b085e10ba2 0x36943a3806302c1 0x2dee2eb8ba096b7 0x1efc2b78007092d) (w 0x137c3d08da516b6 0x1ba44738b7b16fb 0x15842b184f91922 0x2e4c11d8bc096f7)) (q (w 0x2f062eb8976975b 0x1ba45bd8bad16fa 0x158427c859d1922 0x2dee2b1847308d6) (w 0x28c090808916f1 0x6140c388050582 0xe2402a83091502 0x10b410781d703aa)))))) (q (q (q (q (q (w 0x217c2b7887b025a 0x238428a851d0bae 0x11d45be834b1526 0x1ba44738aab11d6) (w 0x158c27c84671922 0x15ba5bcc6710ac2 0x2eb6374851d16e2 0x4643f3828515a5)) (q (w 0x21c41f4836d0242 0x8ec1a5838b1526 0x367e5c98949128a 0x2de46cf8bad16f9) (w 0x13e4235847316f6 0x1ba42b085631922 0x12c1494b798c06 0x4d4031856f16f7))) (q (q (w 0x1e1c0ad8d0296fb 0x2df41a3873b0ade 0xf525d6c0fb0212 0x1c5436483a10692) (w 0x164c2af86090c0e 0xde439643498b1e 0xdd436586cd0c6e 0xf841eac34b06da)) (q (w 0x2d7c3508531017e 0x153c2f985bf0b72 0x3dc2ec81e3103e 0x2384082885f0476) (w 0x764374856f090e 0x236c338828f02c6 0x1d1c3f2856f091e 0x137c3d18da5154e)))) (q (q (q (w 0x139c47288e70212 0x3ec5d6823f0692 0x1ba41ab8b79020a 0x153c5b288048693) (w 0xa145408185052a 0xe240eb81d504ce 0x56c46d820f085a 0x15bc5eb887b025a)) (q (w 0x145428e85190bae 0x217c37488e10692 0x23941a58b79020a 0x3dc6da88eb17e2) (w 0x2de45d6823b020a 0x1ba41ec803502ba 0xdb41f38c828693 0x8ec338834b0716))) (q (q (w 0x1ba45bc8bad01ee 0x5741ec80350692 0x8ec410836c806b 0x158c30780f7020a) (w 0x116422e88d70716 0x226201ac15d006a 0x2e5c455434987d6 0x2e4201ac03502ba)) (q (w 0x1e4a0aec2270b82 0x1b241ecc24d055a 0x1e1c3c085911a06 0x8e403984891902) (w 0x3694597873b0e86 0x15ac22d8135025e 0x99c319445d89f2 0x9c46d82930c9e))))) (q (q (q (q (w 0x17fc22e846d003e 0x238c2b5848711ca 0x9c521482191ce 0x20842468b2f003e) (w 0x4b41ab887b0696 0x2b7c0998135025e 0x13e4374856b08b6 0x1172410c5610ac6)) (q (w 0x4d4097800b1b9e 0x140222ec56b08b6 0x2d964478a438696 0x9c5d3843b052d) (w 0x12345978b79803e 0x11725d6c4f908b6 0x158c4108bad16f2 0x1ba42b583570ac2))) (q (q (w 0x208656f8135025e 0x2b7c09687c9150d 0x2382543c8e30dca 0x157c27a85e71b8a) (w 0x12342488c950b5a 0x1ba42b5845b0c3e 0xa54155827296f3 0x2eb66818cfd049a)) (q (w 0x2a1c1a58b7911d5 0x2b7c096887b10be 0x1e045d6800b1b9e 0x116c39d87870e86) (w 0x2a1e1ab86e90ad6 0xaac165840f0879 0x103e67e824d055a 0x25e428085c1110d)))) (q (q (q (w 0xfde1a58dcb07ee 0x99c1fb873116c9 0x2a1c399840f0526 0x1cec3a187ad0f02) (w 0x414084815902b6 0xd41ab882101ee 0x4cc09a812f025a 0x1ba42b5845b15be)) (q (w 0xfac1c5845487ef 0x15842ce897a9043 0x11742468b2e92f3 0x15ac22d8135025e) (w 0x2dac480445d89f2 0xe2c58b4a878862 0x1e3c6814b17911e 0x2c5c5498a8696cb))) (q (q (w 0xa5c0ec82670622 0x7c0138ba70526 0x15842b1897908ba 0x2b7c099812d06ae) (w 0x10c409149798dd2 0x2dae1c5836c8247 0x2ddc2284b798476 0xbb418880b50196)) (q (w 0xfa45bc8293052e 0x13d427e89010836 0x12dc64a85ad0abe 0x2eb424684910246) (w 0x1d643c387811b9e 0x56c39d87430016 0x3dc082810902b2 0x116c1fb843112f2))))))) (q (q (q (q (q (q (w 0x4b409781350266 0xd5c3748adf0ad6 0x146426f40b5806a 0x2c5978dcf17ae) (w 0x15a409784591b4a 0x23846eb885e8247 0x290c43d43f790f6 0x4cc096843b0eb3)) (q (w 0xa5c1498267174e 0x13e4091801f004e 0x2d46488db30ac2 0x158c3748357006a) (w 0xc440ec8a868877 0x208458b4979852e 0xc4421d89791526 0xa4c14b81d904ce))) (q (q (w 0x48c00f8027174e 0xd5c374812d0266 0x36cc05a8c91006a 0x10ee2b0856309f2) (w 0x245c49b8bf31061 0x1b40ec85e11426 0x57c28e807300d2 0x13e421d856f02c2)) (q (w 0x158c648859d08b2 0x2d401a86e90ac2 0x99c39887588877 0x37042d985230c52) (w 0x4cc09681051ace 0x1cdc3eb873d0e8e 0x2eb4374800b1b9e 0x1cec3c387430f02)))) (q (q (q (w 0xd5c09a810901f6 0x56c2ae84b90b1e 0x16942ec47598ad2 0x2d42c7875909a2) (w 0x3ec39d87e30266 0xd409a843b0212 0xa5c18e85388eb3 0x13645eb83f7081e)) (q (w 0x4b40918d67165e 0x1eb439e85690266 0x187c0058dcf0fa6 0x1e1c3a18781175a) (w 0xfde1ab81350e76 0x1cec3f181330bb1 0x1ccc557440f826a 0xfdc26884d3081e))) (q (q (w 0xd437487590abe 0x3ec0848105016a 0x10ec0ad81590266 0x834113888687ef) (w 0xc445bc8296881f 0x24041f4840f150e 0x4cc0968d670862 0x1eb626885d88eb3)) (q (w 0x2ec425b482189a6 0x10c43ac88210e5e 0x1cf43f18dcf07ee 0xd5c374873b0016) (w 0x42408280f7016a 0x4cc09a812d01f6 0x2eb21fbc43b02b6 0x1f9430f877d0f16))))) (q (q (q (q (w 0x23e42ec8dc50fc6 0x21f426d84d706ae 0x33cc48444b78696 0x23f443084b71936) (w 0x4d4099815b07ee 0x41405a8035025a 0x2df21fbc43b0212 0x1e0c553874719fa)) (q (w 0x2c1268b7c896f 0xabe1578dcf0efe 0x32c425b87e90bb1 0xd5c01a810901f6) (w 0x1ba41fb856f0a3a 0x177c21d80b50b1e 0x1b945ef44d7816a 0x136e471885f11d6))) (q (q (w 0x24ec41982251721 0x1d664a0896110e6 0x1d623f7c7ef0d91 0x16b426d8d4500da) (w 0x55c2b382af09be 0x3ec65884b7020a 0x167437483570212 0x14742c784d70ba6)) (q (w 0x10ec1fb80b50ade 0x2eb226bc6e9006a 0x1cec3a187870f02 0x1cc246848f09b7) (w 0xabc2ec84d31b82 0x12dc3f4856f0a3a 0x1ba408480fb1962 0xd421d83f7016a)))) (q (q (q (w 0x178c0b142af86ae 0x17c32c84ca8bc7 0x137c23488db0bc6 0x147424388e311ce) (w 0xfdc65884b70ade 0xd421d810901f6 0x157c23386e906ae 0x161c05a85cf09ae)) (q (w 0x55c2b382af0bb6 0x1322157c2af0e66 0x14c432c8ae301a6 0x17cc2dc8b5f0d36) (w 0x78c40f80d38a9e 0x15bc243816303b2 0x13cc42f84670dd2 0x178e2af846911b6))) (q (q (w 0x1b440f822501a5 0x13cc23488db0bc6 0x239c42f88e109be 0x12dc2b7848711c6) (w 0x157c23383571962 0x2fda069c6e91a72 0x196452645e38ce2 0x1d642f189188eb3)) (q (w 0x55c2b387311282 0x157c02f8467090e 0x351403986e90ade 0x135c15785d301a6) (w 0x3ec0848105006a 0xfdc2b7851d0876 0x24da05ac0b50dd2 0x33f414a40d38bde)))))) (q (q (q (q (q (w 0xfa45c642af8526 0x2d65cb80b487ef 0x2dc0e981ab01ad 0x1fe40d8c7300fe) (w 0x29c16080bd16e5 0x6cc0dc825d030e 0x32ac3f840a786ea 0xa040c28c7307c2)) (q (w 0x14046e281d5050a 0x1b9442d820f085a 0x358c43b80351172 0x22dc56f834b025a) (w 0x2cba05ec671016a 0x2f20d5c01f0966 0x6ac0b281ff03e2 0x2b7c2b5812f026a))) (q (q (w 0x13e445680350dd2 0x2f605a85610ac6 0x15240c4818518a5 0x371440d81d5050a) (w 0x3504037842d0a02 0x145428c85890976 0x369459784df095e 0x22b401a81570ace)) (q (w 0x15842b184f9117a 0x358c43b820f1922 0x15a409a812f025a 0x19c405a834b017a) (w 0xd2c37280a683a7 0x10a457740a78ce2 0x153c03f80a707c2 0x22c40b281fb1036)))) (q (q (q (w 0x74c00d846d003e 0x158c01a88b9025a 0x21dc10785610b3a 0x1fe33880b51ac6) (w 0x147400f84b31425 0x592053c56f02c2 0x158423a85e1003e 0x2e0445f41d38ac6)) (q (w 0x22dc03f885b1526 0x2f464880a703a6 0xd43748d6310ee 0x158c27c88bd115a) (w 0x74203fc0b50ac2 0xc0402a82c1030e 0x2dbc1c387cd18e6 0x21dc1c58b8d0832))) (q (q (w 0xfa4372812d0266 0x324405340bd8ce2 0x15842b184f90ada 0x21dc10680bc8877) (w 0x2db443b40bd8266 0x22ac21d812d0266 0x22f445686e900fe 0x1f8203fc0b5006a)) (q (w 0x11d645588771702 0xd445c8133017a 0x2d403f810510b6 0x12cc3ac88b0817b) (w 0x119c23a8d4500be 0xd445c81570ace 0x1ba405e856f090e 0x1d1a23ac0b51156))))) (q (q (q (w 0x1e8c26f87e51b76 0x15bc28e88bd115a 0x135e2c788ab0dd2 0x135c2d68bdf117d) (w 0x1b9423a855f0b3a 0x3ec08480351172 0x15b403f810510b6 0x1ccc05a86e9017a)) (q (w 0x216a05ec0b51156 0x1fc07b810507ee 0x2f401a88b90dca 0x1cbc45f4035816a) (w 0xd0c6c383d680ff 0x2d6460824306ca 0x90c1b283c51209 0x11d64c48878817b))) (q (q (w 0x1b241a080b5017a 0x13642c88d3d0bf6 0x1d0c3d486e90b66 0x1c4c1b240b588b6) (w 0x135e69a8243017b 0x135c2b6c7311181 0x4d4096846b016a 0x15842b184f90266)) (w 0x116c5ad87f90fbe 0x2b7c09786e90ad6 0x5e1832a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,15089819494550180372486),(5,1805979735667294212),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(20,544758906216522944908151144581),(26,6678478016600699740185),(28,604186074354943536044875022504),(43,1035941177416278159),(63,138549740183592),(83,1315888263054158242338415181068619171045228564),(90,5525109436046904177968662038872037464726767666725907449215450814137309792064264781828),(94,4612176961917619044372),(105,8117540284311662321760),(124,1382787776556968236300184303709134478041620501),(128,14942159953224739758086),(131,238708374114467845),(145,88307583796793063756702970901264732645314704198123524),(146,98966516727957),(148,98966516703367),(149,127007351972033),(174,9335065928873888948376),(197,1126020867819806867),(213,247610980067397176060280905734),(216,8301958157414907936913),(221,4665429631618367294788790045098012),(222,1382806833200303608436959859097664609058979844),(233,262472608284899506942170570772),(251,711654512695975969),(264,55616823417926319323906193),(267,869299194304913553),(281,548888),(282,222108194734179),(283,218259904036963),(284,224307217989731),(290,3837377657284981858309),(293,14905203422929881440260),(294,10773348927599370608644),(306,8412530502476195242009),(310,463926292795170823),(311,727944410248868925175312482310),(312,1324114368224616454),(313,1324114368627269638),(332,139104597156028),(336,2072639),(343,722988418703555085364703068164),(344,9002961468658854166676),(347,1769972931565568044),(350,8781695134059420057773),(356,4612154448320146055213),(365,1067459227310989472),(380,127008962560169),(387,213861857525859),(393,555361594152593699966346006912925086269446),(403,1053948428160475281),(409,125359158239364),(419,1159777602312726637377119340176283370891943942),(420,76472970796820940098805928),(423,9002857884217016221843),(437,8301827550826086908040),(438,846777897163456660),(443,828761848849604741),(466,1819488887564034066),(472,9003029036947452944562),(474,70124486754712069675851909),(475,1532059),(490,71939609554648582168281236),(492,1000343807017002160010809196548),(494,1053948428361777309),(496,1053946228801650845),(507,1098984424098472084),(511,9261130317297867784340),(512,1135011022027219100),(517,174826644299806),(518,4501537034271128436773),(519,869283249305419806),(521,70730462351584870983368863),(522,128655814025388),(526,4353927054535982620742),(531,9224218816401206665373),(541,2393586806745581217320862983831572),(543,216060880781411),(555,80273342496835),(558,1315885540795202599848743799782625449548636164),(559,108311694327940),(560,109411205955716),(561,116008275722372),(562,124804368744580),(567,3837377671030823256069),(570,6789212564924643311646),(571,11953940561512800755716),(576,112163609419908),(577,125357748953220),(578,810740302977540228),(586,9003029036946714640556),(587,12027736546106405347334),(589,1044962122311262409),(596,963883583378350214),(597,1035941177416278150),(598,1035945575865442438),(603,556721560505211366819408770103642387791876),(619,2535558722513438584592790202818580),(621,17282032998591435869878471911140278276),(623,15053020595190753755202),(625,112709740839044),(627,68726255427661),(628,113809252466820),(630,1135034664748851407),(631,120406322233476),(632,5704802357),(639,15053034108739421585474),(640,97867676246166),(642,1067476821242126496),(653,4353900032388126875727),(685,119861130453138),(694,105565196886068),(725,85770296369245),(730,104465551245351),(740,138553499295900),(742,15453999626671632325746908029262159878),(752,143688266232287168330849514550963043143366879620530180),(753,2072757),(766,1139510222869659781),(768,15436906723),(779,1062977070777794724),(782,557139516014960345132813230230),(789,591805161919245383289701458056),(790,131404995559591),(804,3726625152843020312601),(808,128655813746841),(821,139104127295679),(822,8523413684433733386406),(823,8560262142083443769477),(824,235),(827,1639370194458083372),(828,1639378441399271468),(838,1098981675319500948),(839,1135037413527748780),(841,201218077605934),(847,1062977069301235887),(851,72241914774010535626440844),(853,56631627399206),(861,60480052568102),(890,14757926742554120192018),(896,531476988671156246),(899,56631627014151),(900,2515281263158786803703400460992540),(910,139104060407996),(911,125906229469332),(912,382838957635182617),(923,1751936540138848260),(924,53332018438164),(925,1769950938648330244),(926,1787965337157812228),(927,869298094524981415),(928,1751958533056086060),(929,1823994134176776196),(930,3318039),(931,1842008532686258180),(932,73753108901480723637256340),(935,3252489),(936,3350793),(939,3285261),(940,69218899284733457847222408),(942,3350799),(944,3252501),(946,3318037),(947,19948382936384840604368900),(948,3252503),(950,833250047998459944),(951,3350807),(953,3350811),(956,3350817),(958,3219749),(959,3285285),(961,3350821),(962,3186983),(964,3252519),(965,3285287),(967,3350823),(968,1801471740275482642),(969,1819486138784964626),(970,1783483730447679532),(971,1819512527466643500),(972,1842030525603495980),(975,14352044320389790793794),(976,14499618272979467206722),(977,14794766178158820032578),(979,869295895098876039),(981,3350845),(982,12913153249393756446750),(984,3350847),(985,235234904737065154255557697556),(987,3252549),(988,3285317),(989,3318085),(992,3252551),(993,3285319),(995,14942340130748496445506),(996,1139514621720789020),(997,14610298737421724516418),(998,1031425481885720733),(999,139103590383803),(1000,8634116662475946819734),(1004,3219805),(1006,3318109),(1011,80273342496875),(1013,120897157285471835579170866),(1014,1837536825943212090),(1015,122106083105086464753877042),(1016,756685010740740136),(1017,1026900988382969956),(1022,123709554892945),(1023,900800198816596040),(1025,80273342496852),(1026,864771401797632064),(1027,1134987379439861884),(1028,963850593599782998),(1029,1035908187637710950),(1030,684627416702812184),(1031,1008886589873487968),(1036,9335097462319832539309),(1041,657604719426961424),(1047,20605427496710211742750426074559184900),(1052,1031448023216103557),(1056,8117436686676624883865),(1057,810728206269186100),(1065,1139516820744765464),(1068,139104127631591),(1073,3984965149811403989012),(1082,16980435134),(1087,711649014467035166),(1096,761196308224704647),(1097,59380540940324),(1098,128655813943456),(1099,864775251229179968),(1100,76472970796818191319736488),(1101,9335178529859219923118),(1102,8634089642527449915542),(1103,139102986404013),(1104,5704917069),(1105,127006546526383),(1106,70126110225834137407889544),(1107,126459138875433),(1111,3984965149812410720297),(1122,3837377668281373466665),(1132,1134992872366907445),(1140,130305551278212),(1142,122104976183344601028255762),(1143,2150098844208105591415719610859524),(1145,2150098844208105591415721020260358),(1147,123314344747336099095494722),(1149,1044962122311188649),(1151,626466878999079603339101806748),(1152,815237304527880220),(1153,1071984270032773325),(1154,901257829137551587253078556713),(1155,1053943479821238422),(1157,46733808017437),(1170,119860593524820),(1175,981902380337037398),(1180,1008926177124515936),(1189,869298644079460476),(1190,56631157776457),(1191,56631359103055),(1192,104465954152598),(1193,6936804533563372576901),(1194,6383316631413488566420),(1195,9002880402216092672153),(1196,9335115479466718240918),(1197,1053969318747119752),(1198,1949907),(1199,4462669916623847844076646281920645),(1200,16980418780),(1201,56826191963905616159858828),(1202,1013428127551529110),(1203,270245118056046617),(1204,1067452076055625780),(1205,130300450209876),(1206,9297884160865784561694),(1207,833265447134036008),(1208,139104597278908),(1209,869283249036984350),(1210,123709823844553),(1211,1139531664151019550),(1213,139102986444981),(1214,139102986346669),(1215,128658364006559),(1216,977365238222061640),(1217,16778797215),(1218,869281597823434782),(1219,101166211129494),(1220,101167016435862),(1221,8597047484457519939624),(1222,9335151507164830122180),(1223,101715093749800),(1224,101709120864280),(1225,139095536541757),(1226,833265441161150488),(1227,8006751703237483102272),(1228,8006598580850152505374),(1229,139104597409980),(1230,118210990121095),(1231,1026943867390058592),(1232,1053948428160475305),(1233,869298094524932256),(1234,1013430875927609497),(1235,8006589573650897764380),(1236,139103590645948),(1237,139104663273524),(1238,262470492037476332793191841836),(1239,131407344517292),(1240,1071984270167023791),(1241,869299194305118377),(1242,968384434159108228),(1243,6936804533563641110676),(1244,129757942775983),(1245,1139538264442929327),(1246,1139548159443738805),(1247,869295894964723865),(1248,855785095612776583),(1249,1013416029701980302),(1250,8302007721203017785480),(1251,1139548159443640477),(1252,101715093651496),(1253,833251703238492188),(1254,8634058124478226407589),(1255,1053947328648847525),(1256,101715094102056),(1257,139101979771037),(1258,139102986346653),(1259,1139511872942481556),(1260,855785096015585430),(1261,15705039020),(1262,6641553030194527731764),(1263,7895931627206777421888),(1264,725165861937872960),(1265,725165861937872926),(1266,139102986403949),(1267,139102985756733),(1268,1139534415481462938),(1269,1139534415280079053),(1270,139103321890973),(1271,1071984268623323333),(1272,139104060407987),(1273,8560118007651766665352),(1274,8560158544446727987336),(1275,869299194036560032),(1276,1139538263033618601),(1277,8560158546095726968968),(1278,7416460413525734768776),(1279,9334921797190722723889),(1280,454896551270359060),(1281,65289410679057909577621637),(1282,9003029041897000100018),(1283,711652310518341665),(1284,2072814),(1285,160630891546948053997577512417430362701828),(1286,2150190453584585897409895756611588),(1287,1139539361270243502),(1288,15973466291),(1289,2150183033198643116711202311913476),(1290,9002839869819446263869),(1291,62871706505693199774892168),(1292,1139539361270186141),(1293,1126034062429536443),(1294,73753182904656193364131925),(1295,3837377660034230853670),(1296,8633932011591884415126),(1297,9335151503865624019122),(1298,50583239565341),(1299,53332018634781),(1300,3726625148993387438100),(1301,68009493773195773224362132),(1302,8412616123095850721344),(1303,4058752127208035762214),(1304,130857454665901),(1305,76171108339870595209101516),(1306,16845750444),(1307,1053948428026110109),(1308,55531511914569),(1309,810733700538114069),(1310,8412616103304641421340),(1311,869298093920936096),(1312,76171108339870595208839340),(1314,7010605009111549714582),(1315,184665178586136593),(1316,8412616116498780954676),(1317,83015275585556),(1318,70125593649444429728252040),(1319,591805464962424588981524570308),(1320,81919790981188),(1321,1098981675319500964),(1322,8634116660276118233255),(1323,126457260343401),(1324,1053948428361834670),(1325,7084401004151520624668),(1326,990912328638914717),(1327,9002839869819446468756),(1328,382835108740366361),(1329,104466155503782),(1330,864776896871931929),(1331,53332018831428),(1332,9297861642867714990100),(1333,16443621569),(1334,554661821920362761248994148500),(1335,463926291520200745),(1336,16980492478),(1337,328780366661976069),(1338,16779165855),(1339,62870636653085369849487502),(1340,1053948428026290336),(1341,9999974485),(1342,8412616123096320614464),(1343,53199193175658590463164552),(1344,113260906021007),(1345,1139539361538752701),(1346,83021047455814),(1348,5111771392894879038909064716451988),(1349,8486403092793753395252),(1350,130857454641328),(1351,113260906135695),(1352,3837251556495415623705),(1353,68725181227028),(1354,2150128559605231334346751075393563),(1355,963857191877664901),(1356,123708816752797),(1357,76468284715774289694335017),(1358,120411020517574),(1359,118761685827731),(1360,55531042054164),(1361,70729281750956954652770452),(1362,2048193),(1363,67959174866354879642439290149492899844),(1364,711616575517696023),(1365,8412616123095850680340),(1366,58035228545009892223819799),(1368,70730462351584870983385245),(1369,109413756452999),(1370,127005942497455),(1371,6161744005855139651682),(1372,8633945522391034888349),(1373,1053948428026118301),(1374,56630687875094),(1375,8633945524590595014815),(1376,8412525992278625779732),(1377,123709555335328),(1378,1013430327178428573),(1379,69520245219349387025907865),(1380,1139510222869700741),(1381,9334899279194195927108),(1382,68725986992148),(1383,16443564239),(1384,711647912471830561),(1385,106115221569702),(1386,126457259827241),(1387,139105000005820),(1388,68010010282024888819695752),(1389,56630687899670),(1390,896273505820680200),(1391,6308945942),(1392,604184865318294815096062640276),(1394,127008962560166),(1395,3837283095438514528273),(1396,869295895300382880),(1397,1040432680938946695),(1398,9261364533069014925476),(1399,7010550965916021211281),(1400,8449437547608159715461),(1401,131403989008559),(1402,139100570402991),(1403,101167217893526),(1404,130618134431408136),(1405,4353927054535982620710),(1406,869295894897623190),(1407,1053943480022565014),(1408,454892702778163205),(1409,463926292795432998),(1410,12953493654),(1411,1139539361270268085),(1412,130854635815084),(1413,8523409190730717511816),(1414,6494006103054195196039),(1415,1139539361538744494),(1416,68725181423645),(1417,129757943226544),(1418,1071984270167023814),(1420,138549068832798),(1421,1556652),(1422,12148007065),(1423,9335115476717939490980),(1424,128654538801311),(1425,9298185943824139460677),(1426,125355601207437),(1427,1013428127148458119),(1428,129757875667113),(1429,122407650373614628820762655),(1430,73751264213560905203613829),(1431,247610980104290664207699984388),(1432,125357748199508),(1433,123709823844559),(1434,1135032463845720169),(1435,15503999145),(1436,3837138962656105013265),(1437,454896551270432809),(1438,1139539361538703520),(1439,9002857885867424759941),(1440,4624934140076169162931527503552660),(1441,3726656680789190877209),(1442,436895895045480456),(1443,2072766),(1444,9335178535360132718612),(1445,125359158239381),(1446,65289410611503914898604180),(1447,50583239368729),(1448,70730204196258027646017668),(1449,53332421550148),(1450,9335065932722111774748),(1451,1098984424568430756),(1452,1139544860908814523),(1453,1012661248707172562111654150148),(1454,139101979844796),(1455,981897982156210240),(1456,3837377677628564643848),(1457,463918595274121235),(1458,123616502437752869096587270),(1459,14831755284),(1460,869298093987987615),(1461,869298094323564692),(1464,12953493527),(1466,968379483134885918),(1469,3837242545447534395399),(1471,1139544859096899772),(1472,2072735),(1473,869298093987979421),(1474,37480722203628425615786028),(1475,87421644406812),(1476,3984965149810598518789),(1477,1639378441399271473),(1479,2072807),(1480,1013430876800024728),(1481,58830852235300),(1482,1139542110049312935),(1483,1581237),(1484,1135025313731870844),(1485,7084364959959796064320),(1486,139104597016749),(1487,4353900032388126400519),(1488,139101106339870),(1489,105561438289950),(1490,4353900032388327940143),(1491,382828510462550021),(1492,486445941273698340),(1493,58337460013472183867310204),(1494,48855051566222284086320996748709904388),(1495,869298644079050780),(1496,139101174407316),(1497,106115490054320),(1498,16912228436),(1499,127558852673712),(1500,8194403000552023860202370641592338),(1501,486445941273698372),(1502,83069744549394728829604359559300392495053092516052996),(1503,106115221495968),(1504,76472675473221492698374208),(1505,2072751),(1506,752158315127275528),(1507,468429892825489444),(1508,9335065910730000933012),(1509,468429893161099341),(1510,1892542),(1511,7121298999746992775313),(1512,127008761372873),(1513,35667370430758769427931209),(1514,19647221428669554555518988),(1515,3837283095438648746009),(1516,35667370430758769629257801),(1517,328785314934104084),(1518,3837359656632179695633),(1519,1139544860908757149),(1520,1026940575633997924),(1521,1139544861311647922),(1522,127558852591782),(1523,8117432183074782183452),(1524,65893578449967793822720146),(1525,12885696596),(1526,44531004028663239178086170507977293828),(1527,1134975279308193816),(1528,16913006689),(1529,1013430875927609489),(1530,2072783),(1532,869299194305028256),(1533,106115489849501),(1534,968389381894693031),(1535,15503909065),(1536,1949923),(1537,14905446628855839596585),(1538,127558852821167),(1539,15705055404),(1540,130857588760753),(1541,54429382639636),(1542,8560118005452407775367),(1543,139103925870751),(1544,14462679751585358790686),(1545,11745460383),(1546,118209849499807),(1547,128655813984433),(1548,1139539361538760885),(1549,9261364504478491115668),(1550,15503704239),(1551,118211593429015),(1552,869298094524858513),(1553,40546078726349731936860903593536077972),(1554,7674633752568625479820),(1555,70125667467949770584162437),(1556,70126110225837986101665990),(1557,118761685852295),(1558,8560118009301034016903),(1559,16778772655),(1560,68725181227033),(1561,1040432680939102358),(1562,896273505820680260),(1563,262472306053458110236139733022),(1564,127558852845743),(1565,981897982155882520),(1566,855785096216961193),(1567,454914145603756037),(1568,981886983952621719),(1569,1013428677307343008),(1570,65289410719601851297374341),(1571,139105000005852),(1572,6198808639033460457492),(1573,128658364178609),(1574,3837377677628094857224),(1575,9500898118144527344800569559332330378052384268309),(1576,1044961021591658672),(1578,70730204155725628784558120),(1579,7969822200040766210183),(1580,1067410293070250052),(1581,118761685926041),(1582,65288783476248604302254213),(1583,9003065051450283573396),(1584,120410953269398),(1585,563005484866117705),(1586,855782345155928198),(1587,10134208599),(1588,106115221569686),(1589,58337681387912967379746973),(1590,14831755332),(1591,9003056068993060610221),(1592,9003074085041173471396),(1594,1892511),(1595,57430765635211376213024841),(1596,2072769),(1597,67793163348704680587185952576523223044),(1598,69520355926838725850808488),(1599,50583239565337),(1600,19608263106005427629073704767505768452),(1601,128655209939116),(1602,1035925232349929606),(1603,1062977070509400240),(1604,8449437547608159789189),(1605,454914145604149268),(1606,123709555286176),(1607,123709488177312),(1608,52232909922324),(1609,46733808017433),(1610,170158797759864815615706548080821821030404),(1611,869298094323605664),(1612,579414275993158908073238290580),(1614,238708374383042582),(1615,98410317651988),(1616,1556655),(1617,123709823836361),(1618,105181121531399714988720156),(1619,123709823385745),(1620,138553968263198),(1622,1728702),(1623,2048231),(1624,5839020054),(1625,8634089656273023344775),(1626,1695934),(1627,1031425481885646996),(1628,382841706011574301),(1629,1139540463197888669),(1630,9334921797191528063129),(1631,869295894494961817),(1632,64987179224159199817810068),(1633,8449478083853298245780),(1634,163423802254450952530827460612),(1635,2398355985747239239697),(1636,65289410679062857581273238),(1637,139103590424749),(1638,8818075149170713051206),(1639,1013430876397641885),(1640,118761685926023),(1641,972895730904801415),(1642,328780366661992465),(1643,139104194740396),(1644,138003206561927),(1645,1013430876934512793),(1646,8449478080004202143892),(1647,184665178586120209),(1648,1071986467646464175),(1649,534838459649385091711076327509),(1650,68009493773195773224362134),(1651,1013430876934217881),(1652,120960977617050),(1653,14027448510),(1654,120411020517511),(1655,127557242003632),(1656,65288783476248604570755222),(1658,70124486732196270763475077),(1659,1049465172316979241),(1660,76473782561669116780339374),(1661,8486475169637500305608),(1662,10773348927599706152964),(1663,68725986992196),(1664,120411020517526),(1665,88859885123832280323784710),(1666,118761685434515),(1667,238707824627228694),(1668,73751264213560905472090245),(1669,8560302678878136598664),(1670,51682885230617),(1671,554661821920322225003855773841),(1672,7969898764533436194951),(1673,5839044630),(1674,123709488152729),(1675,12027736547755672788998),(1676,168799662255901385314287837108813141786644),(1677,72240106916522971331068040),(1678,1139539361538506905),(1679,201218077605927),(1680,12349333654),(1681,1035951066376331360),(1682,57128534157826009028919432),(1683,869295895099072681),(1684,106115221471382),(1685,972895731106496665),(1686,869287647956426902),(1687,1013430876330598560),(1688,3837377684775725768740),(1689,127006546477225),(1690,32644834507272614469509145),(1691,118761685328007),(1692,531474789647507481),(1693,292749920375586836),(1694,252563344724350999821138575364),(1695,64683767101067584267813015),(1697,9335178535359664062637),(1698,391848903789715464),(1699,1135008822265348120),(1700,262463237744553761983627837444),(1701,44863351597381040143491275976083636230),(1702,8412679160296561352741),(1703,9298059812248247607377),(1704,178283313818643190094904737796),(1705,262470492037476332790507159556),(1706,14497276051),(1707,702607724915138581),(1708,85765463941141),(1709,8744747577974843482260),(1710,99517547618454),(1711,7969961801733610045575),(1712,2028486098790218399601680219283477),(1713,391848903789715476),(1714,163423802254450953630540414980),(1715,119687567288493311217205314),(1716,1031423832416788613),(1717,137454927298732),(1718,20771337597365468860754538394114605085),(1719,1071983720276967590),(1720,2150187984958800258232302042628102),(1721,968375086901149849),(1722,1008926177124515965),(1723,65894464024312463240667261),(1724,139625333820366856),(1725,382835107062530056),(1726,108308070047764),(1727,8486358059002610696360),(1728,10134151238),(1729,1139510222534156436),(1730,104465954152614),(1731,468429893160902701),(1732,2150190453584401461496005454520324),(1733,3837161484502867968005),(1734,1949759),(1735,968378385838686361),(1736,3837251556495415607321),(1737,144297005627674727207321776929832091926532),(1738,19608222563471558257265569583452962820),(1739,90713736257556),(1740,454910296507981849),(1741,91816603738213),(1742,32989308690468),(1745,3837377684775725506565),(1746,15089828501747556081668),(1747,104465752727702),(1748,3837283095438648746001),(1749,554661822510618035362561425417),(1750,4353900032388126728239),(1751,470462553483873065505227350052),(1752,2150158270771006118241827769647143),(1753,391835709247488007),(1755,807168341448865030987638505513),(1756,28412966728615186464415748),(1758,139104597278781),(1759,1012670619247540825065447899140),(1760,67792777968065419576748815993490915332),(1761,69520245147285744533102742),(1762,69521536464407450164109462),(1763,8486317493615514615836),(1765,6567788573550717419548),(1766,8275530163086773372603837805109289),(1767,1801504729315311634),(1768,4549520817836272895047241051886736629379178524),(1769,531478638341349426),(1770,35667259750294327371571209),(1773,8302030241949530955840),(1775,5354734418376218543577812869103620)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968572,get4 s1968572 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968572 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c7a2f7caad15bd 0x99c1c247e18cf6 0xd0c2f78c031522 0x13742c886c90682) (w 0x2d6c3ef812d0b66 0x12343a18235032a 0x116c09a812f165e 0x158422e84f90ad6)) (q (w 0x17be3748adf0ac6 0x1684640873111cd 0x178459784890bde 0x116c56f8135025e) (w 0x158c27c86e90ad6 0x375426f45e18ac2 0x23522f7c45b1a7a 0xd92410c8791702))) (q (q (w 0x23f61218831878e 0x4b405a8ba31042 0x4d42b084f90266 0x116c5ad87f90fbe) (w 0x2b7c09786e90ad6 0x217205ac56308d6 0x158405a8a9309ae 0x2e1c42b40b58bc2)) (q (w 0x7c44738c809283 0x15ac244845b0b46 0x25042d084de92f3 0x594244897910e2) (w 0x178405a81ab165e 0x4cc09a812f16b6 0x1ba42b5845b15be 0x2d62b0856309f2)))) (q (q (q (w 0x20722f0c98710f5 0xd944668979994e 0x99c2f081fb086a 0x2e9c149829703b2) (w 0x167405a801f004e 0x4cc09685610ac6 0x1cc441040b595be 0x2d408588c10bc3)) (q (w 0xd456f8133073e 0x5c42140b582ae 0x2a1e09988209487 0xb4433c4a9195be) (w 0x90c571c365155f 0x36943fc8a911a6a 0x2b7c374856b08b6 0x2a462b0856309f2))) (q (q (w 0xc5414a82f70199 0x164436483430f2e 0x16cc050820509ba 0x22345c08948962f) (w 0x2c5c2d18c8116db 0x122411a8d03047a 0x2cbc0b2848d0962 0x4cc548845d0356)) (q (w 0x36943ef87430862 0x1d4c39d87870eea 0x15ac22d812f0e6e 0x13e456f81350dd2) (w 0x187222ec5610ac6 0x1dd642e87538832 0x135c43c88cd1492 0x24da548c59d0c06))))) (q (q (q (q (w 0x32040ec85890be2 0x2cbc0b284af0912 0x2a4c2d08a910356 0x158c2ce84f908ba) (w 0x4b40ab85670ac2 0x2b7c0998135025e 0x1176374856b08b6 0x137c244861d118d)) (q (w 0x234c22d859d0b42 0x5400888429523 0x16fc2dc8185162f 0x18740ea872b0a5e) (w 0x2a442af8a491386 0x21e420c860309ce 0x1b5c28049c38ce2 0x270c15782671306))) (q (q (w 0x21e4466840f1042 0x11740858a3b02b6 0x4b46d287430f02 0x2b7c0998135025e) (w 0x1176374856b08b6 0x7bc4e1cbf31039 0x106422883f110ba 0x21e446688c711aa)) (q (w 0x13742d941ef83b2 0x1ea43a087dd1523 0x68416383d70f4a 0x7bc53083650686) (w 0x2dbe188859d0862 0x21e44668775118d 0x1dd62ce8adf025a 0xd045b9c41b0711)))) (q (q (q (w 0x2dbc549877514c2 0xa4c14b826705da 0x158c27c846d004e 0x4240348ba70ac2) (w 0x4b409980b508ba 0x57a05ac03515be 0x6f40d083c7155a 0x29841b286630682)) (q (w 0x11643748d350486 0x208222ec5610ac6 0x117622e88c11ac6 0x36cc4698123014d) (w 0x239c26f40a788b2 0x2f5c0b2851903e2 0x3694597882f00e6 0x32446d9812f0ad2))) (q (q (w 0x15842b184f908b2 0x199c1a286c88eeb 0x58421d81ab0cd2 0x29c3ba882f8ade) (w 0x32446d986e908ba 0x15842b184f908b2 0x153c044862a88bb 0x2a043168843050e)) (q (w 0x1cb40eb830b00aa 0x10b44c386d706a6 0x369426f851508ea 0x22643c88d3025a) (w 0x83c04487b30add 0x292442e8d6310f2 0x180c26b88c1119a 0x11642338c910dd2)))))) (q (q (q (q (q (w 0x2a4c2b0856309f2 0xd405a839f08ba 0x34c26f408982ae 0x594299851903b2) (w 0x12bc0398bd70b12 0x4bc2b48da5165e 0x11646d981570ace 0x32446d980a7105e)) (q (w 0x158c27c84590b3a 0x7644e140a78ac2 0x2a1c0b0815f00da 0x158c2ce88cd1492) (w 0x1ba405386030ac2 0x11763fc867881a7 0xd941a28d8716b6 0x34d4121860514c2))) (q (q (w 0x158c27c845901a6 0x34e37480a70ac2 0x4b4099875310f1 0x58403689c288b3) (w 0x2334524822708b2 0x34c54984d710ba 0x167405386030112 0xd437485610ac6)) (q (w 0x42c5434089816a 0x34e69c8820814f 0x1d1c0318d451041 0x34c46988c309be) (w 0x76465340d38dd2 0x18c18e8163103a 0x2f2c2fd8347189e 0x15bc28e80f901a6)))) (q (q (q (w 0x1ba446a85c1014e 0x233446180fb1476 0x1d0c3c940638216 0x18e3988062814f) (w 0x11441c483271501 0x1cac0d686d70a5e 0x318c463861d0e52 0x10640ea818703ae)) (q (w 0x2c5a069c671044e 0x1924463861d0b7e 0x34c26f85150a32 0x10640ea8189030a) (w 0x4b40998da510f2 0x19c411388d31186 0x3e61f68b1a81a7 0x21e40d6c41b17f6))) (q (q (w 0xf72193c6e91a72 0x106c39584510d46 0x36fc55388d10622 0x15bc28e832709be) (w 0x57446a84e701a6 0x159c03188c1044e 0x3ec51d81570dd2 0x42c46688d31186)) (q (w 0x25a438b40638ce2 0x28ec46685c10dee 0x18c46788d50dc2 0x12bc2c440d38216) (w 0x134c6e0815d8be2 0x230c43c820f0bb2 0xc9e3f488cd11a6 0x2d4460873101a5))))) (q (q (q (q (w 0x34e04480350216 0x14ec2a780110155 0xb9c34386f90b12 0x1c6c2f981b90be2) (w 0x170465d83f10dc2 0x290a1a3c671044e 0x33ac22cc011002a 0x16242fa83270a06)) (q (w 0x134c2c68dc1095e 0x234c461856709b2 0xc9e33888cd044e 0x231c2af859d0c39) (w 0x2f5c09681350246 0x137c28e85190ade 0xc9c3d688d31186 0x1fa4466815710f2))) (q (q (w 0x114416a82628247 0x1a6c1dd86190022 0x13ec46387150cb2 0x16b42af846708d2) (w 0x175c69c84df09e6 0x1b4c37686fd0246 0x106c394872b0d96 0x233c1a388d5044e)) (q (w 0x12dc2b380f71476 0x234c37480fb00c6 0x34c0ab80b51186 0xd4044810b119a) (w 0xe7c4c340638ce2 0x187442e408982ae 0x2240f784191526 0x6fc4668879118e)))) (q (q (q (w 0x15842ce80b5174e 0x99c0b0812d08da 0x9c14982970622 0x1a401a81090ac6) (w 0xe7c556408980c6 0x188c68140d382ae 0x26b415b85230f0e 0x48e149829705da)) (q (w 0x48c44684190711 0xd0c21a82c701a6 0x29841b283410d8e 0xa4c14b82670112) (w 0x13e4013812d0ad2 0x158c6488161037e 0x4240348ba70ac2 0x2d403180050002))) (q (q (w 0x21d2002c0350dd2 0x234446080638832 0x116c09a8a0b0e66 0x21e446986e90ad6) (w 0x16942cf8adf0266 0x2262b085a711aa 0x2d637083f112e1 0x11cc0ff88cf1182)) (q (w 0x235442e8089174e 0x158c2ce85a70b52 0x1abc5b440898ac2 0x131446a83f114e2) (w 0x119c52485330e5e 0x8342cf8b530bce 0x21d446a40d38832 0x234428b85e70b4e))))))) (q (q (q (q (q (q (w 0x10646d28a0b09be 0x234c0ac87331182 0x116c09a80890212 0x4cc43c86e90ad6) (w 0x11c453341ef95be 0x161c30180d303de 0x121c0ab85670bb6 0x230451d813310f2)) (q (w 0x2b7c04481590e66 0x2cba069c6e90ad6 0x23dc2af85e709ea 0x34c5d6848d0922) (w 0x1cec3a187870f02 0x4240ac815b1b4a 0x4d409788d30112 0x1ba42b5845b15be))) (q (q (w 0x361c39983d68113 0x29841b287a90686 0x34d412187430c0a 0x2b7c09a812f08e6) (w 0x289c374856b08b6 0x42c2b085a70ac6 0x2cbc24484de81a7 0x116c09a812f1b4a)) (q (w 0x6ac2f2816482b3 0x15842b185a501a6 0x4d422d80890216 0x1ba456f856b025e) (w 0x34e39788d48113 0x2242e988791702 0x2db20adc005006a 0x42c2b081d30b4e)))) (q (q (q (w 0x2242e9815b09e2 0xd92002c035000a 0xd82044c3c5048e 0x262445f83410792) (w 0x22ac1cf815b9702 0x21dc09688a90216 0x55c01a8adf0266 0x312445f41ef800a)) (q (w 0x11ac4588b810c3a 0x42c2b0859d0ac6 0x7bc20c812d1152 0x2b7c0998877116e) (w 0x2cba193c005006a 0x22b40ab856702ba 0x4d409784f90b3a 0x22dc09988770436))) (q (q (w 0x68430e885a82bb 0x11b401388b106ca 0xc9c0d5816502ba 0x4cc43b81ef0832) (w 0x15ac096812f026a 0x167445686e915be 0x42c2b0856309f2 0x1445b80351152)) (q (w 0x57c0218dde82bb 0x1d446d2856f02c2 0x4b40ad41a18dd2 0x137c28e856f02b7) (w 0x1ba4239846b0342 0x158c27c88bd115a 0xe7c0ae8c910ac2 0x55c4558d6310ee))))) (q (q (q (q (w 0x1401a88a90216 0x5740ad843a82bb 0x22ac1cf8d6310ee 0x42c45e88ad0dd2) (w 0x55c01a80051152 0x150c6598c5482b7 0x216c1138d2f0be6 0x2d1c37e88bf1526)) (q (w 0x11ac458841b0e52 0x42c2b0859d0ac6 0x1445b80351152 0x2e420aec67102b6) (w 0x10ec09988770436 0x159c45b815b02ba 0x167445e88ad0dd2 0x14454810b0ac2))) (q (q (w 0x22aa0adc157006a 0x282c45d873300c6 0x167c2b184f908e6 0x15842d388bf0dd2) (w 0x2b7c0998877026a 0x22a4085815b03a6 0x1401a88ad117a 0x9c6de836480c7)) (q (w 0x18c45c81590dc2 0x169c56f856b117e 0x13e40ad81d30b3e 0x42c2b085630b3a) (w 0x1445488ad117a 0x201201ac6e9006a 0x6e40418b25069e 0x1b8c3e4802902e2)))) (q (q (q (w 0x23ac4cb8221023a 0xa647088db10be 0x212c41a89ed10a9 0x4745e44063907a) (w 0x269411d88651232 0x10f433c81d91126 0x1e4c6e682ad0742 0x1d0c3a387f7074a)) (q (w 0x5662fd86c901ce 0x32a43718bdf1281 0x56469e8dc7026e 0x12427c859d0466) (w 0x56603186e90ad6 0x56443589d51275 0x167409680290b3a 0x339a014c0630c06))) (q (q (w 0x292442e81598b06 0x18c01488cd02b7 0x13642c885a30b42 0x180c2ce8adf006a) (w 0x20da014c46b08e6 0x68609b815d9702 0x124442786a319ad 0x283c0d0874709be)) (q (w 0x8cc371897d12e2 0x19c4374856b0092 0x7bc398885483df 0x2b7c01a883d107e) (w 0xa423984f90b3a 0x22020f7c5610ac6 0xa2c21e43279702 0x269457d889303b2)))))) (q (q (q (q (q (w 0xa2e19386930cf2 0xa2c1a3cb1d110d 0xab415983bf074e 0x17ec5d086c91a32) (w 0x4dc24b85b317de 0x1f5c3fa87fb01ce 0x1e7c3d087470f82 0x8cc37484df0f96)) (q (w 0x1242b084f90b3a 0xa2e2b1846b08e6 0x23ac1c7897d15fd 0xe3c57f434f8ce2) (w 0x153426243a58ce2 0x160c25bc65308eb 0x14564be83a489af 0x14522c6c38f19e1))) (q (q (w 0x10f2302c59d025a 0x7340be819b1806 0x100c3eb85b303be 0x4dc4a887430e6e) (w 0xd3c28a8bef071e 0x167409680350466 0x1ba42b5804909f2 0x1484014847315be)) (q (w 0x158c01481ef0516 0x15ac01a8adf0ac2 0x45c407419b8dd2 0xe146848a5f050a) (w 0x24d41c7834b074a 0x124425b88d08517 0x4dc4104515890e 0x160c28a84df0e8e)))) (q (q (q (w 0x8cc0cd88cd1492 0x12427c8467006a 0x180c56f86e90ad6 0x15842b1802908e6) (w 0x1c14364419b83de 0x137c3a380e70a2b 0x187602485fb0922 0x265c42f82210b19)) (q (w 0x18ae1f98b408b1b 0x11ac09687310b19 0x180c2ce815b15be 0x18bc366828a82b7) (w 0x187449a86530d2a 0x2a4c0ad88cd1222 0x8cc01481ef0336 0x158427c812d006a))) (q (q (w 0x2b7c374856b090e 0xa62b1846b08e6 0x56e41e885310a9 0x5dc08b8083100d) (w 0x2c8c2c18c4502e6 0x66e1cc822d0692 0x4b40cd897b1275 0x336a0f7c60315be)) (q (w 0x7bc4668a490b06 0x7be301803502b6 0x2d02145cb051079 0xe642c6c11d07d2) (w 0x18744d385f08c3b 0x27842c6462d845a 0x10c41cc862d10d6 0x29244ee89a48b1b))))) (q (q (q (q (w 0x2a4c145858d119a 0xd4014843103de 0x15842ce8adf025a 0xa62b1846b0c06) (w 0x1b24073800b0de9 0x11cc01486690cce 0x1242b180350466 0xa656f86e90ad6)) (q (w 0x1f2c3bd87891759 0x196436041ef8f3e 0x258442a458d8cf6 0x2eb2316c84d0b3a) (w 0x1cc431646878f1e 0x2c1441f462d8ac2 0x4b441e862d0deb 0xe3c4eb462d95be))) (q (q (w 0x1d4e42f8751823a 0xc1c11c877b0d0d 0x2fbc30288208d0f 0x8cc0248b2f026e) (w 0x16440f7460589f2 0x136c07386870d92 0x181424484b3091a 0x7be02484f90466)) (q (w 0x1816096834f1181 0x233a3bac38f0709 0x1dd23d4c8d512c2 0x1eb62c886c90682) (w 0x77c54a84050399 0x1d742d9813b0166 0x137c4d687d70ed2 0x1da6119879f0f96)))) (q (q (q (w 0xa4c3108b650471 0x10140be81cc8f67 0x1d142d9813b03be 0x1e1c3c687d9056e) (w 0x1da429084911a06 0x12409687b30f5a 0xc74149826705da 0x2f9215bc2970632)) (q (w 0x24cc48889350c9e 0x181415b87a88c9f 0x7bc001801f004e 0x15ac27c859d15be) (w 0xe3c62f41ef8dd2 0x238c48086e5023a 0x1cc415bc6711182 0x12246a94605825a))) (q (q (w 0x2a4c302476988da 0x2b7c2b0856303de 0x7be01a80290c5a 0x2082302c3931a51) (w 0x1cdc09b8bef12ee 0xa4c0138cfd0ef6 0x1eb60248233052a 0x4dc5f7897b1041)) (q (w 0x181413387ad0356 0x13e42ce812d0466 0x11523d6c4310092 0x1eb42b547b387d6) (w 0x32623d6cadf0dd2 0x278408e884107d2 0x19c421883991202 0x21741c9889c8fb3)))))))) (q (q (q (q (q (q (q (w 0x1f6633887d9119a 0x2a4c56f859d025a 0xd431681ef0f5a 0x7be01485610ac6) (w 0x18b64b087311291 0x273a3d6c5610b3a 0x1ecc1b7844f0df6 0x2a4c4a483eb137a)) (q (w 0x8b41cc895710e2 0x1b941a087ad11ce 0x24dc469893f0d92 0x7bc334866710a2) (w 0x15842ce80350052 0x23aa014c6710dd2 0x9ac4d641ef8ea6 0xe8c36447538922))) (q (q (w 0x16743998be68f5b 0x23023d9c5a90b4e 0x4ea3d9c7b30e66 0x23dc509876f0006) (w 0x1dbe2cf84f90466 0x21cc30ec21f0c39 0x1fee5d783991132 0x1b44417c39318d1)) (q (w 0x217437b83f10e36 0x180c0ad87fb11aa 0x2b7c2ce812d006a 0x214e3d985a90b4e) (w 0x10c4480834b12ad 0x167409687fb0dca 0x22762d485a715be 0x235446780b510b9)))) (q (q (q (w 0x1ecc429815b113a 0x16a42d3859d006a 0x2b7a014c5610052 0x7bc41f47b396e2) (w 0x7bc3fd815a83df 0x18ce14286328ff7 0xe0a429c1450031 0x354a44ec671082a)) (q (w 0x22b608685a30b5e 0x250600e8023052d 0x2f124bbc38f10a9 0x36e43ba801d0046) (w 0x16741a785b10696 0x26f641f8adf025a 0x329a4e1c34b0ee9 0x20d440989ed844a))) (q (q (w 0x99c4e18a439096 0x8c4a08293063a 0x4b42ce8db9003a 0x33c03a4a6795be) (w 0x10141398c03052a 0x122424881cd080e 0x373c45685170a42 0x1d0c005874d0f0e)) (q (w 0x68c0cc87670e76 0x8cc533810d033e 0x1ba42b5804901c2 0x85465341a395be) (w 0x299e4358857102a 0x1b22553cca71049 0x2a9a58bc6690cce 0x68c4de4aa7934a))))) (q (q (q (q (w 0x338a0d1c029006a 0x157c02f84b3132e 0x1e525a9c6e90ad6 0xf141b24b5b862a) (w 0xb1c1b24b65847a 0x11ac26d4b69847a 0x27fc4a04b6d804a 0x157c4568db910ba)) (q (w 0x231c244848d16da 0x5cc0b7858300be 0x12409682330726 0x234c41e86e90ad6) (w 0x250656f80e101ee 0x160c2a686590989 0x90c571886293ff 0x2dbe1c9816e95c7))) (q (q (w 0x264c4624b71845a 0x34724c9c55f115e 0x12346814b778ce2 0xf5a5bec4b316f3) (w 0x2de448c4b878b46 0x5cc0b7858300be 0x24ec42a822d0726 0x2e360f788c096f3)) (q (w 0x1e543a987891a05 0x253450947538526 0x21644ac4ba3929e 0x2166338886d127a) (w 0x2c523f0c4670fc2 0x2f163268ba78d2a 0x1f845e4c943128e 0x12343b485a30b42)))) (q (q (q (w 0x167411d8243165e 0x2cba5efc48709f2 0xd945be871115c6 0x1cec3fc878717be) (w 0x13e409682330e8e 0x15ac02485610ac6 0x22225efcadf0dd2 0x2fde4d48bf39702)) (q (w 0x154c2a380150185 0x19c42f981d70a7e 0x1cac37e869d042a 0x2154447842d0e52) (w 0xeec3888bf71276 0x4dc1b183610486 0x30e2ce812d068a 0x1d043a987a5170d))) (q (q (w 0x1c445b482ed086e 0xd9414982970686 0x2f7c120801f06c6 0x30c02484f90466) (w 0x15842b186e90ad6 0x18b447340c395be 0x218c1a0893f105e 0x30c3318851162e)) (q (w 0x167456f812d0dd2 0x122423b40c38ac2 0x1f5c3ed879f0f72 0x8d2316c4f90b66) (w 0x1c46244848d0f8e 0x284c3da8491060d 0x1c2c364871108ee 0x1fba316c4f90c5a)))))) (q (q (q (q (q (w 0x1e9624487110f8e 0x30e01a80c30051 0x101c6a881e90879 0x1cf46018795052a) (w 0x21623dcc2330e86 0x1b243768bc9188e 0x43c374848d1ac2 0x1ee23f7c731090e)) (q (w 0x244a3dcc233141a 0x884499884d134a 0x2e1e499884d10da 0x56448c4bc992c2) (w 0x2f2449d885510e6 0x43c121835b0fde 0x1cc42ce8233025a 0x21664b088588fdf))) (q (q (w 0x2b964a18ae5128d 0x300c148826710b2 0x1fb242cc7310686 0xd7c36483bd0b22) (w 0x1ba42468d6110b2 0x1d0c0048487021e 0x1cc42ce80ff0222 0x10f42018dae90b3)) (q (w 0x300c14b8d5103d2 0x8cc3a1834306b2 0x34f42688dd097bf 0xf141de8291141a) (w 0x21645ef835f086e 0x2407f8111021e 0x231242cc7310466 0x2f1c3088aaf955e)))) (q (q (q (w 0x1d9c09687ef10b2 0x243fc80ff0222 0x1cc42ae82330092 0x1fbc26a8a908fdf) (w 0x243ef810f0e62 0x1cd226ac2330092 0x20446b086c90e0a 0x124411a47ef86b6)) (q (w 0x16b43828c7b0d92 0x2a461c9817290b3 0x276a5efc67119ad 0x216439a49db8ce2) (w 0x1ba41ad87ef10b3 0x204408880ff0e86 0x1f2a3f7c2330012 0x1cd45fbc5ad0b42))) (q (q (w 0x24408873d0912 0xe225fdc0ff0222 0x265c5854c4993b6 0x193c41f88e511b6) (w 0xa446d782670836 0x2c2e18d8b5a8c9f 0x340c02f8d510c9e 0x1cd42d68c7b0922)) (q (w 0x1cf4243834306b2 0x1cec3c380091022 0x1fbc5fd80ff0222 0x1ba45fd88590466) (w 0x204408880ff0e86 0x239a327c2330012 0x19c442888710ca2 0x231438987348fdf))))) (q (q (q (q (w 0x1fbc32782430c22 0x4b4087855d09aa 0x8cc02480091022 0x193e3988ae489ab) (w 0x1c4e49985c110d9 0x186c2ff8a1910dd 0x19c4370867b15ae 0x119c3f0871310b3)) (q (w 0xa5417582670c9e 0x1bb43798c030f2a 0x358423487cb0d92 0x1ba4244848d0966) (w 0x8f411d8487021e 0x1704432464f86b6 0x196430b47e19222 0x1c4c3f08ae58cf6))) (q (q (w 0x24625adc23b1792 0x24ec42a894313fe 0x4b4087864f16b6 0x3fc3a1873d090e) (w 0x119c11980490222 0x193e39884d50abe 0xd6460182d30f71 0x1ee611987430686)) (q (w 0x10dc1e283bd1b25 0x13f469e87b906be 0x2df459784d109f6 0x1cec3c387670c9e) (w 0x8cc07f81110092 0x2582327c4d50abe 0x21c449f89490b82 0x1cc4087864f126e)))) (q (q (q (w 0x17bc0e185948c9f 0x9cc0f48491087a 0xa5c14882ab1aa2 0xd643068c030cf2) (w 0x1d9c36286c70686 0x1cec3c387f90e86 0x90c5c982330092 0x345c17b80ce8b2b)) (q (w 0x241405087951aa2 0xf141de82970522 0x16541af84370872 0x90c23584711726) (w 0x1f1408787310c9e 0x1cf43aa80090ff2 0x8cc08880ff0092 0x1ba42b584d50abe))) (q (q (w 0x1bbc39a443995be 0x358423487cb0d92 0x238a2cac35b0912 0x17be499884d16e2) (w 0x18364228b6f11b5 0x159c3ac8b6f16a5 0x119c374856b090e 0x17bc306805f0abe)) (q (w 0x2ef414a81d900be 0x283431282fb05e6 0x1c5437886c30f2a 0x1cf43b3812d0e6a) (w 0x34f427d84d30fde 0x1242af8b2f09a2 0x1ba42b5823315be 0x17be5aa88e085e7))))))) (q (q (q (q (q (q (w 0xbca306c9db168d 0x3dc11e835d0b2a 0x204408880ff0e7a 0x157c11980490012) (w 0x2b7c374856b09aa 0x165608784390fde 0x2134436865111c5 0xf04506464f8ce2)) (q (w 0x134469e87ef05e6 0x2b7c024855f165e 0x1cd4374856b0466 0x1d641e782d28eb3) (w 0x2cbc27e84fb0522 0x12439d878716fa 0x8cc56f86e90ad6 0x3542169c7350abe))) (q (q (w 0x1d641e082931616 0x2df43f7873d05e6 0x157c119873b0f0e 0x1ba42b58adf0092) (w 0x352a179c2d30e6a 0xc6c0c08409040e 0xb4c17982ad0556 0x1dc43ad87af0ece)) (q (w 0x134c268873d0eee 0x1cec3c38b7d165e 0x2b7c374856b0092 0x3dc2ca82330abe) (w 0x44402480091022 0x15ac26a823301fe 0x43c21c8adf0dd2 0x106c5a9839e85a7)))) (q (q (q (w 0x217a179c389070a 0x106c179883f13c2 0xd41af8daf0682 0xa5c56f812d06ae) (w 0x20fa18dc29104ce 0x106c5fc439f96a6 0xbcc1a882c1073e 0xbac17b80cf03b2)) (q (w 0x99c3aa80a10f2a 0x224c68b83cf0ce2 0xc6c1dd870f0782 0xd5c14b82911aa2) (w 0x1f1408880ff0e7a 0x11c4121810f0fde 0x13542af82d308d6 0x204421c8735025a))) (q (q (w 0x1ba42b580490012 0x30c01a823315be 0xbb46a8829285e7 0x8cc39e87951616) (w 0xe7e1e08d9c8637 0x1cd417982c90636 0x2440880ff0222 0x10e43f782330092)) (q (w 0xb4c2358243021e 0x1ba42b584d50abe 0xb2601a80c315be 0x1ea2169cd511a05) (w 0x69a179c59d0346 0xb340e1c43d0386 0x77c1268cfd0796 0xf2c1df8a0c8873))))) (q (q (q (q (w 0x354406781c5087a 0x77c11982970522 0x300c0be81a6838b 0x13f469e81c5086e) (w 0x2df459784d109ea 0x1e1c3c08dcf0872 0x1cec3a1800b03be 0x157c0128d650ece)) (q (w 0xb2401a823305e6 0x30c07087310862 0x2b7c374856b0092 0x23442018874838b) (w 0x23542908491039a 0x8cc0d18199115a 0x15ac02480e1006a 0x1e52179cadf0dd2))) (q (q (w 0xa5221cc405080e 0x73405782f71aa2 0x10f41df81970f2a 0x8cc39e843903be) (w 0xc740be8bec815f 0x11c405784371806 0x373c179855f1472 0x1d0c00581df0eaa)) (q (w 0x8fc6b287670e7a 0xb2401a82330046 0x30c07087310862 0x2b7c374856b0092) (w 0xdac40e417d838a 0xa4402f8311063a 0x18dc1338a8f0526 0x17ec5fa88d10d2a)))) (q (q (q (w 0x23543078b810bf2 0x68c2ae88cd107a 0x10c416480c3006a 0x1ba42b584870e62) (w 0x70a0d1c17d038a 0x2bc6a883cb013a 0x77c0708233052e 0xc746e682d2815f)) (q (w 0x1d1c39d8787015e 0x942388d650ece 0x2e4c0d1855f1472 0x15ac02481c502fa) (w 0x1ba43988adf01c2 0xb2406180350466 0x22b429081cc815f 0x236a0bec19f0332))) (q (q (w 0x238441f88e313fe 0xe1c1c9883c8347 0x99c0d189db160a 0x134469e86930c4a) (w 0x1b0c3778d6d165e 0x121c37487350e2a 0x8cc3a388111002 0x2db20d1c55f08ce)) (q (w 0x68a0e1c48d0966 0xb2c167840902fa 0x93416182ad0556 0x2c3d787811b9e) (w 0x35943b3873d0e86 0x38409682330046 0x2b7c374856b0092 0x2e34302806282fb)))))) (q (q (q (q (q (w 0x9364de88c0838b 0x2b7c09687d90515 0x2502156c24d0b3a 0x2de45d888cd13ba) (w 0x16c439d815b0f0e 0x8cc12682ad021a 0x124070812d01ee 0x5f456f86e90ad6)) (q (w 0xab64088734849b 0x9342af80250e8e 0x1ba42b582330092 0x1e52165cadf01c2) (w 0x7040d383d30786 0x354413581dd019e 0x8cc39e82970522 0x1bc41e187148383))) (q (q (w 0xb0c1e981a285e7 0xbcc119873d0f2a 0x68c155831a8347 0x34f416581c105e6) (w 0x134427a84fb09fa 0x1d9c0058b2f1b9e 0x157c01281c31aca 0x4b4119817d049a)) (q (w 0x1ba42b5804901c2 0x16c4156417d95be 0x3841198d650e8e 0x2b7c374856b0092) (w 0x1c3413381c48347 0x740118b890526 0x2b7c09681a3021a 0x265c25b41a382fa)))) (q (q (q (w 0x238441f88db11ca 0x292426b88d08383 0xa2c5828467119a 0x137a0e2c4670382) (w 0x71424885fb1772 0x2c4088dcf0e6a 0x9423887470e86 0x180c0d1855f1472)) (q (w 0x15ac243804902fa 0x1ba456f812d01c2 0xb2406180350466 0x134465240af815e) (w 0xbd417b81cc8187 0xbc417781cc82fb 0xa420bec17d0522 0x68e1198a0d0636))) (q (q (w 0xbec17e81dd0399 0x283414a8afb1aa2 0x1e5426c817f1a7a 0x9ca0e2c2330e7a) (w 0x122424684df0f1e 0x158c27c8b2e849b 0xe8c3f6428b8ac2 0x170442b42ab8b22)) (q (w 0x329c41642ad911e 0xb2e4b98aa68593 0x9341a282b30f49 0x20ba126c4690ed2) (w 0x214458b88e70682 0x4b4119824d05e3 0x2584471424d8092 0x216447142f591d6))))) (q (q (q (q (w 0x216442642fb91d6 0xbac17d8a9110aa 0x1bb4379879505f7 0xd6c0ec873d0d92) (w 0x179c07b80e11ac2 0x93426e859f0ac2 0xa5414b823b047a 0x119c23684b30962)) (q (w 0x124513812d0466 0x253456f86e90ad6 0x159c2ed84af0b0a 0x2d44a4424d8e66) (w 0x2d643888e7127e 0x158c2ce800911ee 0x8cc399824d0abe 0x122456f8049144e))) (q (q (w 0xd82126c6e90ad6 0x1da41a287a50f5a 0x242b182fd8e22 0x12242cf85a511ee) (w 0xc7c37682fa8787 0x8f41ad81eb0d92 0x4b468187670476 0x1cec3cd878701ee)) (q (w 0x179c0ec823301c2 0x358423384b30962 0xf0c2b0855f0222 0x8cc126873305e2) (w 0x15ac0248a27025a 0x16144a68adf0dd2 0x1cbc2b385db095e 0x2cbc0d58d8a849b)))) (q (q (q (w 0x1b245d1823485e3 0x1eac1eb83a3162e 0xd8c3de87bb047a 0xc1a2847706c2) (w 0x1d4c5b988e685f7 0xd041a1826705da 0x9045b483630526 0xbec59781ab05e2)) (q (w 0x4b4119855d0e66 0x1ba42b58049144e 0x16942cf824d15be 0xa440be827285f7) (w 0x5f61a1835b0302 0x1fb41d583a70399 0x1faa0bec17d0d92 0xa5c139835b0566))) (q (q (w 0x5f40f58d51052a 0x1cf43b8800b0ece 0x8cc070873b0f0e 0x1d0c4a78521046a) (w 0x1ba42b5804901c2 0x2c2c169417d8466 0x1e1c39e834306b6 0x732159c2330e76)) (q (w 0x1fb41d583a70bca 0x8d43b382b30d92 0x5f411980e10e86 0x2d447b894f0a42) (w 0x158c08880090e66 0x8cc2ce859f05f6 0x1ba42b58049144e 0x213205ac24d15be))))))))) (q (q (q (q (q (q (q (q (w 0x236a0bec8e316ee 0xfc443241cd95ca 0x5f40e68ae515ae 0x20cc1c98d0e839b) (w 0x176c2b38bf110aa 0x1bb40e682b3825a 0x188411d835b0d92 0x7ac6a88295052e)) (q (w 0x289c11986e90ece 0x44407080f70092 0x34f423381d90e66 0x2cbc27a85e709a2) (w 0x1ba42b580490222 0x2b7c2b080e1049a 0x2bc05a855f0466 0xd0462442d3806a))) (q (q (w 0xc7c16182c706be 0x8ec149826705da 0x354415986f7039a 0x289c096876703d6) (w 0x1ccc119873d0f3a 0x13d42f382d303b2 0x3840888467165e 0x2d42b0855f01ee)) (q (w 0x1ba42b580490466 0xd4057824d15be 0x2ba05ac0af0e5e 0x87c43941cd8e66) (w 0x56c1cc84551596 0xc443d481ef175e 0x36e400e8023052e 0x2d4014855d006a)))) (q (q (q (w 0x16a42d3859d039a 0x13d42f341cd815e 0x70c3b38b2f03c2 0x12401280e10466) (w 0x157c2b580251b72 0x2bc01a86e915be 0x2d60e680b50052 0x2b8a0e6c90110b9)) (q (w 0x11cc1a287470ff2 0xd8c2d285a703df 0x90c11985610ac6 0x157455788ae849b) (w 0x8cc00487f90b4a 0x15ac56f8049049a 0x373468142b38dd2 0x276c6d742d3852e))) (q (q (w 0x224c48282c305a2 0x7ac2f38d170192 0x4b43b382d31aa2 0x1e1c3fc87c50486) (w 0x2411980490e76 0x93408880ff0466 0x1ba42b58adf0092 0xacc2af84711472)) (q (w 0x1cbc05a8035015e 0x1e1413940c9815e 0xbb40248b8b0fea 0x368c5c482930bf6) (w 0x36e400e8023048a 0x2bc01a85a50b52 0x2b7c0648029016a 0x69a0f5c6e90ad6))))) (q (q (q (q (w 0x1bcc0e2809d1b0e 0x3734476817f0d92 0x345c26f85370bf6 0x373c0f085e70a2e) (w 0x1f1400587430ece 0x8cc02487470faa 0x5fe1cc8baa813b 0x11c40578a390139)) (q (w 0x7ac2af84731b72 0xd4374856b016a 0x3240148adf01c2 0x16ca014c0af0e5e) (w 0x1d1c3ed82411062 0x4dc09c84df0f46 0x258449f8bf30bae 0x14cc6d4409d8b3a))) (q (q (w 0x26942f988331232 0x72466340af994e 0x85458c88d91066 0x2bc0ec82210456) (w 0x15a404e893b10aa 0x300a04ec59d0466 0x77c21e80b58686 0x16cc20183c71972)) (q (w 0x1f1c3d187db168e 0x16744b0893f17e6 0x69e24782fc8193 0x250c4ff81c59232) (w 0x3244a4893b10aa 0x2742b784870a3a 0x13e464882330dd2 0x2762b184670ac2)))) (q (q (q (w 0xa1a0f5c96117e5 0x1a541c4824580aa 0x1ca439586d70d3a 0x1dbc6d48832849b) (w 0x223c4a4803d016e 0x12bc6d584ba84e7 0x201c00d811b08ee 0x7540eb818504e6)) (q (w 0x1f2c21682090f6e 0x252442a888f10e6 0x159c096856903d6 0x176c27c859d0466) (w 0x9ce2ee85d10ba6 0x90417880b506c5 0x69c50980030002 0x15bc0f589490f8e))) (q (q (w 0x174c2e88a2704e6 0x324411986e9013a 0x158c2b084f90b3a 0xeec6cb8b1e813b) (w 0xb2205ac67b1352 0x21b425e822100e2 0x2584499884d170e 0x174c2eb80c909ee)) (q (w 0x16742ae858f03d6 0x1c72064c10f0466 0x17cc34e86a91432 0x21b438982211412) (w 0x69e3388933109a 0x9ce49b85c110e1 0xd7c3f0823b15c9 0x300c26f834308d2)))))) (q (q (q (q (q (w 0x4e421e87470e86 0x3fc08881bf0392 0x175c087827308ce 0x123c3b441c98baa) (w 0xeb44d742b388d2 0x2b9416e8b1b1412 0xb2633886f715ae 0x17540e482b30add)) (q (w 0x726087827301fe 0x1a4434e862310b1 0x14cc30d86bd0bf2 0xa4c25d83110476) (w 0x1d9c023803f052a 0x1b8437b82330ad2 0xd6c5be42d18cf6 0x164c39d86c90f0e))) (q (q (w 0x15bc1598d61091e 0xb243f081c905a2 0x4441198ad70776 0x9cc23386f701fe) (w 0x43c0d38961021e 0xacc5e289448393 0xb442b78adb090e 0x119c11982c9064e)) (q (w 0x174c2e78bf304e7 0x43c064855f0392 0x22064c0ff0222 0xacc26f856f0272) (w 0x32320e4c0ff08d2 0x17540e442d18b06 0x9340eb41c98bae 0x2b9a126c141085a)))) (q (q (q (w 0x329c2f988330a66 0x223c0e4855f0b3a 0x8841688919049a 0xb4e08788731292) (w 0x215416987331275 0x27411986e90192 0x30a04ec0350052 0xf1c3fb85d10fba)) (q (w 0xd945e38679170a 0x15844318c9116ca 0x17040ac40c98486 0xbc65c0888682b3) (w 0x56417dc21510ad 0x56619382f105a2 0x15bc17ec04316f5 0x175426f80090272))) (q (q (w 0x5640ae431f8bae 0x8cc2358471063e 0x2e4c4c9810f0486 0x2e3c44543a38486) (w 0x1cf41368b81074f 0x2e4c4c984711ace 0x1ba41d185d30486 0xe8e07f81110466)) (q (w 0x15bc1d5c03f0525 0x18bc318848704ce 0x1a5439486530da6 0x359c39e826d128e) (w 0x180c37484711646 0x2e121e1c93b1726 0x22bc4628bc7078a 0x223c21683c30abe))))) (q (q (q (q (w 0x24ec2e985d10b9e 0x1ba41d1885505a6 0x32407f81110486 0x32601a82330052) (w 0xbf42b780470755 0x276064809c85fb 0x5f4499822d11c5 0x2ba064c0b5109a)) (q (w 0x24ec11682d1038a 0x3244a488eb10aa 0x932057c4670466 0x23ac42a888f0426) (w 0x13e405785d303d6 0x15842b18c910b3a 0x32663c8ba0815f 0x2f2438982c90fc1))) (q (q (w 0x1fbc11980c90392 0x24ea0bec467021e 0x5f40e2c85505a6 0x25840d3417d8466) (w 0x157c2ce81c5034f 0x5f6087823302fa 0x2fcc2ce82730abd 0x87c12641c583d6)) (q (w 0x23ac42a8873111e 0x5f42e985cf038a 0x2bc087811101fe 0xd8c5e381ee815f) (w 0x5f612185610ac6 0x24ec12685d3111d 0x215443982d3043e 0x5f408783a311d6)))) (q (q (q (w 0x274057824305fa 0xd411986e90052 0xc60188484813b 0x21ca057cc7911c5) (w 0x19c447588550ca2 0x71603384ba82fb 0x7be11e83cd06c9 0x13fc139c3450e8d)) (q (w 0x158c431836308e6 0x15ba169c2430ac2 0x14741d1c5d70ece 0xd8c1698473068a) (w 0xb4e12182330ac6 0x137a1d5c3430345 0x1d1c3f787690746 0x8cc3748345165e))) (q (q (w 0x1f8c09b85d88747 0xf0e26f87a10e8e 0x11dc314828d0975 0xbfa11cc7bd0472) (w 0x18a2146c28f051a 0x11dc3da830704d6 0x1e64205828d0976 0x148c2eb82390f62)) (q (w 0x15bc1e185190a4a 0xf04385862d0d92 0x2c5c1b18361047a 0x169c58886e90746) (w 0x32442b085ad0e62 0x14e211cc2330ac6 0x9a425d8295062a 0x26b424780670fa6))))))) (q (q (q (q (q (q (w 0x2382134ca130f42 0x299c4f08aa7105e 0x11dc3db8b0b1486 0xfc02384bb052a) (w 0x14642eb856f025a 0xd0c3f782690a3a 0xbf411e82330682 0x1eec11a428d8dd2)) (q (w 0x11c25d862908ee 0x15bc28c8523007e 0x1c2c31682690d92 0xa3458b83610782) (w 0x1ba411c82fd047a 0x1cc42d3859d1622 0x158c64885610b5a 0x1d4c09142398466))) (q (q (w 0xd0c1e782ed0fde 0xd9414982970d8e 0x4120801f06c6 0x32442d687310472) (w 0x8cc37485610ac6 0x2df42b741239622 0x13ec18f8b2f0ece 0x1b142ae87150cc6)) (q (w 0xbf439d878706b2 0x8cc07f811106b6 0x2fdc3b387008473 0x44417e873d063e) (w 0x9062d6823301fe 0x157c12087310fdd 0x2c44374835b0472 0x164c36442398246)))) (q (q (q (w 0x1d9c2b782b31ac2 0x3fc08882330392 0x27841684269962e 0x20fc42f88e111b6) (w 0x17fc34a8d6e851b 0x1bb4552828c851f 0xd741acc71505db 0xbdc0df80ce8747)) (q (w 0x125c14880750ade 0x1e5c0d1831b1a06 0xe8c1af83c1079e 0x1d2c3a186e90bb2) (w 0x8cc39d87870e6e 0x13d427d84fd0e5e 0x9a423b84d109a6 0x1ef43e287e90e62))) (q (q (w 0x44458882330012 0x1ba411c8b1701fe 0x6ea03ac1230aba 0x1b4432687290836) (w 0x19cc30d86170d96 0x164c36487150bf2 0x30420d1c6e90baa 0x44450987a10392)) (q (w 0xc1c17686c88377 0x12ec31484770f6a 0x148c2b7803f008e 0x8cc0dd851d0a32) (w 0xd620ddcb170222 0x68c0dd846909f6 0x8ec2338b110c9e 0x1d417e835d0e62))))) (q (q (q (q (w 0x48c37482390aba 0x1cbc01a8029013a 0x4ec2b74075813a 0x1dac28e85d70347) (w 0x8cc004800b09be 0x12e2005c0ff0222 0x72a0ddc48f00ce 0x60418a82ef040e)) (q (w 0x8dc36486f1135a 0x12c2498045052a 0x1dcc09c856f0086 0x2c5c11984df0ef2) (w 0x2fdc3d087e30bb2 0x169c3748b170466 0x24d20c0c5ad0b1e 0x1a54065884f0596))) (q (q (w 0x1ddc39580a10406 0xa3411b841b0eaa 0x18a42ce87050d92 0x175c2b7803f008e) (w 0x147428c85250a46 0x2c0dd87310302 0x163c2d68241047a 0x2c5c03a855f0b4e)) (q (w 0x48c08880ff0472 0x2c4401480350dd2 0x19d41d54075813a 0x34f42fd88930d92) (w 0x28e426c85930ade 0xc7c120800b0ece 0xbf4169811101fe 0x1d412184e71726)))) (q (q (q (w 0xa401a82330dd2 0x12cc5d64075813a 0x39c04ec56f15b6 0x1762091c4770e8e) (w 0x225c1c2418183be 0x8e6460883f071e 0x8e40ad839315a5 0x9065c8884a8473)) (q (w 0x16cc0d281810471 0x1e8c3ed87a10fc6 0x177c14982670466 0x843c983a90742) (w 0x6c0018027003e 0x1e043c687b50246 0x1ba43e3879f09be 0x13e464883410466))) (q (q (w 0x340a091c5610ac6 0x1dac013801f0f16 0x188c073813b0ece 0x147429185d70ade) (w 0x1b1c11986e90246 0x1e041ec40e78ac6 0x147428c81c48247 0x48c3dd87c708ee)) (q (w 0x39c003800105fa 0x15842b18c9109f2 0x203a073c2330dd2 0x25ec466413b828a) (w 0x24ea0c0c93b11c2 0x17442eb81c585e2 0xa401a80e684d3 0x178c4a440e780ea)))))) (q (q (q (q (q (w 0x39c03a88d30523 0x5ec09b80e881cf 0x300c54a8bd481d3 0xa4c14b826b0632) (w 0x9c00f80211a06 0x17640ef80e90e8e 0x137c384878d0fc6 0x5ee27c87c70f42)) (q (w 0x5ec2eb81eb17dd 0x1d401a859d0466 0x324437480e7162e 0x5ee2b085630052) (w 0xabc23b87bb0f01 0x15bc01f80470976 0x9ae000851d0a32 0x19c15780470add))) (q (q (w 0x1f1c5098781091e 0x2302169c00104d6 0xbde1a582ed98f2 0x8e417b834b11a9) (w 0x9c00f829304ce 0x176407487470036 0x137c38487e30466 0x13e4169817b0f42)) (q (w 0x2c5c2b18c910ac2 0x8cc014807501ce 0x2fba00dc6e9006a 0x6c2eb88211782) (w 0x167427c82d302f6 0x2c5c2b085631922 0xa401a82330dd2 0x158200dc0e700ea)))) (q (q (q (w 0x6e014801b0bbe 0x4f4073c145100d 0xd2c5788a5f15fe 0x21544a189770dca) (w 0x1162074c67111aa 0x1ea42db85bd17ea 0x354a0bdc671119a 0x8e62ea85d705a6)) (q (w 0x3843c0878d0139 0x2cac1698a13013b 0x17542eb80250472 0x3dc2f180e88473) (w 0xbde07b80e902f6 0x8cc3b381c30add 0xd1c42541c3804a 0x1f1c04e81c2862b))) (q (q (w 0x8cc012846905a6 0x27601282331426 0x29c65b823b05f9 0x2c5c49f838f01ca) (w 0x3dc11982b510a2 0xad63698612814f 0xbda169c0fd1159 0xbde00d8075006a)) (q (w 0xc662e98b8110f1 0xc6e41f8b1d10f5 0x3dc18c87331762 0xbdc2e98bef0ba6) (w 0x1d401480350036 0xbde32686128037 0xc6601282b31a79 0xe641168aa3089d))))) (q (q (q (q (w 0x17fc17b431f8ce2 0xd1e338841485ef 0x2562160c6710581 0x19c43e843598ce2) (w 0xd7e338874886bb 0x28621d0c6711481 0x19c41f043a38ce2 0xeae3388a588753)) (q (w 0x28ca1e0c67107b9 0x19c455c43c38ce2 0xf3e3388abe879b 0x22521e9c67112fd) (w 0x19c44e743d98ce2 0xf86338841287bb 0x283a204c671161d 0x19c4590440b8ce2))) (q (q (w 0x10563388b068827 0x241a21bc67115fd 0x19c44ad44598ce2 0x463388010890b) (w 0x5a00ac6710029 0x19c460740178ce2 0x12e63388c088963 0x301a26ac6711135)) (q (w 0x19c455144d78ce2 0x13763388c1689b3 0x306227fc67114f1 0x19c462545378ce2) (w 0x15a63388b3c8a73 0x2d422cac6711575 0x19c464145cf8ce2 0x17763388c988ba3)))) (q (q (q (w 0x19422f2c671146d 0x19c467c46058ce2 0x188633889a08c1f 0x2732328c6711965) (w 0x19c455846758ce2 0x1a4e3388d6a8cf3 0x2a0a361c67114a9 0x19c451046c58ce2)) (q (w 0xa24381801a8ce3 0x1c0c4bd8be68ddf 0xe6410984fe8de3 0x235442a88eb111e) (w 0x1bbc00280750e5e 0x1bce14480290ba6 0x1e42382c13d0275 0x1b24089867705e6))) (q (q (w 0xb1418387650ff2 0x1dec3c087830efe 0x15bc02382af052a 0xbf4003848f00ce) (w 0xc1c09186c880cf 0x19c23b87b50f76 0x19e17e8007004a 0x19c33485930139)) (q (w 0xa400286e904d6 0x1574144801b00ea 0x1b24259868680cf 0x70c07080e50ade) (w 0xa2403a80050dd2 0xc1c3644123804a 0x325423b80e50f6a 0x1ba404e85930246)))))))) (q (q (q (q (w 0x1411980750052 0x19c01282890036 0x8cc0708766813b 0x29e05388d28247) (w 0x19c04e81230e01 0x1d401280a70052 0x19e3748289000a 0x15bc023803f055d)) (q (w 0xbf467e8db7013b 0x48c24b856e8387 0x1f943be87c30386 0x134c23485d90fc6) (w 0x14374806709a2 0x9414480750052 0x65c0ce81ca80cf 0x6761d58b6a832f))) (q (q (w 0x20f44ee82d1118d 0x7040ce81c3919a 0x44c179874105d6 0x1dec3c082c50eca) (w 0x10c02582af052a 0x4e411d856f090e 0x12e07b800705fa 0xbcc6a88b0b019d)) (q (w 0x71c6b284db0e7a 0x33e11980e1037e 0x70436486ed1549 0x125c07287bf087e) (w 0x33c2b784870632 0x11a427d84fd0096 0x175c2ea823909ea 0x157401280a700ce)))) (w 0xa411986e908ce 0x1403a86f30036 0x4b8512 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,6198574430962116272153),(4,15089819494550180372486),(5,160630891384678872741281714289239547617286),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(13,50779459684774047973548073),(20,6198574434810541547561),(24,98967322140813),(26,756661917842055193),(28,604186074354943536044875022504),(37,2109623168774143548345054157676565),(43,1035941177416278159),(49,5608368697541545656344),(58,6198574430962116370473),(63,138549740183592),(68,454899300049461268),(78,48519215428004414784997195773701578756),(83,19608283413176854380883657951092580356),(87,139103522553920),(90,9335083946571133788180),(94,4612176961917619044372),(97,12839492374438441771036),(100,16979066910),(105,138550545489972),(115,9297848146915528573052),(116,9297825614070897082392),(124,106115624312989),(128,14942159953224739758086),(131,238708374114467845),(145,1106912743459423043588),(146,98966516727957),(148,98966516703367),(149,127007351972033),(157,8264830478787793682528),(172,9334741604821411020828),(173,869278299288141848),(174,139098421706776),(189,9334863217406392401972),(190,1134975280113483800),(191,58337349301477045922070652),(192,8265132205116064530484),(197,1126020867819806867),(203,18740600846431277616898062),(205,310374907631885341806146844309800585175109),(206,869294245563105428),(208,9334737096270760042515),(209,688330328364398801698229993478),(211,9335043348197078695960),(213,247610980067397176060280905734),(214,12953313437),(216,8301958157414907936913),(221,3837314620635906121735),(222,1382806833200303608436959859097664609058979844),(224,490283500006180849937463902232),(225,6641260251686380142616),(226,123153624596510),(228,160630891384671444496140338824457916506133),(230,702644009537273884),(233,262472608284899506942170570772),(245,139102985682974),(247,238715522013962260),(251,711654512695975969),(264,55616823417926319323906193),(267,869299194304913553),(281,548888),(282,222108194734179),(283,218259904036963),(284,10779756656385013060880726169407038982104417558549),(288,8117531250723591553048),(290,1035923583082487951),(293,14905203422929881440260),(294,92369715454105),(306,8412530502476195242009),(308,1008874492627968079),(310,463926292795170823),(311,727944410248868925175312482310),(312,1324114368224616454),(313,15089733919010300411908),(325,247613700187371261035693522948),(326,7083982109455409184792),(327,15504023718),(328,12147720299),(332,139104597156028),(336,2072639),(341,1837536825943236669),(342,8302030215556687446044),(344,9002961468658854166676),(345,2150158273491421285300415744196626),(346,9261364533069216522436),(347,58034084720783679491047452),(350,8781695134059420057773),(352,12483674284),(356,139103590490308),(357,557139515719632244285479567376),(360,123708548317337),(361,262471398990104467994314973190),(365,1067459227310989472),(374,139100301033524),(376,139103254085662),(378,990897479460094016),(379,1099008066954502340),(380,127008962560169),(381,8301759998481479745564),(382,4353900023588208279559),(393,555361594152593699966346006912925086269446),(394,1008905828776001560),(397,864790638552662040),(399,8301904131263621701780),(403,139101643276318),(409,125359158239364),(419,12953575596),(420,76472970796820940098805928),(423,66498004443764564337590336),(428,1139540462862049430),(430,1040435979876663446),(431,9002839869818171211924),(437,8301827550826086908040),(438,846777897163456660),(443,828761848849604741),(463,68723436593188),(464,9298230997419579277484),(465,139100905914525),(466,99517346291862),(467,139098824949790),(468,103915996954781),(469,106115557138606),(472,9003029036947452944562),(474,70124486754712069675851909),(475,1532059),(480,106115557081245),(481,9298230997419579539660),(486,869295894964732061),(487,869298094524858527),(489,15503556767),(490,71939609554648582168281236),(492,12953493664),(494,105015844151461),(496,8301904129064263057567),(507,1098984424098472084),(511,9261130317297867784340),(512,1135011022027219100),(516,139101174472878),(517,139100905971886),(518,4501537034271128436773),(519,869283249305419806),(521,11678351519),(522,139100905996469),(526,4353927054535982620742),(531,9224218816401206665373),(539,101167217868950),(540,14610298723676822274079),(541,2393586806745581217320862983831572),(555,80273342496835),(556,101167016542358),(558,1837536825003573292),(559,108311694327940),(560,109411205955716),(561,116008275722372),(562,124804368744580),(567,3837377671030823256069),(570,8560302678878136615108),(576,112163609419908),(577,125357748953220),(578,127005942423688),(586,9003029036946714640556),(589,1044962122311262409),(596,963883583378350214),(597,1035941177416278150),(598,1035945575865442438),(600,16980025503),(603,8523409190730717511876),(604,15973490865),(618,1139548157161939118),(619,1581228),(620,7121303501147932459156),(622,12953534641),(623,15053020595190753755202),(625,112709740839044),(627,68726255427661),(628,113809252466820),(630,1135034664748851407),(631,120406322233476),(632,5704802357),(639,106115221594272),(640,97867676246166),(642,1067476821242126496),(650,563014831184781362),(653,4353900032388126875727),(667,139101174489269),(668,15503728817),(685,119861130453138),(692,139101174431904),(694,105565196886068),(710,1139536613766406320),(714,106115221422237),(725,85770296369245),(730,104465551245351),(740,138553499295900),(742,15453999626671632325746908029262159878),(743,8043748802220925706372),(744,12349489324),(750,58337607600939420448153748),(752,98960409002014),(753,2072757),(754,106115221414045),(759,9335047902374241239068),(766,1139510222869659781),(768,15436906723),(770,12953297049),(774,2072748),(775,9335178535359059845294),(779,1062977070777794724),(782,68916889154720540321357977),(784,106115355779241),(789,4624934138867132626823659052572820),(790,88307766484499091747556802999163037519403029820047364),(793,1044962122311188615),(804,3726625152843020312601),(807,1026875694917058584),(808,1013429776953188487),(821,139104127295679),(822,8523413684433733386406),(823,8560262142083443769477),(824,855785095814258838),(826,981897982156251301),(828,8301904129064263073949),(838,1098981675319500948),(839,1135037413527748780),(841,16779165868),(847,1062977069301235887),(851,72241914774010535626440844),(853,56631627399206),(861,60480052568102),(865,1040433780048076967),(866,139101174481085),(887,9334520930639700205609),(888,1139531664151019548),(889,31435761095692098768207913),(890,815235105504624664),(898,1008890439305035872),(899,56631627014151),(900,2515281263158786803703400460992540),(910,139104060407996),(911,125906229469332),(912,382838957635182617),(924,53332018438164),(925,1769950938648330244),(926,1787965337157812228),(927,869298094524981415),(928,1751958533056086060),(929,1823994134176776196),(930,3318039),(931,1842008532686258180),(935,3252489),(936,139100368904345),(939,3285261),(942,3350799),(944,3252501),(950,833250047998459944),(954,815249400230256790),(956,3350817),(959,3285285),(962,3186983),(964,3252519),(971,1819512527466643500),(975,14352044320389790793794),(976,14499618272979467206722),(979,869295895098876039),(980,990890882390327348),(981,3350845),(985,106115019554903),(992,3252551),(996,1139514621720789020),(997,14610298737421724516418),(998,1031425481885720733),(999,139103590383803),(1004,66498041211150269298409500),(1008,9335047906772287815708),(1011,80273342496875),(1015,58828167282712),(1016,756685010740740136),(1017,1026900988382969956),(1021,4624934137959958426033207128588312),(1022,123709554892945),(1023,900800198816596040),(1025,80273342496852),(1026,864771401797632064),(1027,1134987379439861884),(1028,963850593599782998),(1029,1035908187637710950),(1030,684627416702812184),(1031,1008886589873487968),(1036,9335097462319832539309),(1040,98964368424990),(1041,657604719426961424),(1047,106114818711702),(1048,292763115253374996),(1052,1031448023216103557),(1056,8117436686676624883865),(1057,810728206269186100),(1065,5756073284763294662684),(1073,3984965149811403989012),(1082,16980435134),(1087,711649014467035166),(1096,761196308224704647),(1097,59380540940324),(1099,864775251229179968),(1100,76472970796818191319736488),(1102,869295895099048086),(1103,139102986404013),(1104,5704917069),(1105,127006546526383),(1106,70126110225834137407889544),(1107,126459138875433),(1140,130305551278212),(1143,2150098844208105591415719610859524),(1145,2150098844208105591415721020260358),(1149,1044962122311188649),(1150,3726535066004918345748),(1151,626466878999079603339101806748),(1153,1071984270032773325),(1157,46733808017437),(1170,119860593524820),(1175,981902380337037398),(1180,1008926177124515936),(1189,869298644079460476),(1190,56631157776457),(1192,104465954152598),(1193,6936804533563372576901),(1194,6383316631413488566420),(1195,9002880402216092672153),(1198,1949907),(1199,4462669916623847844076646281920645),(1200,16980418780),(1201,56826191963905616159858828),(1202,1013428127551529110),(1203,270245118056046617),(1204,1067452076055625780),(1205,130300450209876),(1206,9297884160865784561694),(1207,833265447134036008),(1208,139104597278908),(1209,869283249036984350),(1210,123709823844553),(1211,1135008823070654488),(1212,8302025724054104080400),(1214,139102986346669),(1216,977365238222061640),(1217,16778797215),(1218,869281597823434782),(1219,101166211129494),(1220,101167016435862),(1221,8597047484457519939624),(1222,9335151507164830122180),(1223,101715093749800),(1224,101709120864280),(1226,833265441161150488),(1227,8006751703237483102272),(1228,8006598580850152505374),(1229,139104597409980),(1230,118210990121095),(1231,1026943867390058592),(1233,869298094524932256),(1234,1013430875927609497),(1235,8006589573650897764380),(1236,139103590645948),(1237,139104663273524),(1238,262470492037476332793191841836),(1240,1071984270167023791),(1241,869299194305118377),(1242,968384434159108228),(1243,6936804533563641110676),(1244,129757942775983),(1245,1139538264442929327),(1247,869295894964723865),(1248,855785095612776583),(1249,99516943638678),(1250,8302007721203017785480),(1251,1139548159443640477),(1252,101715093651496),(1253,833251703238492188),(1256,101715094102056),(1257,139101979771037),(1258,139102986346653),(1259,1139511872942481556),(1260,855785096015585430),(1261,1564844),(1262,6641553030194527731764),(1263,7895931627206777421888),(1264,725165861937872960),(1265,725165861937872926),(1266,139102986403949),(1267,139102985756733),(1268,1139534415481462938),(1269,1139534415280079053),(1270,123709823361169),(1271,1071984268623323333),(1272,139104060407987),(1273,8560118007651766665352),(1274,8560158544446727987336),(1275,869299194036560032),(1276,1139538263033618601),(1277,8560158546095726968968),(1278,7416460413525734768776),(1280,454896551270359060),(1281,65289410679057909577621637),(1282,9003029041897000100018),(1283,711652310518341665),(1284,2072814),(1285,160630891546948053997577512417430362701828),(1288,15973466291),(1289,2150183033198643116711202311913476),(1290,9002839869819446263869),(1291,62871706505693199774892168),(1293,1126034062429536443),(1294,73753182904656193364131925),(1295,3837377660034230853670),(1297,9335151503865624019122),(1298,50583239565341),(1299,53332018634781),(1300,3726625148993387438100),(1301,68009493773195773224362132),(1302,8412616123095850721344),(1303,4058752127208035762214),(1304,130857454665901),(1306,16845750444),(1308,55531511914569),(1309,810733700538114069),(1310,8412616103304641421340),(1311,869298093920936096),(1314,7010605009111549714582),(1315,184665178586136593),(1316,8412616116498780954676),(1317,83015275585556),(1318,70125593649444429728252040),(1319,591805464962424588981524570308),(1320,81919790981188),(1321,1098981675319500964),(1323,126457260343401),(1325,7084401004151520624668),(1326,990912328638914717),(1327,9002839869819446468756),(1328,382835108740366361),(1329,104466155503782),(1330,864776896871931929),(1332,9297861642867714990100),(1333,16443621569),(1334,554661821920362761248994148500),(1335,463926291520200745),(1336,16980492478),(1337,328780366661976069),(1338,16779165855),(1339,62870636653085369849487502),(1341,9999974485),(1342,8412616123096320614464),(1343,53199193175658590463164552),(1344,113260906021007),(1346,83021047455814),(1347,6641386360721478197271),(1348,5111771392894879038909064716451988),(1349,8486403092793753395252),(1350,130857454641328),(1351,113260906135695),(1353,68725181227028),(1355,963857191877664901),(1356,123708816752797),(1357,76468284715774289694335017),(1358,120411020517574),(1359,118761685827731),(1360,55531042054164),(1362,2048193),(1364,711616575517696023),(1365,8412616123095850680340),(1366,58035228545009892223819799),(1369,109413756452999),(1370,127005942497455),(1371,6161744005855139651682),(1374,56630687875094),(1376,8412525992278625779732),(1377,123709555335328),(1378,1013430327178428573),(1379,69520245219349387025907865),(1380,1139510222869700741),(1382,68725986992148),(1383,16443564239),(1384,711647912471830561),(1385,106115221569702),(1386,126457259827241),(1387,139105000005820),(1388,68010010282024888819695752),(1389,56630687899670),(1390,896273505820680200),(1391,6308945942),(1392,604184865318294815096062640276),(1395,3837283095438514528273),(1396,869295895300382880),(1397,1040432680938946695),(1398,9261364533069014925476),(1399,7010550965916021211281),(1401,131403989008559),(1402,139100570402991),(1403,101167217893526),(1404,130618134431408136),(1405,4353927054535982620710),(1406,869295894897623190),(1408,454892702778163205),(1409,463926292795432998),(1410,12953493654),(1412,130854635815084),(1414,6494006103054195196039),(1416,68725181423645),(1417,129757943226544),(1418,1071984270167023814),(1419,7919722546),(1421,1556652),(1422,12148007065),(1425,9298185943824139460677),(1426,125355601207437),(1427,1013428127148458119),(1428,129757875667113),(1429,122407650373614628820762655),(1430,73751264213560905203613829),(1432,125357748199508),(1433,123709823844559),(1434,1135032463845720169),(1435,15503999145),(1436,3837138962656105013265),(1437,454896551270432809),(1439,9002857885867424759941),(1440,4624934140076169162931527503552660),(1441,3726656680789190877209),(1442,436895895045480456),(1443,2072766),(1444,9335178535360132718612),(1445,125359158239381),(1446,65289410611503914898604180),(1447,50583239368729),(1451,1098984424568430756),(1452,1139544860908814523),(1454,139101979844796),(1455,981897982156210240),(1456,3837377677628564643848),(1457,463918595274121235),(1459,14831755284),(1466,968379483134885918),(1467,139101174235289),(1471,1139544859096899772),(1472,2072735),(1473,869298093987979421),(1474,37480722203628425615786028),(1476,3984965149810598518789),(1478,7084108205846123741208),(1479,2072807),(1480,1013430876800024728),(1482,1139542110049312935),(1483,1581237),(1484,1135025313731870844),(1485,7084364959959796064320),(1486,139104597016749),(1487,4353900032388126400519),(1488,139101106339870),(1490,4353900032388327940143),(1491,127558852845766),(1492,486445941273698340),(1495,869298644079050780),(1496,139101174407316),(1497,106115490054320),(1498,16912228436),(1499,127558852673712),(1501,486445941273698372),(1503,106115221495968),(1505,2072751),(1506,15504023750),(1509,468429893161099341),(1510,1892542),(1511,7121298999746992775313),(1512,127008761372873),(1513,35667370430758769427931209),(1515,3837283095438648746009),(1516,35667370430758769629257801),(1517,328785314934104084),(1518,3837359656632179695633),(1519,16980492460),(1520,1026940575633997924),(1521,1139544861311647922),(1522,127558852591782),(1524,65893578449967793822720146),(1525,12885696596),(1527,1134975279308193816),(1528,16913006689),(1529,139103522553886),(1530,2072783),(1531,119688268305299409180672066),(1534,968389381894693031),(1535,15503909065),(1536,1949923),(1537,14905446628855839596585),(1538,127558852821167),(1541,54429382639636),(1542,8560118005452407775367),(1545,11745460383),(1546,118209849499807),(1549,9261364504478491115668),(1550,15503704239),(1551,118211593429015),(1552,869298094524858513),(1553,40546078726349731936860903593536077972),(1554,7674633752568625479820),(1555,70125667467949770584162437),(1556,70126110225837986101665990),(1557,118761685852295),(1558,8560118009301034016903),(1559,16778772655),(1560,68725181227033),(1561,1040432680939102358),(1562,896273505820680260),(1563,262472306053458110236139733022),(1564,127558852845743),(1565,981897982155882520),(1566,855785096216961193),(1567,454914145603756037),(1568,981886983952621719),(1569,1013428677307343008),(1570,65289410719601851297374341),(1571,139105000005852),(1574,3837377677628094857224),(1576,1044961021591658672),(1579,7969822200040766210183),(1580,1067410293070250052),(1581,118761685926041),(1582,65288783476248604302254213),(1584,120410953269398),(1586,855782345155928198),(1587,10134208599),(1588,106115221569686),(1589,58337681387912967379746973),(1590,14831755332),(1591,9003056068993060610221),(1592,9003074085041173471396),(1594,1892511),(1595,57430765635211376213024841),(1596,2072769),(1598,69520355926838725850808488),(1599,50583239565337),(1602,1035925232349929606),(1603,1062977070509400240),(1604,8449437547608159789189),(1605,454914145604149268),(1607,123709488177312),(1609,46733808017433),(1611,869298094323605664),(1614,238708374383042582),(1615,98410317651988),(1616,1556655),(1617,123709823836361),(1619,123709823385745),(1622,1728702),(1623,2048231),(1624,5839020054),(1626,1695934),(1628,382841706011574301),(1630,9334921797191528063129),(1631,869295894494961817),(1632,64987179224159199817810068),(1633,8449478083853298245780),(1634,163423802254450952530827460612),(1636,65289410679062857581273238),(1637,139103590424749),(1638,8818075149170713051206),(1639,1013430876397641885),(1640,118761685926023),(1641,972895730904801415),(1642,328780366661992465),(1644,138003206561927),(1646,8449478080004202143892),(1647,184665178586120209),(1648,1071986467646464175),(1650,68009493773195773224362134),(1652,120960977617050),(1654,120411020517511),(1655,127557242003632),(1658,70124486732196270763475077),(1659,1049465172316979241),(1661,8486475169637500305608),(1663,68725986992196),(1664,120411020517526),(1665,88859885123832280323784710),(1666,118761685434515),(1667,238707824627228694),(1669,8560302678878136598664),(1670,51682885230617),(1672,7969898764533436194951),(1673,5839044630),(1674,123709488152729),(1676,168799662255901385314287837108813141786644),(1677,72240106916522971331068040),(1679,201218077605927),(1680,12349333654),(1681,1035951066376331360),(1682,57128534157826009028919432),(1683,869295895099072681),(1685,972895731106496665),(1686,869287647956426902),(1688,3837377684775725768740),(1689,127006546477225),(1691,118761685328007),(1693,292749920375586836),(1695,64683767101067584267813015),(1697,9335178535359664062637),(1698,391848903789715464),(1699,1135008822265348120),(1700,262463237744553761983627837444),(1702,8412679160296561352741),(1703,9298059812248247607377),(1706,14497276051),(1707,702607724915138581),(1708,85765463941141),(1709,8744747577974843482260),(1710,99517547618454),(1711,7969961801733610045575),(1713,391848903789715476),(1716,1031423832416788613),(1720,2150187984958800258232302042628102),(1721,968375086901149849),(1722,1008926177124515965),(1723,65894464024312463240667261),(1724,139625333820366856),(1725,382835107062530056),(1726,108308070047764),(1727,8486358059002610696360),(1728,10134151238),(1729,1139510222534156436),(1730,104465954152614),(1732,2150190453584401461496005454520324),(1734,1949759),(1735,968378385838686361),(1736,3837251556495415607321),(1738,19608222563471558257265569583452962820),(1740,454910296507981849),(1741,91816603738213),(1745,3837377684775725506565),(1747,104465752727702),(1750,4353900032388126728239),(1752,2150158270771006118241827769647143),(1755,807168341448865030987638505513),(1759,1012670619247540825065447899140),(1761,69520245147285744533102742),(1762,69521536464407450164109462),(1765,6567788573550717419548),(1769,531478638341349426),(1773,8302030241949530955840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1968572 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e7c3bf851d0139 0x44c053875f0ec6 0x19e11980070002 0x48c2b7851d186d) (w 0x14740d1409d8466 0x1e1c3c687a10e8a 0xc00e80231a06 0xe0338233013a)) (q (w 0xe64372814106bd 0x234c49f888d11ce 0xe07b800310a2 0xe3c15b8c89112d) (w 0x27641f885f0696 0x29e41e89dd12f1 0x8cc66280e50a29 0x740118d02819f))) (q (q (w 0x2fdc3c48237019e 0x19c00185d70fde 0x157c2d8858f0b5a 0x1d4374801b0096) (w 0xa2401480050466 0xc141d540038de6 0xe64116831f08a6 0xd043728a148097)) (q (w 0x24fc47387150732 0x19a442888d3162e 0x255c43840678cc6 0x33e1a086e50b62) (w 0x20da04ec09d11c5 0x3964b9884b0436 0x140d1cb970635 0x277412641bf8512)))) (q (q (q (w 0x140df883d10f2 0x6fe379828900ea 0x35a454488970705 0x238c1a5838f0dca) (w 0x11a40e18b97107e 0x1d437481bf0472 0xa2401480050466 0x65437980f70dde)) (q (w 0x21aa0dfc5b10abe 0x21aa0e1c21f045a 0x12c39541c787ee 0x8de0e1804b89b2) (w 0x71c11b83f71069 0x193c04e86e50716 0x114c36b8ac6838f 0x27741c9841b154a))) (q (q (w 0x6fc0e3883d1182 0x3dc1448075000a 0xe37980030c3e 0x5bc4cb812d15b5) (w 0x33c03341bf82f2 0x234c58b893f11ce 0x14374800310a2 0x6c07b828900ea)) (q (w 0x2a4c04e40038512 0x1d44608003000a 0x19e37788eb0512 0x214a04ec3151199) (w 0x1f6408e811f022e 0xd2c3e685d0819f 0xe2c0e380cf106a 0x181442e40cf8c9e))))) (q (q (q (q (w 0x2a4c2ce80cf107a 0xa2403a80050ac2 0xe0018acd00ce 0x6a033c0111085) (w 0x215a001c2890006 0x1cc400140cf963a 0x36da001c2890036 0x4e40cb856f05de)) (q (w 0x1f0439e80b104da 0x1ba43e58c37135a 0x23345cb88e08037 0x29244ee82d08163) (w 0x2e5c0e04197907a 0x9b409c856f090e 0x1ba43e58c370e7a 0x119c51c84e70466))) (q (q (w 0x180c058855f032e 0x1403a80290006 0x17540d141c18512 0x65c08680fd0382) (w 0x180c39780b10abe 0x1403a80290006 0xc4422941a38512 0x106c072838b052a)) (q (w 0xc6c0918047007e 0x68c28e85d70ade 0x1cbc058855f032e 0x1d400286e9021a) (w 0xc30182890052 0x48e20d872a808f 0x2e5c0cb41a38d2a 0x28e42af81c1851a)))) (q (q (q (w 0x14023872f0162 0xc301828900ea 0x187443540478ac2 0x71e42588cd11c2) (w 0x2ce10380b30395 0x8c6d185fb1a05 0x760898001003a 0x239452d869507a9)) (q (w 0x36340594023833a 0x29c01182eb0d3a 0x5ac4f081cc8047 0x14cc2f685f30b12) (w 0x1de4257802315ce 0xc4c6b88c370eba 0x38c2b784870a3a 0x1ba42b3800701c2))) (q (q (w 0x16b4014858f0466 0x8ec30585fb01ee 0x71c2ae870d0c22 0x11c2ce85a70b62) (w 0x1403a80030c06 0x32c16540078512 0x3942b78b91007e 0x14942eb80a10406)) (q (w 0x1ddc146851d0a32 0x1d840dd879f0eae 0x44c662875f0ec6 0x2e24308823f000e) (w 0x1ba42b3855d0e1a 0x16b4014858f0466 0x16742d385b1038e 0x1d40018603008e)))))) (q (q (q (q (q (w 0x71a003c289000a 0x1c2b1846b0382 0x11c2ce85a70b62 0xa2400280750c06) (w 0x2e5c47340078006 0xa2403a800711a6 0x8e5798692800f 0xdb436583f30752)) (q (w 0xd2c1c7811d06e6 0x11e42588cd10d6 0x763b087890039 0xbb2003c731000d) (w 0x3f45c6817d1762 0x1403a856101ee 0x2e82050c0070512 0x29e5f788211762))) (q (q (w 0x25dc0bf88a3128d 0xbb446a40b39762 0x2ce0ad80b30197 0x230441f8d8311d5) (w 0xbf4136823b0166 0x175c2ea87cb0e7a 0x29e3748233014e 0xa423984710142)) (q (w 0xc144800500ea 0x157c2b080f7000e 0x2fbc3fd82ec8143 0x2ce2ce85d30b52) (w 0x2c8c40385831889 0x66c1a48145027a 0x3860ad838b045a 0x23ac1c784151131)))) (q (q (q (w 0x43405340e3907e 0x16bc2b180f701fa 0x32c07187fb01c2 0x284059859d0302) (w 0x1d40018603000e 0x28614480050052 0x282053c2d30ac5 0x280c40340b38e66)) (q (w 0x7443980df0442 0x21542c188d512ee 0x15bc24384b6803b 0x3861368139128e) (w 0x315c00e80fd0e8e 0xd2c2c187cb09be 0x25dc48c85d70baa 0x235442a8bef1276))) (q (q (w 0x8cc03a80290dd2 0x28e40598007000a 0x11cc233856101ee 0xc144855f08e2) (w 0x38e20a8370803b 0x6a086c5e30039 0x3f421e83cb077e 0x88440e885d063a)) (q (w 0x15342fa81d90456 0x17542c18b470806 0x20f441088c70bae 0x1d400e810d119a) (w 0x1c01480050466 0x11cc51c85610166 0xa24050855f08e2 0x276c394401b8006))))) (q (q (q (q (w 0x215437b897d003b 0x4f440340fd907a 0x160c1108a0302e6 0x72c2028c02821b) (w 0x1f042b780451b6e 0x2cac3e5826d0272 0x16bc1698199033e 0x160c62b810d10e6)) (q (w 0x1411986e91232 0x24ec2c780a10006 0xa42eb80b3000e 0x20ca022c0f70512) (w 0x22841108ae7194e 0x6ec169870910e6 0x14119855d008a 0x1c49d858f0b3a))) (q (q (w 0xa2401485d70166 0x2862a684c6808b 0x201c2b7808d090e 0x1f2c39e80df026e) (w 0x1ba407040df8b06 0x20c55980a081c3 0x2c8c2c180e101be 0x158c233847308e2)) (q (w 0x25dc2eb834b008a 0x8cc3748bef1276 0x3f42c780030c06 0x1c059801b0b3a) (w 0xa2400280750052 0x20e2c18974808b 0x2861a5897d0ba1 0x178c02240df871e)))) (q (q (q (w 0x17ec34a88d0808b 0xb4c56040e19796 0x20c4638a490376 0x175c50480e10e12) (w 0x11446688d51042 0x14119807501fa 0x2cc00380030c06 0xa400d858f0b3a)) (q (w 0x5c40340038512 0x14ec3288011000b 0x1a84504401b8a86 0x5c00a880a8053) (w 0x178c46940458022 0xc4a4828900ea 0xd441d4003800e 0x1a741d540078006))) (q (q (w 0x1d63978854806b 0x93c1f386cb16ad 0x2ce1a585d1154a 0xc4ca883f000e) (w 0xfa41138c9681c3 0x44e1cb80b2821b 0x3dc0828a5b06d9 0x67e32a8be48337)) (q (w 0x66c2b041bb84fa 0xe342e882b9049e 0x1c0708b970696 0x8341c889f681c3) (w 0x66e0858a3b10f2 0x706566890903a5 0x1c20d80750336 0x42c069419b81c2))))))) (q (q (q (q (q (q (w 0x20fc08581c081a7 0x66e070819b1182 0x7064c880e513ed 0x28ec43c83910bc9) (w 0x106c0e085610216 0x30ea0e0c0070006 0x90454c869b0b72 0x3840e041c79096)) (q (w 0x31fc41f419b8336 0x99c57d41c19182 0x1a446998ad3109e 0x106c552872b0dae) (w 0x70400380031322 0xc841e041d38dd2 0x80e20d8453089e 0x8de11382078722))) (q (q (w 0x8e60858a3b119a 0x66c2e981d30ac2 0x38600380e10382 0x223a03fc00300fd) (w 0xc4b7872f197e 0x22da0cdc0e100fe 0x39427f404b8096 0xc4b7819b02ae)) (q (w 0x106c229419b81c2 0x215c11fc21f03a7 0xcec4df8879021e 0x26440cd80e100fe) (w 0x158407081570006 0x43c2f2885a80ff 0x2202120c8771152 0x26fc4438a2b1472)))) (q (q (q (w 0x3dc0ab80e50676 0x1fc0cd80030482 0xb44458419b81c2 0xe7445b8a390483) (w 0x3960ab80e50006 0x1fc072819b0ac1 0x28e446d407f81c2 0xc455896f1456)) (q (w 0x28e414640e5842a 0x3dc07288c1021e 0x158443d88e102ae 0x1fe070807f17e2) (w 0x22dc1168a7b0095 0xd4226404b8006 0x197c4fa83470742 0x12a01ac33b012e))) (q (q (w 0x396001896f0166 0x114c22a83e7068d 0xeac1a3844e8337 0x66e0cd8321065a) (w 0x22a4588860510b5 0x70a126c003117e 0x9ae2e989dd1622 0x1584087820310d5)) (q (w 0x65c2af426d919a 0x43c51c8864832f 0xcec3018679032e 0x9b419d8453083e) (w 0x9b40ab80f71456 0x65e2e9826b0ac2 0x3dc5158a391231 0x24ec11685611276))))) (q (q (q (q (w 0x174c072824d032e 0x9341ce80e100fe 0x1fc2e980e101ca 0x25c32f8d0a81cb) (w 0x236c4cb8467032f 0x9364708a390abe 0x27140ba84871509 0x22aa135c583012e)) (q (w 0x17b2126c003049a 0x197c2a68d0b1696 0x174c072824c84db 0x2b8203fc0e100fe) (w 0x38612b865b0dca 0x21546618105175d 0x1c07b872f1286 0x215a072c07f0ac2))) (q (q (w 0x936207886b0436 0x4144998cdd10d5 0x135a146c0f71096 0x2134157ccc307ce) (w 0x414157886c856f 0xa3407b810d056e 0x1584072807f000e 0x1d6069807481cb)) (q (w 0x1cac35c867f068d 0x89c0e3833b0cb6 0x20f408788351096 0x1d40038567109a) (w 0x19a069c07f01ca 0x34a033c017002a 0x39400380750472 0x94c33f861480eb)))) (q (q (q (w 0x1d42b040d38cb6 0x25bc397804a80eb 0x90445b404b8006 0x6b443b85d30392) (w 0x216c10f81570466 0x157c02588a9021e 0xc37488bf0ac2 0x119c070404b80ea)) (q (w 0x174c447888919fe 0x8b4157893281cb 0x392086c39d09fe 0xe7419d810d137e) (w 0x1cbc44740e581ee 0x4361ce89bf0ba6 0x27740e3c10f0385 0xe7419d810d03a6))) (q (q (w 0x1fc03a804b01ca 0x1d633f86168097 0x1582072c65b04a6 0x3dc38f404b8096) (w 0x238c0e080031156 0x4362b0807f0096 0xff20e9c1411a41 0x6140ea81af075a)) (q (w 0x20409688050156 0x6fc56d808b0122 0x82454c83d311ca 0x43c0e4885f10f6) (w 0x38413588c111b6 0x238407b88d70dd2 0x157c4c8846701ca 0x55c47180031156)))))) (q (q (q (q (q (w 0x12c03f810d17e2 0x1fe4ed8b1a8097 0x26241088c6503ad 0x2ae4488141085a) (w 0x31e4025c04b0ac1 0x268c1ef862081c3 0xe7443c8213137e 0xfac29b89b2821b)) (q (w 0x4400b87f0830b 0xd1c31084528423 0x8e64d183ef07be 0x275c42f4241845a) (w 0x70441f80f7020a 0xc4558561071a 0xa3602580e10382 0x2aa157c42f1941))) (q (q (w 0x43c42f82b78412 0x22ac07b84b11182 0x264443d85610006 0x38402580030ba6) (w 0x1a32162c28d02ae 0x22ac165c6e3082a 0x2822177c0f70006 0xbce2f9871d0d52)) (q (w 0xbf617983f90039 0x43c42f85ef13c2 0x238437b82ef1182 0xb14025828d0ac2) (w 0x22ac146839501c2 0x34fa025c00301c2 0xd441dc8381039e 0x9ba070c6710582)))) (q (q (q (w 0x10c2b7426f973e 0xe34003428d8e8e 0x1ccc02542c5871e 0x4cc1468d4485df) (w 0x12146c6e901f6 0x2d32002c011002a 0xa3426f43058b06 0x42c4664307986e)) (q (w 0x1cc402543139096 0x201c1d48952862b 0xe040a7814b04ea 0xc661a5842d1312) (w 0x223c2eb85d5060d 0x41423888730632 0x12c2b0855f187e 0x242400188bf05de))) (q (q (w 0x1742183c2c5062a 0x95401d836d05c6 0x315c0ba813d100e 0x29ec04b85830696) (w 0xc45f84671646 0x6ec4a3403b858a 0x271218fc487091a 0x157a1a4c583012e)) (q (w 0x180c18388550076 0xee17783151276 0xec4a18a7b0e3d 0xee0018315117e) (w 0x28ac44781c91231 0x351c43982210156 0x3dc085810f10aa 0xec46a85610abe))))) (q (q (q (q (w 0xc5445f89091276 0xee00186e905de 0x185a177c1fb1029 0x15ba183c65b0cf6) (w 0x160c0cb4315891e 0x9b62c1826c832f 0xd7e20586f70045 0x1b8c2b080f701c5)) (q (w 0xec071c2c50696 0x20d4087883c877f 0xbec43543cb9476 0xe8c38e42fb93c6) (w 0x57c1e585c107a7 0x276c09981e50d06 0x1c0c4668821107a 0xe8c44f43d58856))) (q (q (w 0xc4c2e083f793b6 0x2d1c21585610796 0x180c524855e87fb 0x103e32f8c86880b) (w 0x276c3418331080a 0xc45488cd02f6 0x9ac43244058e06 0x105611089cb10b6)) (q (w 0x24d44998d9b054d 0x25c164865f0662 0x24441ca89db0d2a 0xbec0e48415116e) (w 0x2d1c0ab82330dd2 0x43c07b8a090d22 0x16ec49c443f88ce 0xe8c34189d30e3a)))) (q (q (q (w 0x10ac43589db0d36 0x56451c81ea889f 0x2a0acc703055a 0x69c238841d0926) (w 0x1a5416889150fc2 0x113c0ac85d50392 0x15842af810f087e 0x28245a38691080a)) (q (w 0x8cc00186e91702 0xefc39983fd02ae 0xbca01dc04b0076 0x177c01d404b8746) (w 0x223c18c887282b3 0x7ae398883e8393 0x28aa156c4730ac5 0x22fc49d89190736))) (q (q (w 0x21041f485dc85e7 0x2343f843bf823a 0x101639888e087fb 0x10fe46d899712e9) (w 0x99c13e8a2f1269 0x10b428e85230702 0x115647c8887186e 0xa366b181090519)) (q (w 0x11542eb84df0162 0xd2c01d858f0b5a 0xc45b88f9058a 0x1152058c1591096) (w 0x3dc4358d630b5e 0x24ec0c082cb13aa 0x163c2ce884b0162 0x22dc162834b0076)))))))) (q (q (q (q (q (q (q (w 0x10da058c1590006 0x60612782550e0a 0x1b8c52983f506bd 0x60402385b11276) (w 0xc45b80b102ae 0xb141a581590076 0x2c63e6862a808f 0x216c08e82210ba2)) (q (w 0xb141a58003000e 0x99c314888a86bf 0x344c09683851866 0x21f461b851d0a46) (w 0xec2d6858f0dd2 0x30dc28e8d1288ab 0x9d41d4895308ae 0x53c1c0812d0296))) (q (q (w 0x163c22a842d1312 0x16742d8835f0b5a 0x11561a582c50076 0x30dc4c4851d1b01) (w 0x163c22a886110ae 0x16c42d682c50696 0x8c07044558076 0xdb4365824f13b6)) (q (w 0x30f2011c34b0d1a 0xfcc52d846993b6 0xcc414f44718696 0xe0402689db049e) (w 0x464402827b070a 0x159c23889530046 0x11a41d444778696 0x8e1a5802307e6)))) (q (q (q (w 0x16c41af82c508ed 0x11c113803b0b3a 0xa3442f44698e62 0xa36430883509be) (w 0x3bc1c0827b1009 0xdb416f843713b6 0x254c1a581b90366 0xa342348b9085bf)) (q (w 0x11542eb835f0226 0x163c2d885ad02b2 0x159c01d859d008e 0x276c1d489b6851b) (w 0x3bc0d944558856 0x9ec13a81550752 0xd2c22a8da70702 0xb7e23882de88d3))) (q (q (w 0x47411083bf0e62 0x34941b643bf858a 0x5a44ed824f08e3 0x5a61a587750702) (w 0x1cb404b837f02e9 0x12343488865134e 0x9f443786ab15f6 0xffc436816904ce)) (q (w 0x1dd223bc6e90e3e 0x59c00c849784f6 0x8b423b8117023e 0x22c23844778696) (w 0x276c00c8471849e 0xd2c3ba8381027a 0x9f4581886e8963 0x21b443284b104ce))))) (q (q (q (q (w 0x12c638f8a2b1122 0x6425bc145092d 0x11dc2588117023e 0x16c41af828d077e) (w 0xd2c0ac803b0b3a 0x1a146c047058a 0xd7e00188bf01be 0x358c07b802308d1)) (q (w 0xc640e4811311d6 0x8e2b3819513aa 0x262218cc0a110e5 0x358c447815f025a) (w 0x76408983bf91d6 0x7c41df41138696 0x284089819b11d6 0x3f40118319020a))) (q (q (w 0x8e1af82c50696 0xdfc39686910d75 0x160c0ba40fd84ce 0x2c0c48c4113812e) (w 0x9f44a380fd0226 0xb141ff816904ce 0x55c074822d0442 0x59c24b880681fb)) (q (w 0xd2c07e8117023e 0xa3401180df06be 0x11e01d859d008e 0x4f44ed8471100d) (w 0x3f61a587750702 0x99c13e8b03128d 0x224417980fd02d3 0xb140ab800301d2)))) (q (q (q (w 0x47c25b880681fb 0x37c02380fd022e 0xd2c146835f0046 0x8e01d859d02b2) (w 0x3ec3a3806102c5 0x4cc6b184df0212 0x21e440e88c10bae 0x7641078225044e)) (q (w 0x159c41e8b911186 0x564466858f0b3a 0xec2d8885d0b5a 0x18142b640478046) (w 0xec2d8885d008e 0xf5439440478046 0x2b40e540618dee 0x2b616981990272))) (q (q (w 0x2b4560840f118d 0x22a446186830662 0x207446a86e10006 0x764110822b10ba) (w 0x1bdc17e40ad8bae 0x12d424782d281bf 0x292406f885d0ac6 0x17cc2c18533118e)) (q (w 0x1b8403080ad0be2 0x100c21589db0c1e 0x208437b85d70e52 0x233402388d50196) (w 0x167401188c302b2 0x93420240238076 0x11e0ec815f0266 0x11ac239804300ed)))))) (q (q (q (q (q (w 0x10ec2b7816103c6 0x30dc3a7813302be 0x16b42d3858f17ee 0x9f449a40618ac6) (w 0xd0436385010c46 0x81c47083c906c2 0x175c2b78887025a 0x11c030851d0a46)) (q (w 0xd5c374884b0626 0xc45b88f90046 0xec2d385b110d6 0x2b639889e0808f) (w 0x203a07ec1451381 0x80a0b0c1150236 0x22dc02380ad073a 0x169c2d8886b0006))) (q (q (w 0xec2d384050076 0xc9419882c0808f 0x66632f82a3015b 0x13e42c782690e11) (w 0x341a0e5c8f90ac6 0x72c0e2824d8266 0xec0ac884b0626 0x716023802306ae)) (q (w 0x351c45f80ab111d 0x34620e5c157117e 0x1cf41a28361077a 0x9a62b184730bf6) (w 0x3f41a9811b100d 0x82421689890396 0x22fc4478d470282 0xe5415b41cb82ae)))) (q (q (q (w 0x2f2c6578d228413 0x167438486f7034e 0x55c119803b0b1e 0x11c49d82f10bae) (w 0x26b2146c1c502b2 0x24d421e8343174a 0x1a542018cb90112 0x25845048b471266)) (q (w 0x31e447083c703be 0x175c146810f0b5e 0x163c2ce86e905e2 0x55c11980230076) (w 0x11c0ac893b038a 0x1fa40048562808f 0x163c61b85d909f2 0x83c113887a82b3))) (q (q (w 0x16742b381c59722 0x2a92146c03b008e 0x217c1c889890dae 0x15bc096828d10ae) (w 0x30dc28e80070dd2 0x176c01d858f0b5a 0x8c2788731008e 0x33416383d6851b)) (q (w 0x1eac3bc82050686 0x1f7c0b2836306ca 0x30c00f80270042 0x5642b185190a4a) (w 0x1ba408581bd0002 0x11c2ed80230076 0x30e0ae88548043 0x1e143a0827105fd))))) (q (q (q (q (w 0x188c21a8433078a 0x149429187d70686 0xd8c60583650a3a 0x438485b302ca) (w 0x6f427c801f004e 0x42c27885630042 0xc374828d0186 0x176c011803b0b1e)) (q (w 0x8dc41f4001808e 0xab40de4021906a 0x4cc658843b00c2 0xec00186e90216) (w 0x175c02385db0046 0x184398802080c3 0x33602380070002 0x21545a3842b07ed))) (q (q (w 0x40308835019a 0x25b2000c03b0b3a 0x1865c885db0192 0x8c434a8b81128d) (w 0x10f42018b910e56 0x23bc04f8317018e 0x1dc40c181a5059a 0x9c311873d0eaa)) (q (w 0x7c439083650d8e 0x18421883c71972 0x148c2b78135025e 0x13c42b18c370a3a) (w 0x167437485670186 0x65402385db0b1e 0x16bc2d88023021e 0x20fa04fc03b0002)))) (q (q (q (w 0x57a061c85518f2 0x1072063c13303b6 0x213442782690926 0x28243488961195e) (w 0x215406187cb0dee 0x27c2eb80c70466 0x408785b10b5e 0xec2c7859d0dd2)) (q (w 0x181445540018046 0x46c402409f90b6 0x10b410480fd022a 0x215a061c20710f6) (w 0xbec04f80c303a6 0x217a061c98f0bb6 0x236a063c22d0442 0x245158139062a))) (q (q (w 0x55c11986e901ee 0x239417c8a2c8013 0x22c08d81bf1456 0xbe447240c98bb6) (w 0x236a066ca2d091a 0x33208ac9971992 0x32444b8115095e 0x1cf2064c5db090e)) (q (w 0x4dc09c811508da 0x158c064856f025a 0x176c37482070012 0x30c4c781570466) (w 0x260638003013e 0x114c200832d1469 0x33620d89a3154a 0x1f2c26f800910be))))))) (q (q (q (q (q (q (w 0xec2c787030b5a 0x55c119802306ae 0x27c06185d7131e 0x11c00080c70006) (w 0x30e06f885e8013 0x31c004817d18f2 0x55c023803b0b3a 0x2f6443740098002)) (q (w 0x1b340d38415166e 0x1a44215860f01ee 0x1bdc5048b470ac6 0x1cc4384887309f2) (w 0x88417d885b0bae 0x163c2ce80030dd2 0x46e0ab82330bb6 0xc520acc7310011))) (q (q (w 0x11b4139415d8272 0x574005856306c2 0x8cc2eb84df0dd2 0x57606f81ca8017) (w 0x24620c1c0df117d 0x37c18f41a581be 0xe5451581a5096a 0x13e42b180f70306)) (q (w 0x5742eb870909ee 0x163c2ce800302b2 0x46c0ab82330bb6 0xec02380010012) (w 0x262407b8c9e82b3 0x21ba055c1410156 0x1b844368bd9195e 0x1a4421589a70c1e)))) (q (q (q (w 0x1bdc5048b470be2 0x46c0ac873110e6 0xec2ce86e90012 0x2600080470bb6) (w 0x46e11685db087d 0x1b8408d84af1555 0x1bdc394842b0c1e 0x8c087859d11d6)) (q (w 0x8b401d80090b62 0x22c208dc001008e 0xc43b800b0106 0xe9a041c3c702ae) (w 0x30dc28e85230c46 0x55c11985db111e 0x9b41354159842a 0xc5c4128395012e))) (q (q (w 0x2244d68407087a 0x175c0058a130c06 0xd0c013808302b2 0x242c65c83650d8e) (w 0x854115811b078e 0x163c2ce86e903b2 0x40ab8233008e 0x16bc2d88023021e)) (q (w 0x21da08dc03b0012 0x22aa0acc8bf1702 0x60e45f815d98f2 0x2aaa066c0cd11d5) (w 0x10ac2c1860f0dc2 0x1bdc63c8b470be2 0xc4c78183019a 0x402383570b3a))))) (q (q (q (q (w 0x16c4011810f032a 0x33608d803b0012 0xc45f8b810105 0x4b4619888a8107) (w 0x1474291856f0c46 0x1a5448a4183986e 0x15bc48c84931412 0x1cf42f881390b06)) (q (w 0x60c2eb800b0f96 0x9c04183950156 0xd941a086c7068a 0x3341e3890b1972) (w 0x43c2d885af0236 0x40ab82330012 0xec2c7859d0dd2 0x602385db0046))) (q (q (w 0x2621484230581 0x29ec005c6e30d19 0x20fa011c1c90f92 0x2d3c011403b82b6) (w 0x32c397803b000e 0xe440e040238e5e 0x26ca023c007058a 0x21cc4758455175e)) (q (w 0x20c3e4800a8107 0x11c68680228017 0x8e399872f0076 0x2ab2023cd0d0391) (w 0x8e446a4083960a 0x1c37880468157 0x32c2d485a70b3a 0x8e01185a70076)))) (q (q (q (w 0x11e16283911181 0x439980070046 0xc8419680e08047 0x19c2066c41b089a) (w 0x1bdc06683ef18ce 0x8e42b388550836 0x1cbc63f899110aa 0xd5c00380030382)) (q (w 0x15a41f880cc81c3 0x20fc42a88350dee 0x834242886e8237 0x12144724139930a) (w 0x17c00f8a0b0272 0x4d409981d902ca 0x31ac439401f8dd2 0xd4411c86710c42))) (q (q (w 0x282a09cc41b0706 0x9f453088e5004e 0x21ec55689870682 0x13c42b1801f0272) (w 0x2b7c0968133026a 0x1ba42b3811b0216 0x16a42d3859f000e 0x401180e10b4a)) (q (w 0x11cc50588e4803f 0x46e46d898b0cae 0x2540b281fd103d 0x236c08d84cb00be) (w 0x119c15984870722 0x4bc27885630ad6 0x264456f810b026a 0x3842cf85a5003e)))))) (q (q (q (q (q (w 0x1c00080030dd2 0x8c2ed85670b0e 0x1ecc455401f8e66 0x2172011c0031152) (w 0x2e3400588d5197a 0x61418d400b82ae 0x43446040e182ae 0x3860ab8bef01c2)) (q (w 0x23546a7871f0069 0xcec362844c806b 0x8a401a810d8836 0x23ac16588c0806b) (w 0xd40cd80aa8237 0x2c08d81e10bce 0x8c001899101ee 0x732005c1570e5e))) (q (q (w 0xd60ab8b8d043e 0x1582055cb0511a9 0x264439780e10016 0x2e01181570006) (w 0x4b401a82390155 0x169c2d48b8d15be 0xc4c880230016 0x434439400b82ae)) (q (w 0xd410f8594806b 0x14ac39240358e5e 0x1612086c4ad01c3 0x5bc0b9804f07fa) (w 0x289c07b885b043e 0x20bc1c383530ac2 0x176c2b388ab0836 0x4e60ab80031322)))) (q (q (q (w 0x19c20adca270069 0x253446d418393b6 0x16ec5af41a58cbe 0xfe41ac89d3034f) (w 0x7845d041bd8d06 0x14a42f381bd10be 0x6944fc86b90a66 0xcc43418b2911ca)) (q (w 0x1cbc0ad88eb0306 0x264456f812d0272 0x15a209cc1570006 0x22ac45f885b043e) (w 0xd20adc1571322 0xc0ad81571322 0x6963418358806b 0x1a741e941bd8306))) (q (q (w 0x6f20e0c6a9037f 0xd4475885f18ce 0x16742d385a902b6 0xc4c8800b0272) (w 0xaac364400b82ae 0xd8458087470c0e 0x2a01ac56306c6 0x16d2005c01f0002)) (q (w 0x22ec1608afb06a2 0x2f7c43a86910d3a 0x25840d288b913b6 0xaa416e871c803f) (w 0x4e632f83310d06 0x212a005c7330015 0x8dc460415b8042 0x7260008ade837b))))) (q (q (q (q (w 0x20e096834b0105 0x56c04181bd1199 0x41437a41bd832a 0x20c41f41cb8796) (w 0x1582041c12d160a 0x4b40de81cd0396 0x1c023800b0392 0x16c4543883c8393)) (q (w 0x4b40de81cd0106 0x402381c915be 0x672023c0070016 0x66c13a822d0302) (w 0x29f2041c34b15a6 0x158407b871f0226 0x4b458288e1160a 0xc3b6802315be))) (q (q (w 0xcb46338182833b 0x2774460841b08a6 0x6f6001876d0046 0x2c1404181670335) (w 0x278408e82de8107 0x2e6c1a74167832a 0x59c42f85b10236 0x6f40ce859d0106)) (q (w 0x8e001876d0046 0x20e371840b0e35 0x2c0008023008d 0x223c09988548047) (w 0xd2c4c482cb008f 0x1cc456f8a7b025a 0x46e0008023000e 0x20d408c81211019)))) (q (q (q (w 0x26244be804682cf 0x2b7c096834b0306 0x408d859d0e62 0x1782023c0070046) (w 0x20f456f811b8266 0x11e0118001008e 0x2b7c162811b1079 0x11e0118001008e)) (q (w 0xdba08dc34b092d 0xd2c21b818107ea 0x4b40cdc6e30736 0xc45b893b15be) (w 0xc07188be833b 0x297c3718b2281c7 0x157c1a584370e3e 0xc4e48113025a))) (q (q (w 0x2b7c0718a7b025a 0x8c0238731033a 0x15aa071c0010016 0x1a2430d85ff1516) (w 0x119c52482530dc2 0xc45486e90abe 0xc454818311aa 0x67453d8112833b)) (q (w 0x22a44e48adf025a 0x1cc407188cd0006 0x40058023008e 0xdcc075813a81c7) (w 0xd2c0c0819b1592 0x22dc49d86e30736 0x183c4a8413b8006 0x1bdc371812d15ee))))))))) (q (q (q (q (q (q (q (q (w 0x60600188bf15be 0x66e2a6865f0d7d 0x24620cec27b100d 0x55c07489c302d2) (w 0x3a4165818081d3 0x4b42ce81810226 0x1cc4071813b15be 0x2724000800b0046)) (q (w 0x270a074c003008e 0x45c08f80a1033a 0x60456f812d01d2 0x38c2ce80031392) (w 0x401180470e62 0x3a604b81388143 0x168c24482b3014d 0x234458188c6814f))) (q (q (w 0x2ca41c2826701d2 0x1a0c19887a913e2 0xc45489c90306 0x28456f812d11aa) (w 0x11c39880e30b3a 0x25b2011c0010046 0x25c4225873d17ee 0xd8c24883bb004e)) (q (w 0xd04368893506c2 0x60c4c4827d065a 0x23e447083911a5a 0x31fc2ce8003116e) (w 0x11e443842d0ac6 0x1234050c0270515 0xd0449a8363006a 0x1ba44c3898904fa)))) (q (q (q (w 0xd2071c56311f2 0x19741c489330682 0x20aa09cc8f9053a 0x17c04a816503f6) (w 0x158c23381390996 0x24d417c8932812b 0x4e6488848d08d6 0x11c39880e3012a)) (q (w 0x15ac4438487085a 0x4cc09a812f0ac6 0xc4c63f8adf025a 0x1ba42b385871096) (w 0x22dc01183570002 0x29b2023c00b0006 0xe740e1886b02c2 0x24ec1f7844c812b))) (q (q (w 0x3f419680951622 0xe742b3841b0306 0x319c00188b711c2 0x244432f8cee812b) (w 0x16742dd8a391272 0x69419889d31266 0x43c43583f915ae 0xe5409681830dee)) (q (w 0x282071c003116e 0x158c2b08363006a 0x4b407481828143 0x38c2b0859d072a) (w 0xc45b87311276 0x2c023809515be 0x158c09c80010046 0x121c00188b701c6))))) (q (q (q (q (w 0x1ba42b587311276 0x11c000809515be 0x82023c00b0046 0x1032010c10b021e) (w 0x2561b083630e16 0x38e0968c691559 0xd8c04a80270c59 0x25622d86e906c2)) (q (w 0x159c1c881c510bd 0x4cc04a834101c6 0x2c58885a102b6 0x2b7c2b185610b3a) (w 0x11c00380210002 0x4cc03040958046 0x3a62b3815b00c3 0x38c05383410141))) (q (q (w 0x12422d86e9025e 0xfbc06640e38ac2 0x20fc42a86f70472 0x842b3818301c6) (w 0x1844c840e3825a 0x167404a80e901c6 0x2c00185670ac2 0x1c010800115be)) (q (w 0x1ba42b58023008e 0x17040d240218002 0x42c1e588550c1a 0x1cc4096804706ae) (w 0x8c010800115be 0x9f4312884e80c3 0x2f7c1c4869104ce 0x694363834113b6)))) (q (q (q (w 0xeec4d4884c812b 0x16742788361006a 0x2f9201ac8550ac2 0x1244427827d0cae) (w 0x2114013873d0f96 0xf1c2d180a706ca 0x68401a8095106a 0x13c4096800710aa)) (q (w 0x15ac3988049090e 0x16740008adf0dd2 0x1842b1856109f2 0x132201ac0230042) (w 0x2624280829d0536 0x28448c83410036 0x6e2b1846709e2 0x25659182f9128d))) (q (q (w 0x62400d84af091a 0x223c107842d03aa 0x158c24386e910e6 0x9f4312888a8037) (w 0x2f7c1c4869104ce 0x1a0c363834113b6 0x2fca050c4f10142 0x1234235888b05f2)) (q (w 0x2e0442b83590142 0x121c09680070036 0x1ba42b587310092 0x4cc2b0859d0ac6) (w 0x18401a8adf025e 0x401180470042 0x9f452689148037 0x100c1c18389053a)))))) (q (q (q (q (q (w 0x1e5c03b8317087a 0x1d0c50580890e9a 0x9c02f81ab0e76 0xd041a1836502ca) (w 0xf1c2d180a703e2 0xd4097801b1972 0x15842b184f908ce 0x1c001856700c2)) (q (w 0x12424384f1025a 0x8456f86e90ad6 0x236a003c0010046 0x21ba00dc865040e) (w 0x193c17c88e50c0a 0x123c39e8bf71472 0x8cc243848d0912 0x28ac00d856b02ae))) (q (q (w 0xc374898f013e 0x44407f80f70002 0x1c011810f018e 0xd4c619401b808e) (w 0x15a42f780c28043 0x31c0ab898f02fa 0xc087801b006b 0x1c02380230016)) (q (w 0x158c064856a8037 0x27c4c782070dd2 0xcb42294061818e 0x18442f40778836) (w 0x27c633818300ee 0x2c44001898f018e 0x1c02380230002 0x8b42b440618036)))) (q (q (q (w 0x27e4c788ab117e 0x4a41a484850219 0x263c2b380970226 0x350a050c6f70006) (w 0x1584555859d0dc2 0x319c0c180a10187 0x263c11688eb0dee 0x30a050c003013e)) (q (w 0x23ac08a86f7095e 0x2b7c096818300ee 0xd40ca809f0142 0x6c0308003131e) (w 0x8c1ab800b0002 0x7a00dc007008e 0x1ba445f885b0b82 0x12340dd886e806b))) (q (q (w 0x8844e5811310ca 0x356c1ac4061890e 0xc7c48c40778b82 0xd4c619886e813f) (w 0x1dc4328019091a 0x60c0b7808b013e 0x18418283951122 0x1cc40968003006a)) (q (w 0x1ae201ac10f01ee 0x18632a86950662 0x2b7c37480350ad5 0x11c003801b0002) (w 0xc5c06840358046 0x1e428b85210f2e 0xa2c3a687cb0112 0x9c39d87430e7a))))) (q (q (q (q (w 0x168c053834306ca 0x206c09b8cb9078e 0x124119815910b6 0x1de2b1856109f2) (w 0x21cc05a81971479 0x158c23385610b3a 0x65c41240798442 0x1e5c21c843d062e)) (q (w 0x1d0c39e828b0112 0xd942e682b3004e 0xf1c2d183450686 0x8ac03b80791972) (w 0x8cc00181d90442 0x1584398804902ae 0x84203cc56308ce 0x7c42d409f802a))) (q (q (w 0xd42b0859d025a 0x1ba43988003117e 0x7e00d800115be 0x24c2a78583098d) (w 0x77c05380771162 0x56409b801f032a 0x121c0ab82330006 0x119c2b087310092)) (q (w 0x1ba42b580350ac6 0x1c00d800115be 0x246200fc023008e 0x37c0ab8d4719ca) (w 0x219409685610b3a 0x1de2b0859d134a 0x17345f983bb1351 0x24f2049c59d0466)))) (q (q (q (w 0x2bd4619860f0dc2 0xd0437b83950706 0x4dc3a182350d92 0x1c242c880950126) (w 0x1234244846b08da 0x55c1198077095e 0x16740248487025a 0x1de2b1856109f2)) (q (w 0x12441ca8c331229 0x9c39e89a50f96 0xd041a283650566 0x1dc65c83c70b46) (w 0x55c1198079003e 0x15ac3988049025a 0x1c0008adf0dd2 0x13e42ce800b008e))) (q (q (w 0x6c01a85630ac2 0xd2c61940018046 0x9dc040829e800f 0x52c0a7880e8017) (w 0x3ec08487468037 0x8e29f85f2803f 0x9e0048a450581 0x196c33d86e10569)) (q (w 0x32f44324035988e 0x2512023c8db1232 0x1994133827d0c4a 0x1cc414840498cce) (w 0xc45e80b311ce 0x1de00088d3058a 0x25242e0822101bd 0x1e63998731126e))))))) (q (q (q (q (q (q (w 0x239c049c21f0405 0x43c428887100f2 0x65c48b40798216 0x158c5e9885108ce) (w 0x32bc44689451ac6 0x24dc4a486f71702 0x199c33287330e62 0x43748003117a)) (q (w 0x239c0248ad2812b 0x2544738aa50dae 0x1dc00188bd00f2 0x252024c0010dd2) (w 0xe4442888e70216 0x22f403b804913a2 0x276a000c0030002 0xe0414f800385ae))) (q (q (w 0x150c23d84c68093 0xd2c69383aa80ef 0x25625684c880f3 0x109a050c6990c61) (w 0x1852053c2c1146a 0xb02059c67b0cb6 0x20440340b58d12 0xea41b640c38116)) (q (w 0xdc47440c9823a 0x5a068c6190c2a 0x104a06fc5b90b7e 0x11e430b40e39826) (w 0x1a741d040e98cfa 0x19a07ec3c107da 0x118207fc5b70b7a 0x16844d6410d9566)))) (q (q (q (w 0x181c2b141138b5a 0x4a62148388822b 0x1b02097c5450d81 0x1b4c05941358cfe) (w 0x1a7a059c6e1188e 0x4de1f283a3015a 0x1be429f85470ce9 0x311c05988ff006a)) (q (w 0x8e437b80cc806b 0x170c0d340b38722 0x4e629a8ae6819b 0x27a09dc1fd19bd) (w 0x1cfc6bf41598b6e 0x7bc479415b8702 0xd944f3886282c3 0x5f610d887682d3))) (q (q (w 0x18d20c0cb7f10e9 0x19ac35c419d8602 0x68629c869510ea 0x69623e82610c31) (w 0x332c0d3c347168d 0x18e40d0884e8357 0x14f436041bb8002 0x1be426e84790cea)) (q (w 0x24ca0dec6150c26 0xa9a0e1c8b70c8e 0x1b4c0de41c58c42 0x19ec3708ad70f9e) (w 0x72631c81a0837b 0x26e20e5c6a314e1 0x2b5c1ef840909ba 0x1bdc31c88a70cf6))))) (q (q (q (q (w 0x8b45138934839b 0xe74049823910de 0x6ec0e481cd1176 0x191c42641bb8002) (w 0x7240e688ba83a7 0xe740c288d0839b 0x6ec01d81cd0392 0xd7201dc0010e06)) (q (w 0x21320c2c347027a 0x22e20ddc845037a 0x2eca0dec8b1037a 0x6ec0de839d0676) (w 0x190c31d80010c72 0x2bf20ddc03b0002 0x1ae20a0c2130282 0x19ec0dec1c50616))) (q (q (w 0x21b431080970812 0xf7c381885b008e 0x19ec499404787e2 0x714185819b0d72) (w 0x190c4c841c5812e 0x26ea0e4c03b0002 0x20ec42684090c42 0x26ec45c41e187be)) (q (w 0x714120891083df 0x18e426e81ef144e 0x1024000863b0c86 0x7240f0804707be) (w 0x18ec32186390376 0x6f2023c03b0002 0x25a404b84090c42 0x231c41e88a90eda)))) (q (q (q (w 0xfac1ef8703008e 0x18ec32186390376 0x2872023c03b0002 0x26a456b859d0da6) (w 0x20ddc6e10cf6 0xee01d80470c82 0x10241f783470395 0x106c57a8c7c808f)) (q (w 0x16320dec38b0696 0xd1414541c58a9a 0xa240e641c989e2 0x1ffa0e5c0010c86) (w 0x73600b8011002a 0x2ca0aec1cb02b9 0x57401d81570ace 0x2ce34e8bde8077))) (q (q (w 0xec0aec3ef0812 0x1be434b8b5e8077 0xb545ae8ad70d72 0x185401c861305ba) (w 0x2394370867b0bfe 0xa24323864311c6 0x4dc06641cb8c72 0x786512885e826f)) (q (w 0x19ec56b859d026e 0x239431d88e305ea 0x230431c8703171e 0x437b81cb1156) (w 0x1a0c03041378076 0x18ec65788e480c3 0x72e01d80010dee 0x7be16086c30141)))))) (q (q (q (q (q (w 0x2d7c34c853d0d6d 0x2b5c3e786f90582 0x12fc0ce42038cf6 0x102c34c86b70d72) (w 0x206430984790406 0x190c46d88e50bfe 0x19ec37186390c96 0x2e542618198833b)) (q (w 0xc9446d86b90d82 0x239420583e30c82 0x185436985ff15ae 0x6744558257060e) (w 0x18e40e588e30cf6 0x4dc371803b0002 0x4de34182c08077 0x166a0ccc2d70d71))) (q (q (w 0x67636786cb031a 0x2ca0e5c3010d71 0x2ea2059c3a307f2 0xc2c0e542038c7e) (w 0x8160f8886a8397 0xe601c82d50c29 0x31c2103c0b30795 0xeec1b242098c9a)) (q (w 0x1c7437d80b4841b 0xfea05ac3a30e36 0xa040944211875a 0x84e16e861a8253) (w 0x156a05ac5c10169 0x286c1dc80f30b32 0xd2c6b440f386a2 0x1e1c680068457)))) (q (q (q (w 0x3032074c65901d1 0xe546164233872a 0x69637281a4846b 0x2f62120c6530935) (w 0xe5c03c42698dd6 0x29e1d480a680f3 0x24a135c2270b29 0xe4411c4093873a)) (q (w 0x2d637080b48473 0x11520bdc17b11a9 0x18fc50f426d871a 0x12e2e0804a84e3) (w 0x9a2139c6eb1b7d 0xe445df42698c7a 0x6161c9818484ef 0x2a6a07ec3f101f9))) (q (q (w 0x1bec09b428b88d6 0xa361d1871b0e3a 0x7ec148c06f02c9 0xa7636b83888537) (w 0x27e4256805b0305 0x25c2a68349090a 0x19644c642a797ea 0x2457780268557)) (q (w 0x1adc34c840a8013 0x984240854716ba 0x19342ff82090c26 0x131a013c67b0dc6) (w 0x7fc41a42099696 0xc0c39542b383f2 0x1a7433d86590d72 0xad637b8ad70816))))) (q (q (q (q (w 0x21ba15bc20f0be5 0x22ea162c84f020a 0xb1e45388b90c76 0xb2e45b86431269) (w 0xb3641d8643109d 0xea0e9c1d31075 0x2e3c16342d38e66 0xe458942dd8002)) (q (w 0x19ec37080010c72 0x28201cc2dd0bfe 0x17fc0dd840b0396 0x431c80390cf6) (w 0x1ccc16541bb85ba 0x6ee01d80010376 0x27a0e5c6db0705 0x16f434d80450c86))) (q (q (w 0x15344b086b70b6e 0xb7e33d863914ae 0xb7c01c82b5004d 0x9e0dd82dd0002) (w 0xe643a806113b5 0x18605682bd03dd 0x6ee467863b11a1 0x24d215ac3950305)) (q (w 0x439982dd933e 0x1fa16fcb8f0076 0x2454178c54d13f2 0x431c86450c76) (w 0xbc448942f3804e 0x18e4179893d0c82 0xb7c5c78001004e 0xbce04b89f285bf)))) (q (q (q (w 0x2cc2ce8a2510d5 0x1b8416989611336 0x2332169c2df0cf6 0xb4e01d82d30e66) (w 0x16dc2de8bf50089 0x1bdc5a442f592c2 0xb7c17cc67b0dc2 0x81c1ca82a685f7)) (q (w 0x43c4b0899b0fc2 0x159c17a864105f6 0x19ec37080010c72 0x176c5c7802705be) (w 0x1a6c07f420785a6 0x1adc19280b5006a 0x1904463854d038a 0x2e3c169820711a2))) (q (q (w 0x431c82df0cf6 0x9e013803b0862 0xd6426863b109d 0xb02013c5e3004d) (w 0xee371840b16b2 0x2d6322863b1229 0x2d448986411279 0x71600b887e816b)) (q (w 0x81e36986cd0e35 0xe0436d835103dd 0x5a20f7c27d13b6 0x92447741698486) (w 0xe22124c08906ca 0x191c43142a78682 0x16dc2de892485a7 0x119423088fa85bf)))))))) (q (q (q (q (q (q (w 0xa5e18e829685eb 0x274a17dc1fb19a9 0x4f401042fd8166 0x11c0c04021872a) (w 0xcec1ce844c808f 0xcec1cb844c8303 0x1a0c16b86bc85ff 0x1bdc217860e860b)) (q (w 0xc562108cb4860f 0x17b218bc41f0e55 0x1a9418b43198a8e 0xc6e29d85ec862f) (w 0x1c620dbcbe9036d 0x90c449867302ba 0x232218fc8b30dee 0x11c490831f037a))) (q (q (w 0x1a445354047804e 0x1a5453541bd84d2 0x9c02381bd1242 0x9a43488a08808f) (w 0xc7e1c88bb2837b 0x6f449086550341 0x9c39988dd008e 0x9c48f890d123a)) (q (w 0x686172807e808f 0xc8637b871b0e2e 0x1c72196cbf505be 0x19cc0cccbdf0332) (w 0x198413482030d22 0x90c5fa82df1242 0x11c486832d1356 0x32bc013891f1166)))) (q (q (q (w 0x57418f40478dee 0x6f449042038676 0x243402380270072 0xea01cc027123e) (w 0x6ac46e403b92fa 0x247401380390e66 0xc5c2044047804e 0x1b844b0899b05be)) (q (w 0x9c01c80470cf6 0xc0c26a82108357 0x1cac35e8305075a 0x170416f853f0d36) (w 0x25ac37b89611336 0x180c01387030356 0xe602380390dc2 0x2cc433810306c9))) (q (q (w 0x11e12180270776 0x9c48e8c7917d5 0x12bc4c085ec8357 0x2fd416f854d0bb6) (w 0x224c02389e4837b 0xb7c01c81bd108e 0xcb44d5824317ea 0x9c48f88b30356)) (q (w 0x1a5451889da808f 0x11c490865310ea 0x9c0d580390a9a 0x1adc34d82de808f) (w 0x25ac4b0854d0cb2 0x9c02386030e06 0x6aa023c1ab0072 0x11c01c865f05e2))))) (q (q (q (q (w 0x11e11682d08073 0xb020d5c071052d 0xe4c0a041bd8656 0x1a603481068283) (w 0x41e472863b11c5 0x8464688641118d 0x5820bec17d1155 0xc1c65641618206)) (q (w 0xa5e0a7838884d3 0x3652178c06b08dd 0x29ca181c48d16c6 0x1e1c3c6873b0202) (w 0xa5e14282968203 0xc1613e838d1b09 0xa7a0f7c39503dd 0x954064832314fe))) (q (q (w 0xe6c048821d0146 0xc1e2be8572843b 0x301431782bd0581 0x1c9c36986fd0dfe) (w 0xc5e20d86950a72 0x15ca191c6971629 0x14642b5432b8d9e 0xf841ed84dc865b)) (q (w 0x63a1a4cae9079e 0x73c07783af0352 0x73c56e8578869f 0x246c0378b3113d2) (w 0x24346238847104e 0x86401c85330df2 0x16dc2f685f1042a 0xd4e2db85ed0a9a)))) (q (q (q (w 0xa421aec5b712e9 0x21a4424890f020a 0xd74680882906bf 0x83c10a8039039e) (w 0x17c410c835303b2 0x9a42cd43638b6e 0xd8e2db86f906c6 0x15d4414854d06bd)) (q (w 0xd8c367859b039e 0x85410c803906a6 0x7642f686f9041e 0x12aa0e7c5b70be2) (w 0x32bc67d421599a2 0x86637c84eb0aaa 0x2eec496435386ba 0x19cc623892b195e))) (q (q (w 0x242c46586e30e2e 0x21a4495864508d6 0x8846238353121e 0x9c2db85f10df2) (w 0x3014160435386ba 0x15cc66884ab06bf 0x81c38e86830d66 0x15544f4818d0352)) (q (w 0x16dc2f685f109d6 0x243c148882886c7 0x9c42488cb0216 0x76411889c706c6) (w 0xd4c1ae81cf0be2 0x16dc2f685530df2 0x11ac61a85728523 0x212442685550c8a)))))) (w 0x9c2f68533108a 0x16dc37c8c4706ba 0x35386a6 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,12819341489),(2,1135026966690889852),(3,127005741097110),(4,6346400624718176764049),(5,55617081744409742328144007),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(13,1008893737839919200),(14,2048172),(15,15089819494548301324294),(16,127004935659667),(17,123709823770784),(19,16979255381),(20,16980435151),(24,98967322140813),(26,1035953268822188056),(28,2072663),(29,139102986346670),(34,1035947774888738918),(35,123708548587673),(36,57128534180344007165771912),(37,1139534412461113501),(43,1035941177416278159),(48,589329584920792354773838282921),(49,5608368697541545656344),(51,981897982156111924),(52,238713322386694149),(58,1044961020786090148),(59,68010047270111171421732997),(60,106115557138601),(63,172),(65,1139548159443640494),(68,454899300049461268),(73,106114214764697),(74,4706088545150464936051577227116678),(78,1008859096579031064),(79,981897982156013608),(80,1044962122311000230),(83,815247201609703581),(85,1135013219036790836),(86,12483698857),(87,139103522553920),(88,544749234551770163685759361172),(89,16980091037),(90,126459139653737),(94,4612176961917619044372),(97,9297920205609078169724),(99,1013398437112578076),(100,6789217066326187810969),(101,98964368523316),(102,9335047910077265846336),(103,815237304728928284),(104,73753035317191153793925269),(105,1099004218327802025),(111,1013431426018943123),(112,16778911943),(113,1409183),(114,125907236135081),(115,9297848146915528573052),(116,125907840344228),(121,75566866754953469962453179),(124,106115624312989),(126,8560316177031829520541),(127,9335065932723052249140),(128,730406688509696678035254820870),(131,1035953271506542656),(134,896317492863058052),(137,2535563671855448907461402672087084),(138,454917993894551572),(141,815244451555491975),(145,1949889),(146,98966516727957),(148,1040429382202810518),(149,127007351972033),(151,1062977069167222960),(154,1044961021591421101),(155,139104127238318),(156,3837359656632179826705),(157,436871705521192977),(160,106114617434265),(172,76472860120867245636517928),(173,69520355926840925075423400),(174,16980123837),(176,2150098844208105591414070947553286),(179,6678405983748827086872),(180,76472675126447617643716628),(189,810716109359284276),(190,8301791526421677801502),(191,58337349301477045922070652),(192,869299194304995481),(193,101166613864598),(194,1040437628338643091),(197,1126020867819806867),(203,1013420430231675033),(204,1139541563448033500),(205,1071980419862626473),(206,1103502869683200157),(207,127006881947814),(208,1941693),(209,1892545),(210,8560320698774204096645),(211,16980123820),(213,3837251565841264443409),(214,12953313437),(216,8301958157414907936913),(219,36558191927280464109599749622318907532),(221,1035953270701236276),(222,102266461061265),(223,1139542113203749021),(224,1139542112129917085),(225,1026943871617933408),(226,65894058146376852752597022),(227,58336611337101117405700117),(228,247613700187312731283102154756),(229,124807321944214),(230,981897982156275784),(231,1139534415481471135),(233,1026913084218613784),(240,7084252336429577273397),(245,105563317837848),(247,1044962118687072409),(251,711654512695975969),(257,16980123817),(258,8264843959344669401113),(259,139103456428220),(260,564567459035597412695129890952),(262,103907405889556),(264,1035937877538447412),(265,73753182891143743202107565),(266,69521204589670402503540935),(267,869299194304913553),(268,1139531116745253064),(270,6678482549341814923397),(277,125906229338245),(281,1044928033289609351),(282,1044931881915850887),(283,123708011520157),(284,139101174309024),(287,869295894964707481),(288,127008761307337),(290,1035923583082487951),(292,2150185501824687082370019671310342),(293,14905203422929881440260),(294,391842306719981593),(306,8412530502476195242009),(308,1139544860909002911),(309,123708011643037),(310,860287045972762772),(311,727944410248868925175312482327),(312,3800484171886811750438),(313,123616465476724470424158212),(315,12953395360),(325,9334507411593541099561),(326,1139544860908699805),(327,15504023718),(328,9335065931624211808341),(331,1040435979473903751),(332,139104597156028),(333,328798508603834385),(334,138001461330070),(336,2072639),(339,104464745938995),(341,9335151505515361149124),(342,55531041619973),(343,1433759),(344,9002961468658854166676),(345,702645111263600673),(346,94569342640278),(347,1013430876397363357),(350,8781695134059420057773),(352,12483674284),(354,8486204919017993052181),(355,126459139391593),(356,139103590490308),(357,1035951070872674400),(358,1035920283473354776),(360,123708548317337),(361,486444288650321940),(365,1067459227310989472),(366,1035953273654026336),(367,1139534415615606868),(374,139100301033524),(375,5756032705080064180249),(376,3837377671030823395333),(377,70125113957523573907423385),(378,8560329674633686073476),(379,1099008066954502340),(380,139103589539860),(381,328798508603850769),(382,16980222109),(383,869299194305093801),(385,160630559239959010381712650912538812268548),(386,127006345175209),(387,1013428127752855750),(393,8264952076524132671509),(394,13893116063),(395,15571148993),(396,123709823844557),(397,1013430876934627529),(399,106115489988777),(400,16980541660),(401,1044962122512588998),(403,139101643276318),(405,134704671678662),(406,531472590221992006),(409,125359158239364),(419,12953575596),(420,8301904129064598503583),(423,103914654621847),(425,9335065931624210931736),(428,1139540462862049430),(430,1139534415481471177),(431,1044962122311090348),(437,8301827550826086908040),(438,846777897163456660),(443,828761848849604741),(463,68723436593188),(464,9298230997419579277484),(465,139100905914525),(466,99517346291862),(468,103915996954781),(469,106115557138606),(472,9003029036947452944562),(474,70124486754712069675851909),(475,1532059),(480,106115557081245),(481,9298230997419579539660),(485,810733705034899477),(486,869295894964732061),(492,12953493664),(494,105015844151461),(512,1135011022027219100),(517,139100905971886),(519,1062973220607885481),(526,4353927054535982620742),(539,101167217868950),(551,9335128984766095556636),(555,80273342496835),(556,101167016542358),(558,1837536825003573292),(559,108311694327940),(560,109411205955716),(561,116008275722372),(562,124804368744580),(570,8560302678878136615108),(576,112163609419908),(577,125357748953220),(586,9003029036946714640556),(589,1044962122311262409),(596,963883583378350214),(597,1035941177416278150),(598,1035945575865442438),(604,15973490865),(619,1581228),(622,12953534641),(625,112709740839044),(628,113809252466820),(630,1135034664748851407),(631,120406322233476),(639,106115221594272),(640,97867676246166),(642,1067476821242126496),(653,4353900032388126875727),(668,15503728817),(685,119861130453138),(692,139101174431904),(725,85770296369245),(740,138553499295900),(743,8043748802220925706372),(753,2072757),(766,1139510222869659781),(768,15436906723),(775,9335178535359059845294),(779,1062977070777794724),(793,1044962122311188615),(804,3726625152843020312601),(808,1013429776953188487),(822,8523413684433733386406),(823,8560262142083443769477),(839,1135037413527748780),(841,16779165868),(851,72241914774010535626440844),(853,56631627399206),(861,60480052568102),(899,56631627014151),(910,139104060407996),(912,382838957635182617),(924,53332018438164),(929,1823994134176776196),(936,139100368904345),(950,833250047998459944),(979,869295895098876039),(1011,80273342496875),(1017,1026900988382969956),(1022,123709554892945),(1023,900800198816596040),(1025,80273342496852),(1026,864771401797632064),(1027,1134987379439861884),(1028,963850593599782998),(1029,1035908187637710950),(1030,684627416702812184),(1031,1008886589873487968),(1041,657604719426961424),(1047,106114818711702),(1048,292763115253374996),(1052,1031448023216103557),(1057,810728206269186100),(1082,16980435134),(1087,711649014467035166),(1097,59380540940324),(1102,869295895099048086),(1104,5704917069),(1106,70126110225834137407889544),(1150,3726535066004918345748),(1153,1071984270032773325),(1157,46733808017437),(1170,119860593524820),(1175,981902380337037398),(1180,1008926177124515936),(1189,869298644079460476),(1192,104465954152598),(1193,6936804533563372576901),(1194,6383316631413488566420),(1198,1949907),(1199,4462669916623847844076646281920645),(1200,16980418780),(1201,56826191963905616159858828),(1202,1013428127551529110),(1203,270245118056046617),(1211,1135008823070654488),(1216,977365238222061640),(1217,16778797215),(1220,101167016435862),(1228,8006598580850152505374),(1229,139104597409980),(1230,118210990121095),(1233,869298094524932256),(1234,1013430875927609497),(1237,139104663273524),(1240,1071984270167023791),(1241,869299194305118377),(1242,968384434159108228),(1249,99516943638678),(1250,8302007721203017785480),(1257,139101979771037),(1260,855785096015585430),(1261,1564844),(1263,7895931627206777421888),(1268,1139534415481462938),(1269,1139534415280079053),(1270,123709823361169),(1271,1071984268623323333),(1272,139104060407987),(1277,8560158546095726968968),(1278,7416460413525734768776),(1280,454896551270359060),(1282,9003029041897000100018),(1283,711652310518341665),(1284,2072814),(1288,15973466291),(1291,62871706505693199774892168),(1297,9335151503865624019122),(1298,50583239565341),(1299,53332018634781),(1300,3726625148993387438100),(1302,8412616123095850721344),(1304,130857454665901),(1306,16845750444),(1308,55531511914569),(1309,810733700538114069),(1311,869298093920936096),(1315,184665178586136593),(1317,83015275585556),(1319,591805464962424588981524570308),(1320,81919790981188),(1323,126457260343401),(1325,7084401004151520624668),(1326,990912328638914717),(1327,9002839869819446468756),(1328,382835108740366361),(1329,104466155503782),(1330,864776896871931929),(1332,9297861642867714990100),(1335,463926291520200745),(1336,16980492478),(1338,16779165855),(1339,62870636653085369849487502),(1341,9999974485),(1342,8412616123096320614464),(1343,53199193175658590463164552),(1344,113260906021007),(1350,130857454641328),(1351,113260906135695),(1353,68725181227028),(1355,963857191877664901),(1356,123708816752797),(1358,120411020517574),(1359,118761685827731),(1360,55531042054164),(1362,2048193),(1364,711616575517696023),(1370,127005942497455),(1371,6161744005855139651682),(1374,56630687875094),(1377,123709555335328),(1378,1013430327178428573),(1379,69520245219349387025907865),(1382,68725986992148),(1383,16443564239),(1384,711647912471830561),(1385,106115221569702),(1386,126457259827241),(1387,139105000005820),(1388,68010010282024888819695752),(1389,56630687899670),(1391,6308945942),(1396,869295895300382880),(1397,1040432680938946695),(1398,9261364533069014925476),(1401,131403989008559),(1404,130618134431408136),(1410,12953493654),(1412,130854635815084),(1414,6494006103054195196039),(1416,68725181423645),(1422,12148007065),(1425,9298185943824139460677),(1426,125355601207437),(1427,1013428127148458119),(1430,73751264213560905203613829),(1432,125357748199508),(1433,123709823844559),(1434,1135032463845720169),(1435,15503999145),(1436,3837138962656105013265),(1437,454896551270432809),(1439,9002857885867424759941),(1440,4624934140076169162931527503552660),(1441,3726656680789190877209),(1442,436895895045480456),(1443,2072766),(1447,50583239368729),(1455,981897982156210240),(1456,3837377677628564643848),(1457,463918595274121235),(1459,14831755284),(1466,968379483134885918),(1467,139101174235289),(1472,2072735),(1473,869298093987979421),(1474,37480722203628425615786028),(1479,2072807),(1480,1013430876800024728),(1483,1581237),(1484,1135025313731870844),(1486,139104597016749),(1490,4353900032388327940143),(1491,127558852845766),(1495,869298644079050780),(1498,16912228436),(1499,127558852673712),(1501,486445941273698372),(1505,2072751),(1506,15504023750),(1510,1892542),(1511,7121298999746992775313),(1512,127008761372873),(1515,3837283095438648746009),(1517,328785314934104084),(1518,3837359656632179695633),(1520,1026940575633997924),(1521,1139544861311647922),(1528,16913006689),(1530,2072783),(1534,968389381894693031),(1535,15503909065),(1536,1949923),(1546,118209849499807),(1549,9261364504478491115668),(1550,15503704239),(1551,118211593429015),(1552,869298094524858513),(1553,40546078726349731936860903593536077972),(1554,7674633752568625479820),(1555,70125667467949770584162437),(1556,70126110225837986101665990),(1557,118761685852295),(1559,16778772655),(1560,68725181227033),(1564,127558852845743),(1565,981897982155882520),(1568,981886983952621719),(1569,1013428677307343008),(1571,139105000005852),(1574,3837377677628094857224),(1576,1044961021591658672),(1580,1067410293070250052),(1581,118761685926041),(1582,65288783476248604302254213),(1584,120410953269398),(1590,14831755332),(1591,9003056068993060610221),(1594,1892511),(1595,57430765635211376213024841),(1596,2072769),(1599,50583239565337),(1602,1035925232349929606),(1603,1062977070509400240),(1604,8449437547608159789189),(1605,454914145604149268),(1607,123709488177312),(1609,46733808017433),(1614,238708374383042582),(1616,1556655),(1617,123709823836361),(1619,123709823385745),(1623,2048231),(1626,1695934),(1628,382841706011574301),(1632,64987179224159199817810068),(1638,8818075149170713051206),(1639,1013430876397641885),(1641,972895730904801415),(1644,138003206561927),(1647,184665178586120209),(1648,1071986467646464175),(1652,120960977617050),(1654,120411020517511),(1655,127557242003632),(1658,70124486732196270763475077),(1659,1049465172316979241),(1661,8486475169637500305608),(1664,120411020517526),(1666,118761685434515),(1667,238707824627228694),(1669,8560302678878136598664),(1672,7969898764533436194951),(1674,123709488152729),(1677,72240106916522971331068040),(1679,201218077605927),(1685,972895731106496665),(1688,3837377684775725768740),(1691,118761685328007),(1693,292749920375586836),(1700,262463237744553761983627837444),(1702,8412679160296561352741),(1703,9298059812248247607377),(1706,14497276051),(1707,702607724915138581),(1708,85765463941141),(1710,99517547618454),(1711,7969961801733610045575),(1721,968375086901149849),(1722,1008926177124515965),(1723,65894464024312463240667261),(1724,139625333820366856),(1725,382835107062530056),(1726,108308070047764),(1727,8486358059002610696360),(1732,2150190453584401461496005454520324),(1735,968378385838686361),(1736,3837251556495415607321),(1740,454910296507981849),(1747,104465752727702),(1750,4353900032388126728239),(1752,2150158270771006118241827769647143),(1761,69520245147285744533102742),(1762,69521536464407450164109462),(1765,6567788573550717419548),(1769,531478638341349426),(1773,8302030241949530955840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1968572 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aa4226837d0c61 0x1c7420886b50d66 0x3bc1a7818f040e 0x15544f48cfb1a02) (w 0x89c0e785ed09d6 0x2d820e7c5b70be2 0x24ac487806f0c8a 0xa441a981cf1052)) (q (w 0x14cc37c8c470aa6 0xd7401385b70bda 0x81e01c891a839f 0x17b42a68219039e) (w 0x307c25d41cf8b6e 0x2434037821982c6 0x14cc2f5854d1722 0x209c0f185b7039e))) (q (q (w 0x1a0c00e4291908e 0xa442f981a90e3a 0x762cc86f90b6e 0x27b400e89e9040d) (w 0x9a200ec5b71106 0x740c4859b0d9e 0x247a00ec6f90b6e 0x2cc20c4c63b188e)) (q (w 0x246c2be81a9988e 0x16dc0e7801d0072 0xe444ec401d8df2 0x10f45d2824884d3) (w 0x40c64e8165007e 0xc34373860f1356 0x32bc48f8a091242 0x248c1508c47168e)))) (q (q (q (w 0x1c6a01fc1a911e2 0xfc1dd83c71356 0xfc55288dc807f 0x220c4c188dc807f) (w 0x219c01f81db03e2 0x74103857d108e 0x760e785b70df2 0x73c00e857f040d)) (q (w 0x7ec0f28816803b 0x6a602e8388807f 0x81e34183ef0e39 0xa4646480271195) (w 0x2eea150c0271005 0xb4c495434f88d6 0xd760368d7886a7 0xd8e49780271249))) (q (q (w 0xdce2b986d90c6d 0xdf623084630ae5 0xe9e2bf822d0be9 0xebe37e86f70b89) (w 0xa3a06dc22f01b5 0x189a147cbc500ba 0x1c1c0b180410086 0x10e1a884dc8083)) (q (w 0xa94119808b05e9 0xa96010839504fa 0xc1a17ac0271239 0x1cc440243bd92ba) (w 0x146c24584b4877f 0x960128d88878b 0x15ea1e4c6f715ad 0x1b5434d83cf8956))))) (q (q (q (q (w 0x12aa1e9c7290e56 0x42c51443d58a4e 0x12ac295812287af 0x260a8800887bf) (w 0x50e2bf81430af1 0xf861a586e317c5 0x3ee07d81090e85 0x18ba1f1c0731af5)) (q (w 0x1b4c37e86ff00c2 0x18665786950caa 0xa7e1c6827b053d 0xd2c1c587a71609) (w 0x46e0a2811a87cb 0xfae09e81451011 0x17ec6d68ba50879 0x194375830287df))) (q (q (w 0x128c191406b80d6 0x22741a882c08607 0xfc629585788647 0x6ba1fac39b1981) (w 0xd921fbc0eb01de 0x64a1fcc10307a2 0x1a1409743fb8b2e 0xff609f8576825f)) (q (w 0xffe2e784990021 0x101627285bf12bd 0x2d12062c30f0189 0xc34160430f80e6) (w 0x10261118c20880f 0x103629f854700cd 0x10460a9814d1085 0x101a209c4870839)))) (q (q (q (w 0xeb436086bf05ca 0x20741e58cde880f 0x8b41178227107a 0xf04228441583b2) (w 0x109e01b84828847 0xe82021c0430899 0xe861e083ed0d32 0x190c4688639062d)) (q (w 0xcd426b43ed8002 0x10be2438c608853 0x1b0428382130cc1 0x17cc64784510427) (w 0x1cbc46684150a8e 0x1bf434d80670d0a 0x32c39586cb0da6 0x10c420d807f154a))) (q (q (w 0x10a414483ed1196 0x151462840cb8346 0xbde33e82f687db 0x105654e8ced0955) (w 0x2322062c52f0189 0x15fc219c8cb0002 0xbb639982ec886b 0x171221cc58118b5)) (q (w 0xf5454e443b89d6 0x149c4ae8572887f 0x121c311444b8a52 0x11ec054851288ab) (w 0x15f407f85ec88b7 0x2fd414888cd0a9a 0x67409b42ed85da 0x19c2dd828d0e3a)))))) (q (q (q (q (q (w 0x2f3a09bc3a313a6 0x1934181419d867e 0x73c20685ec851b 0x15ca07fc43501fe) (w 0x1b3c209857b02d6 0x22a43b68b9d1346 0x2304065815d09ae 0x1a4417688c70c8a)) (q (w 0x234437382911412 0x232439986f7195e 0x231c32280ff119a 0x22148c8cf05da) (w 0x1c1c12440098416 0x219c1f78103193a 0x7641dd83a3108e 0x17b42f9871d0afe))) (q (q (w 0x247c4d585470d02 0x25840c48321124a 0x282416f830d003a 0x1bdc48d8b4717ea) (w 0x1ccc493891d0072 0x1b9c47889230e62 0x2e940208d488313 0x1202105c6e70bf6)) (q (w 0x2b2019c0330a16 0x2b635f87250dfe 0x200a124c5170659 0x74216fc145027a) (w 0xd440c383891502 0x21240818868830f 0x128431941d19196 0xeb44ed80f28607)))) (q (q (q (w 0x1b941a585ff0712 0x3c42ab86d50576 0xeb41bc8370865b 0x90400b43ad8696) (w 0x186430a85090902 0x17fc079895106ce 0x155c36a800f0dca 0xcb2078c55901e2)) (q (w 0x1b9407680f1075a 0x1b942ff834b092a 0x5a078c2bb057e 0x34436f849b0dfa) (w 0x1424172837501da 0xb0412e86190c2a 0x1b941a585ff0502 0x1c8c36f40f381e2))) (q (q (w 0xd2c07580ed0712 0x17fc07986310dca 0x1854172837481db 0xb02079c6e504ba) (w 0x3c407680f31872 0xec2076c34b0bfe 0x13ac1ba82c10ab6 0x185425480d10cfe)) (q (w 0x1b940068261034a 0x18bc4d8828508c2 0x3b41a585ff0c62 0xc0c22f40f18d2a) (w 0x3cc30c803701a2 0x1b941a585ff04ba 0x1b94637403781da 0x3ce253863281a3))))) (q (q (q (q (w 0x11fc0088a0506bd 0xdc23082610c32 0x3cc07686e50696 0x3c45d384a30bfe) (w 0x3b62aa8a22806f 0x1b94130847f0c35 0x3ce0f8816481e3 0x19b201bc64d006d)) (q (w 0x79442b41a58dfe 0xa060a28aea84c3 0xa161a58a5f08b1 0x2be2018c0310a25) (w 0x18445542bf8206 0x1aac68f841c80c3 0x5241f542e58dce 0x9a620b82688607))) (q (q (w 0xc6a196c6fd1549 0x19641f6431b8afa 0xd9e2ab83fc86bf 0x10121d6c6451899) (w 0xc203400f801e 0x69636981a48763 0x1aa124c6eb0491 0x18ec020406b80e6)) (q (w 0x82e31d820a8083 0xfae48c8641128d 0xfb64a3863b1285 0x23521f7c54d176d) (w 0x3a21fec8550216 0x4d2018c67d0062 0x11e417b4135866a 0x10162308bc485ef)))) (q (q (q (w 0x101e00b80150022 0x101c33e86950d6d 0x153400086390482 0x1bf465742418bfe) (w 0xade2dc82b68827 0x251a120c4130481 0x333a20bc8bf0c86 0xb1454944358b72)) (q (w 0x30c442f42c590de 0x239432188aa88b3 0x11a4398841688d3 0x276c33f8c870662) (w 0x9c19686fd0e52 0x105e12080010c72 0x1423c80e500fd 0x298a056c0ad0d36))) (q (q (w 0x1534056446993b6 0x190c45f84170c72 0x9c0008241128e 0x1fc09a88e4815b) (w 0x153400086390e62 0x27a056c0ad0482 0x1a6c19882d501d2 0x153433f8a31190e)) (q (w 0x4d6321863900fe 0x90633f8331190d 0x405684170269 0x18e401384ec815b) (w 0x114209ac0ad0002 0xbfa07ec22701fa 0x21bc58888d10756 0x1a1434e834701fa))))))) (q (q (q (q (q (q (w 0x1b040cd802707da 0x18e405682c70676 0xb1207ec54d0002 0x4d407e8045086a) (w 0x1534023802707da 0xfb2022c0ad0002 0x11c01a80271862 0x21b2023c001015a)) (q (w 0x11431d8047046e 0x1160568001058e 0xfb40228731020d 0x1160008027015a) (w 0x11e4a18647117d 0x14e4455864711c5 0x18e40238731176e 0x1a544f783c281fb))) (q (q (w 0x153431c80fd032e 0x4d629c8bb681fb 0x3f442a8731107e 0x15340008639004e) (w 0x18c2056c045015a 0x32bc3698a350602 0x18e434a8bb701fb 0x65e022854d0002)) (q (w 0x1140cb86951461 0x11600086390a9a 0x734203864517c1 0x104c518853f0a8e) (w 0x1ca20cbc6390d2a 0x1bf415182a906f2 0x151c2408011005e 0x39412986c10a7e)))) (q (q (q (w 0x295c05a83310cfe 0x11403f8639032e 0x14fc298402f8002 0x246432588be81cb) (w 0x11842318d2a832f 0x24cc53789348337 0x151c29f8be0846f 0x4c0a683ce8547)) (q (w 0xe2c1a38380858b 0x237401788de858f 0xde61e889668603 0xa6a1e1c5531849) (w 0x34c16043cf8216 0x72e0e589d9080f 0x101e36d8351080d 0x72e1c183510395))) (q (q (w 0x1b2c37e82f70009 0x105e22585f485ef 0x1210ac2150655 0x141c61444358a8e) (w 0xe34596446d898a 0x7f4419446f8696 0x11ce0a4893088e3 0x23c67a4477805e)) (q (w 0x2e0c19a80a68903 0x120e2e9888f055e 0x120c56f812d0155 0x4141fe8873175e) (w 0x55c017893b0216 0x262436881ca8157 0xfb432188bf0722 0x106c4478317128e))))) (q (q (q (q (w 0x2ac0af812d0266 0x18e4017893b17e2 0xabc1e040ab8002 0x7f44198421042e) (w 0x7cc43981ff11d6 0x24ec05581e7111e 0xcec5f840ab805e 0x47c08b88068267)) (q (w 0x8d416a81828397 0x39e40380e70466 0xbc0f9cbf11275 0x2ac42a839d03fb) (w 0xa9417983ea842f 0x841f642338c72 0x8cc128825301ce 0x96415440218c72))) (q (q (w 0x30c073833b0467 0xad40f7813d07da 0x85c0fe86390042 0x8605588550002) (w 0x174c44782f714e9 0x2f1424d84870ad6 0x190c4a386950bfe 0x8445f8047032e)) (q (w 0x24ec37480010c72 0x4745344021805e 0x1bf439440ab81ee 0x7be32984ac81cf) (w 0x1ee042807b100d 0x249c0108bd11261 0x190c4a385ff032e 0x249a023c047117e)))) (q (q (q (w 0x201a0cbc9310042 0x4320fec147027e 0x85e1a5811f022e 0x25c12b865f1149) (w 0x160408b8807093e 0x47c49380211262 0x24c40a483f4846b 0xaa2128c9270042)) (q (w 0x271432f893b0266 0x201c24f80970736 0x24c408f8581022e 0x94411a89270042) (w 0x8d63658c1a8267 0x346a128c6cf0561 0x24ec5f8894b0892 0x30c0ba817908ee))) (q (q (w 0xe6c1b682350e4a 0x4fc2ba4259924e 0x844988259054b 0x9661cd8251124e) (w 0xe6c157c4ff17e1 0x252c2208c2e8563 0x15fc49d82b117e2 0x24c41b6823504b2)) (q (w 0x8d6493839b0042 0x8d412784d717e1 0x24ec2bf857484b3 0x7f4403855704b2) (w 0x84498823504aa 0x28e44a14235924e 0x5fa158c25704b3 0x21cc2d482b10016)))))) (q (q (q (q (q (w 0x24ec5f8821f0676 0x2040ba816f0afe 0x844988235028e 0x4cc48c839b124e) (w 0x196c59185648017 0x2fc419d82b10552 0x21cc07b839b0b52 0x2c08b80c3023a)) (q (w 0x20649381331232 0x4ce4938a7b0015 0x340425283190009 0x24ec099859d0af2) (w 0x24c40fe816d0102 0x45c40389270042 0x24ea040c00b023e 0x2040bb857f055e))) (q (q (w 0x30c1cd811f03fa 0x84498800b022e 0x16a449d400b924e 0x5dc08e857f10e6) (w 0x249c010893102de 0x30e01688068103 0x24ec157839917e1 0x15fc09f8d048267)) (q (w 0x5fe168813282ef 0x7f6493802108e5 0x15d436a83f10e49 0x24c4099857f03fa) (w 0x250a10fc9270042 0x1ec04c83ad01e2 0x2c0b88d5f00be 0x1b640bf891902ee)))) (q (q (q (w 0x14142bc84870aea 0x7f4680821f000a 0x249c01089310afe 0xda430d407b8266) (w 0x1444a184670102 0x72c55085630ac2 0x5fc48c807b01ee 0x15d436c86cf0af2)) (q (w 0x340410f80050a0a 0x84498857f03fa 0x94203dc133124e 0x15d469b85570186) (w 0x26623b89268103 0x1b3c4bb82170509 0x15fc04c85750af2 0x24c40ab8bf11276))) (q (q (w 0x5d204cc9270042 0x8449883990102 0x24ea040c9270132 0x1ec04c822d0156) (w 0x24c40a48081124e 0x297a040c9270042 0x1b942bd84d70dba 0x4e425d8b23090e)) (q (w 0x5ac48c8d4f00e2 0x24c4040858102da 0x2c02388bf0042 0x249c11488330732) (w 0x1ec04c822d1276 0x11e13e89fa8017 0x1c617385110d1d 0x1ee465802f1191))))) (q (q (q (q (w 0x6f2040caf31afd 0x1b2c3924099866e 0x30e36782148157 0x10ea078c08f184d) (w 0x1b44203413389c2 0x1cc45c788d482d7 0x5b65e6841b1182 0x23240b8c1051541)) (q (w 0x5ec09b883d10ba 0x231c108869d01fe 0x23341768a0917ea 0x5b4398873311aa) (w 0x9dc06588a881ff 0x5ac1c141379192 0x23c119416b84d2 0x5ac208807a82eb))) (q (q (w 0x844120834702ea 0x230419d83910c72 0x190c45481bb01fe 0x232203dc16d11a2) (w 0x23020b5c8a90196 0xf7a09bc0ff026e 0x15cc36088a90cbe 0x10cc28680cb19b2)) (q (w 0x1a6c36a80671192 0x1fc3958aa5066a 0x106c0b681370bd2 0x2304196840d00f6) (w 0x1aec467406781fe 0x28d456980d304ce 0x1a4436586d30dae 0x5b4468872b154a)))) (q (q (q (w 0xc7c20083910836 0x230463c82270676 0x3fc460816b01fe 0xcb420680670be6) (w 0x5aa033c0ff1182 0x233439788d50406 0x19e07f88c100ce 0x293a02bc52d00ad)) (q (w 0xe4c22984b90d5e 0x310c1b1407b8836 0x1a6c49740cb839e 0x15342db85bd0d6e) (w 0x24ac4878c470cf6 0x1bdc31c863b0c82 0x160c5a7884881a7 0x17042de88690196))) (q (q (w 0x15342f9891b0b3a 0x2e146e9855e8197 0x158c1e2824706b6 0x11ac1a78d310522) (w 0x1c5c48d85890dc6 0x13cc2a386810bee 0x1bdc38188f5125e 0x3fe49585fb121e)) (q (w 0x19c0e0890b10d1 0x19cc38b86e31412 0x742f9846b069e 0x243c37b802301fe) (w 0x34c373892b0196 0x16f45fa892e803b 0x1af200ec01d0b6e 0x14fc39580cb8006)))))))) (q (q (q (q (q (q (q (w 0x16dc2de892f0d36 0x1bdc623867b15ae 0x1a04065871c81a7 0xa449785470b7a) (w 0x24b443a84130d2a 0x17ca00ec0d3003a 0xcb449740298a8e 0x1cc446f80290046)) (q (w 0x48a011c01d1262 0x16fc2dc892f0d36 0xa451288688053 0x237c011891b0b3a) (w 0x8e00e89310e62 0x8c014c3d900cd 0x74498873111be 0x8e1d58066803b))) (q (q (w 0xc4419f8b391051 0x19c56b84511a9a 0x2ddc1c5884902ba 0x1bdc45a86430ad2) (w 0x8e420d8875125a 0x1ccc39788df1262 0x4d200ec01d1252 0x742065c54d0ca6)) (q (w 0x58c0b2812d160a 0x3fe42488b500da 0xcec20781a1063d 0x10c44ef81d901fe) (w 0x741178829044e 0x31e4498872f1252 0x1e40e881648247 0x1bc07f833b063e)))) (q (q (q (w 0x89c0ec8123121e 0x20a421889df1092 0x24c43978929045e 0x24ba03cc01d18f2) (w 0x19a07fc5b70b7a 0x1cc449881238bc6 0x243a09ac07911be 0x353432f856308d6)) (q (w 0x24ac2f588310762 0x1cc4498801d01a6 0x1e446f87331252 0x24ba00ec135021e) (w 0x740e785ed0a8e 0x1a0c38e83a310d2 0x2fd407f807f168e 0x24c439989291236))) (q (q (w 0x2f0c03c88df0e62 0x1e446f87311262 0x1e62d48926803b 0x34e367838f0509) (w 0x3fe0ea85e90ae9 0xe8209ac10b1599 0xf940334137888a 0x5b61c5806682d7)) (q (w 0x11e1c88657008d 0x5d407884810d1d 0xe4419d865f190e 0x56a078c54d18f2) (w 0x127433740438086 0x172c18d415b8ca6 0x1cac36b808082eb 0x56c078841b154a))))) (q (q (q (q (w 0x42040c54d0afa 0x2b1456185f70b7e 0x13ac0ba415b844e 0x28ec6ab417589c2) (w 0x5fe0af817b80ce 0x211c1e883cb06c9 0x5fe033817f106a 0x215445f8a471065)) (q (w 0x1a9c096823b02fe 0x111c097850f0aea 0x1b5419a81d9045e 0x1fc64785ed0022) (w 0x106c1968aa50e56 0xe2c1c9815b02ea 0x31e42be80f10102 0xbc55440818a9a))) (q (q (w 0x1ba4373892c81e3 0x5d619a812e82b7 0x153426480cb0959 0x11ec006802d09c2) (w 0x247c1e88a008197 0x5ec01788671166 0x32c074417b86ae 0x32e00e817b0cb2)) (q (w 0x24840dc8653026d 0x90c169889301ee 0x22d209bc8b3123e 0x4dc022810b06a6) (w 0xc43398045844e 0x32c2df80a908b6 0x65c23d854d0722 0xc61ab8c790102)))) (q (q (q (w 0x197c04780470129 0x11e23d84e1001a 0x11c018826b0195 0x31e404081970a9a) (w 0x211c05688488063 0x342c0f78076808f 0x13840068583011a 0xd74413407788f6)) (q (w 0xbc07888b31106 0x86c54b8b04811b 0x11c018806707b2 0x42018c08100ee) (w 0xc420d832d196a 0x21a401788668063 0x24bc017892480ef 0x106c1968cb50103))) (q (q (w 0x2a7c68083fe812b 0x52054c57d029a 0x15f40a98ced12ca 0x15f4054837c815b) (w 0x2560188095015a 0x138a054c153164d 0x2a62be80a91aaa 0x2b6496802f1241)) (q (w 0x221445a835d1051 0xcfc06d408d811a 0x2341c889fc8197 0x14c02680470196) (w 0x15340a2814f00b2 0x5ec00e404d825a 0xf641af806700a7 0x234117833f0362)))))) (q (q (q (q (q (w 0x135a065cc79032e 0x11c065865f02ea 0x4f40a580ef01d6 0x136096804d09c6) (w 0xe4432f81750305 0x19cc03880448197 0x11441e0869d0d7a 0x14c11385bf04d6)) (q (w 0x153420d8b0500ce 0x1161af8c79032e 0x22d4495826704e1 0xd4407880e90712) (w 0xcd426e808d04c6 0x2b40228311067e 0x32c58280670836 0x1ea038c12b009a))) (q (q (w 0x160c4d285070256 0x15340388047045a 0xcd40c2828680e3 0x504229838709c6) (w 0x32c2c183931a22 0x14a03dc21b0832 0x137413180e9030e 0x11c022833f066a)) (q (w 0x86c1ec806700f6 0x65c06580710832 0x2a402684e118f2 0x732018c031012a) (w 0x106c54c832d196a 0x2462022c031044e 0x1364868c791622 0x134029cb9700cd)))) (q (q (q (w 0x116018804510ca 0x3212026c00b10a9 0x1c622682ff0a72 0x24a403dc0011239) (w 0x25617a8928811b 0x236a054c59d18fd 0x32e47188dd07ae 0x19a06dc10501e5)) (q (w 0xfec0d740e984ca 0x32e065883e81e3 0x3ce2df85b90021 0x90c1e8810f06c9) (w 0x4de52e887a8257 0x217c0638ddb0be1 0x5d60db81b88283 0x5ee458846b1165))) (q (q (w 0x1b2c19580e10185 0x17d411085ca81c3 0x5fe27584e10bda 0x19a0c1c1f105dd) (w 0x19fc330418587d2 0x149c25182bd0d7a 0x1cbc63c88be830f 0x6de59f80668343)) (q (w 0x19c0ddc10b02c9 0x22c403781e3172e 0x84c04f41bd9166 0x114416d86cb0da6) (w 0x106c5528cb5179a 0x154c26b8335065a 0x68445b822f194e 0x3fa0dec1bd1036))))) (q (q (q (q (w 0x54416285f30322 0x39c36a809f0a8e 0x260c18a81ad179a 0x6f443b817d0842) (w 0x22d426b82bb0862 0x68445b88b3005e 0x104c676843e81ff 0xe9c5618547013e)) (q (w 0x3fc41d857f045a 0x22dc459802f116a 0x68445b80310342 0x1b1c08a8a608063) (w 0x1441ea40ff8216 0x15c0528a7701aa 0x15e32983ee80a3 0x34dc32882090bd9))) (q (q (w 0x27aa06acced093e 0x73c5fa809f0a8e 0x22aa04fc731117e 0x27e04f80318062) (w 0x22e4033817b1925 0x1bdc45989610106 0x20c2de81588107 0x28245a3830d17ea)) (q (w 0x27c2bf883b0afa 0x27e39880308107 0x22fc01c80831169 0x1ccc0184083813e) (w 0x1c9a018c083116e 0x19a041c69d19c2 0x13ac20a409f823a 0x4763658aec822b)))) (q (q (q (w 0x24920acc42d01cd 0xfcc033417b9532 0x64612d806682fb 0x19a0d0c24f00cd) (w 0xddc03341bd86de 0x72e4a880668383 0x19a0e7c37100cd 0xf9c03341d187b6)) (q (w 0x7be1ba806683ab 0x19a0fec36d00cd 0x254c033420992c6 0x49e1ab81268423) (w 0x19a090c12100cd 0x45c03341198232 0x47e08f8066822f 0x19a109c6e300cd))) (q (q (w 0xe5c03342158dca 0x87e1cd8066842f 0x19a114c25500cd 0xe3c0334233871a) (w 0x8e61a58066846b 0x19a120c34d00cd 0x974033424784ae 0x94652d8066849f)) (q (w 0x19a12ac3a900cd 0x2c74033425795d2 0x976205806684b7 0x1002131c43700cd) (w 0x17f4033426586ae 0x9c65d7806684d3 0x19a13bcb4100cd 0x305403342919846))))))) (q (q (q (q (q (q (w 0xac66448066855f 0x19a15ac3b500cd 0xd5c09242d198ba 0xb4e6ae8066824b) (w 0x19a115c22b00cd 0x1d4403342db9b4e 0xbbe1d2806685db 0xc4a179c9c300cd)) (q (w 0xd5c1e542f786ae 0x59e0b3806685ff 0x19a003c00700cd 0x2c403340a7814e) (w 0x9b613680668163 0x19a067c0cf00cd 0xc1403340c98192 0xee01d8066860b))) (q (q (w 0x19a10ec21d00cd 0x46c03343118692 0xa7e14f80668237 0x19a189c3e100cd) (w 0xd5c1fe4037806e 0xa161428066862b 0x19a068c0d100cd 0x2c03342c7858e)) (q (w 0xc6623780668017 0x19a026c04d00cd 0x1c403340d381a6 0x1c62bf811480cf) (w 0x71215fc06f057d 0xc120e2c0150022 0x83c54c431b84da 0x47c10f81fc841f)))) (q (q (q (w 0x5ee15b817a843f 0x15d42438ccd12b9 0x1c9215bc57d0af2 0x9c010431f8dfa) (w 0x26407982308043 0x151c35e85ed0bea 0x15c42518b5f0d0a 0xdfc15d86d30c6e)) (q (w 0x104c03f8caf0e56 0x54c40281510d2a 0x5240694027829a 0x14ec0bf409998b6) (w 0x3c607881b881a7 0x1ae2118c3290899 0x10a195ca710006 0xc42021c3930302))) (q (q (w 0x4dc42f41818436 0xd1c4d9413796be 0xd2623888548623 0x23821a5c1e3110d) (w 0x1a6c3988cef0972 0x6a602d81a8869b 0xd4e33f824f0c2d 0x6e605181210371)) (q (w 0x2f608580bd18fd 0x1fa17cc10f05f1 0x29440f74357849e 0x17040df8a0886b7) (w 0x44608882ac837f 0x1c1c08480fb0495 0xc207dc2fb0536 0x44234109873a))))) (q (q (q (q (w 0xe0201ac0350497 0x7aa156c23904da 0x18f41a741eb8836 0xd3e125884885f7) (w 0x21ca1b4c02f108d 0x28e203cc5ab00f2 0x91c018436d8b62 0x90612083b8848f)) (q (w 0x1fcc40186470001 0x1b2c36b81ce86df 0x21ac0ee882a839f 0x1af20eec1f7110e) (w 0x70c03d43718a06 0xdd628186b68387 0x24721bbc3931b1d 0xa2c01842f785ee))) (q (q (w 0xe2e51480308517 0x24e21c6c14905dd 0x9d4024438f8d02 0x9a40db802b04ba) (w 0x8a411982390426 0x21cc69d88ea8057 0xe0413a8254836f 0x222a134c2330472)) (q (w 0x1321cbc84f04b6 0x33e06782ed0e5e 0x52c40682b10069 0xabc4c48849029e) (w 0x2dc14340358472 0x10b400481d70572 0x8e41c4834f016f 0xd3a157c2cd085a)))) (q (q (q (w 0x8cc16682af02a2 0x281c40982b3006a 0x7e40f68201019e 0xda4424403583b2) (w 0xd44258151019f 0xb6c6e18388855f 0x76411c842d055e 0xac6185872a855f)) (q (w 0x7ac11c8389050e 0x29419b8b0c859b 0x154c50b80148617 0xb04120818d196a) (w 0x9fc12a830b146a 0x7ac1c4804f00aa 0x15641a8239059a 0x204c02a8153019d))) (q (q (w 0x20dc0ef806303d2 0x76401a884b055e 0x2941fb80f0831b 0x35a078c2bb02fa) (w 0x53406740d78aa6 0x33e06b80a3101a 0x203404d814d008d 0xf0c12a40479096)) (q (w 0x1b2c394409b83de 0x28c016809b01af 0x212c11c80cf008e 0x30ea016c0f113b6) (w 0x1a4c37e8a35017e 0x11a007c00f008f 0x3c40680ef0362 0x59c078802d018a)))))) (q (q (q (q (q (w 0x212c0ec8055031a 0x77c41a803500c6 0xabc41b81e91026 0x20340778240801f) (w 0x3c410881cf0582 0xab40e5826904ea 0x8cc41a816704da 0xcbc0d0829e805b)) (q (w 0x9ec03e838113b6 0x204c0078233005a 0xabc41b81df03d2 0x2b62007c1d90472) (w 0x4434802d8292 0x11e11a886710d6 0x220c000802d1109 0x18e402381df110e))) (q (q (w 0xcbc0d082a90192 0x24411a81d90572 0x26641b68882805b 0x8ac168804d1112) (w 0x7640ef887f0056 0xb4131813d0236 0x3c11a803504b6 0x87403b886a8057)) (q (w 0xcf4547836a808f 0x11c048880f09d2 0x98c1c0813d0056 0x8e401689db071a) (w 0x46c11a825b006a 0x1dc0ee402b801e 0x1240a4837f04d2 0x8a4045821f02de)))) (q (q (q (w 0x96c0ec8239023e 0x7a443f402d846a 0x1dc2c240479046 0x5bc0b9809704da) (w 0x772024c2db046a 0x5cc13680490afe 0x11c09e82db022e 0x8d412d81d9005a)) (q (w 0x77c40b402d8236 0x96c015802d03ea 0xbc441402b801e 0x17468a802d910a) (w 0x96c16982f3050e 0x18fc0008882808f 0x221443f822b1112 0x11c0a48145027a))) (q (q (w 0xd40ef8887072e 0xac018800f04b6 0x15656d89988093 0x205c02f831d0529) (w 0x99c02a82d102f2 0x22244ed863f0702 0x221443f822b0382 0x4b40a48145027a)) (q (w 0xe5c42b8047013e 0x8d412d8239110e 0xb4441340478062 0x202202ac23505be) (w 0x154017882905a2 0x4f40a28149046a 0x3c0a4801c80ab 0x247c4ed8c7680bf))))) (q (q (q (q (w 0x260416f822b0382 0x8d411c80ad005e 0x15402f814900ee 0xac024804703d2) (w 0x15600781d9006a 0x2b1c1c08a7f1afd 0x28c078808513b6 0x21ac415880f013e)) (q (w 0x8e40a2813d00aa 0x11c0f4823504b6 0xd4007802b0092 0x345403b404783b2) (w 0x1740b7809f10d6 0xb4c1798287009e 0x8d40158049008e 0x3e0ec8035001e))) (q (q (w 0x75c16d80bb0489 0x60c42b8dcb085a 0x7c40f281d90472 0x10ac158402b801e) (w 0xcdc06c4035850e 0x15ea024c0a5008f 0x124297852d12ba 0x220c2a0802f110a)) (q (w 0x27b42dc85bf038a 0x76401a838913b6 0x8e40158dc5007e 0x11a01ac00f03ca) (w 0x16fc00a85410172 0x276c4f680a50b72 0xc2c51a8728808f 0xd4023838904fe)))) (q (q (q (w 0x76411c8dc5007e 0x21fa01ac02b001e 0x9b413d81c10232 0xb6c4c4838504c6) (w 0x8e401580350466 0x1ea015c00f03ca 0x2dc01ac9290596 0x221c216850105b6)) (q (w 0x8e4015886b1056 0x7940ff81fb03b2 0xd2015c00f03e2 0x9a4108403582a2) (w 0x6c21680350466 0x5ea00dc86b110e 0x202465a8553005e 0x4201ac42d1046))) (q (q (w 0xd465a820f01ce 0x6c0a8814f0296 0x7fc0f281f10056 0x10b40ec800f03f6) (w 0x27b465a80f2806b 0x21fc09080f113b6 0xfc016814d02a6 0x7c4015801b006a)) (q (w 0x76400781ff03ca 0x215c0a88076806b 0x7c4015801b006a 0x3e00781ff03ca) (w 0xaec349401b98ea 0x2c940d781cf1882 0x27c55a80c904aa 0xae01b8239046a))))))))) (q (q (q (q (q (q (q (q (w 0x16402d8c010c6d 0x1a54209802b02aa 0xae00d800f03b2 0x1b3408682b50631) (w 0x8e459b819f0caa 0x3c015827d0466 0x9544aa81fc8057 0xd61bd842b13b6)) (q (w 0x1b2c06f86a10e59 0x952023c2910366 0xd40238049983a 0xac07580ef0636) (w 0x3c01b81d90472 0x7c40ef88368057 0xd41308834806b 0xac0ef8076808f))) (q (q (w 0x1cb2015c01b005a 0x3cc1fd86a10dfe 0x12405181b9035e 0x59c40981eb0093) (w 0x7940f4880d00c6 0x5342ed800f03b2 0x524023803502a6 0x12201ac01b0056)) (q (w 0xfc09080f113b6 0x11c01a883710fe 0xac0a4814d02a6 0xae00781d90036) (w 0x281c44381e51095 0x1260a48151006b 0xdc0ff81c31251 0xd421683050092)))) (q (q (q (w 0x92a027c00f0056 0xc14027884903a6 0x3c01b8035085a 0xfea024c02b0092) (w 0x2c940d78729084a 0x95406481cf04ee 0x4f404f8ab50636 0x8e4024825b046a)) (q (w 0xde007803703b2 0x1260fc81ed10ad 0x12404e81df10d5 0xac0ab825b0093) (w 0x814425404f806e 0xac01b804f0566 0x6e00d80468057 0xcdc2bd81870389))) (q (q (w 0x1fc5ff895d1532 0xfc01684130d2a 0xac63a800703ca 0x2f3201bc1d9001e) (w 0x176c01b806303d6 0xde00d8195001e 0xfe0c880d703dd 0x204c0528209101a)) (q (w 0x65442581670402 0x95401a80a703b2 0x203c090803e808f 0x7fc41580a50412) (w 0x29c12a804703f6 0xd421682970252 0x76411c801b006e 0x27200dc00f0056))))) (q (q (q (q (w 0x29dc568882b03d2 0x165c54785c50a06 0x2c41ee89550266 0x124176809f0192) (w 0x96c0ab800703b2 0x8d40e582f305a6 0xac00d82ef0576 0x2b3c06f4035801e)) (q (w 0xa144aa85b90326 0x1c04f80c90162 0xaec169823504b6 0x77c016400785de) (w 0x96c0b9857f00ee 0x6c01a8007046a 0xb60ec800f0056 0x45c00c81df10fd))) (q (q (w 0xd4003802d023e 0x6c12d82350502 0x76411c800f0056 0x160414587fe800f) (w 0x66c3f982a11012 0x3e40182a11012 0x203a00dc6e10555 0x16040cd402b8e5e)) (q (w 0x13a427184ef06c6 0x197c018402d900e 0xb463f880c806b 0x13a427184ef039a) (w 0x80c40240379006 0x5a401888070e66 0x203c31d80370b3a 0x42c5e883071016)))) (q (q (q (w 0x6c3f9802d101a 0x118422f8465039a 0x201c277836308c6 0x6e40184e909c6) (w 0xf24101838b0fe5 0x201c399880502ba 0x6e00d88030216 0x24c18885c7040d)) (q (w 0x5741e4800f073a 0x6c61d8733100a 0x138c40384ef0bb6 0x12c00c400f89d2) (w 0x42c0af81d903e2 0x4b434e857f101a 0x11842bd8a0906fa 0x138c277836308c6))) (q (q (w 0x31e4402880309d2 0x3e403800f101e 0x8200dc1c700a5 0x107c118402d826a) (w 0xfe20f8c2e806f 0xb12023c239058d 0x18ec17240498aae 0x13e2be80d48097)) (q (w 0xc2020c5fb0081 0xcc40184055865e 0x1760d0803080b7 0xc202fc3390061) (w 0x196c01840638676 0x21632a803080f7 0xc2045c3910061 0xcf40184091842e)))))) (q (q (q (q (q (w 0x26e19280308127 0xc204bc0970061 0x1f40184087810e 0x2761ca803080fb) (w 0xc204fc2750061 0x94c01840a384f2 0x23e0478030814f 0xa1a018c27b0061)) (q (w 0x119418940b18512 0x3e4038463001e 0x2e649c80b78e5e 0x1c0ec80291009) (w 0x203403983e302c6 0x1ffc401812d0606 0x159c23184610af6 0x11d2014c65900f6))) (q (q (w 0x1ffc6ba80bb8afa 0x8541238618817f 0x3265e2880a818b 0xa423280d100fd) (w 0x16842458db0819f 0x36441498c7f0b5a 0x8ec4018bd7073e 0x19fc36086170a66)) (q (w 0x115c3f382c3066a 0x1fc007845f00e6 0xdf2067c029019e 0x13bc271800f1aee) (w 0xefc067880d09d2 0x32623080c9001e 0x117c03f80a700e9 0x192c06440758052)))) (q (q (q (w 0x3c22f80bf00ea 0x13a427784e308c2 0x2ec05c40298052 0xd427184e909de) (w 0x1d622f84610ffe 0x10a05cc0311009 0x28441c040438836 0x2fe084823e8177)) (q (w 0xdf2062c07b0189 0x2dc40780810afe 0x20627184ef09d2 0x3c12180bd1125) (w 0x1fca05bc081101a 0x2de05b80c98052 0x11941eb8bd10ffd 0x20440680b71016))) (q (q (w 0x191403a40b78192 0x118431740cf8fe6 0x324a068c4650d2a 0x1d205ec0bd0c12) (w 0x3fc05e860b08d6 0x204406800f019e 0xa601487f3016e 0x200a03ac08501a1)) (q (w 0xb440740298052 0x2024040880d005e 0x1ffa014c8030052 0x118c2bd402d991e) (w 0x20340b1812d08c2 0x15f41be40b78102 0xd1c22940bd8ffe 0x18c411822f04ae))))) (q (q (q (q (w 0x2f4039806f0122 0x3c05b8731100a 0x2de0148081101a 0x6441181850811) (w 0x20440681db03c6 0x60443f40bd8052 0x2f601480b7017a 0x642d88b430191)) (q (w 0x66040880d001e 0x19242998c6d199d 0x20440680c908d6 0x6405e80290122) (w 0xefc05b81d9005a 0xac00cc803001e 0x1014405400f801e 0x119422f80c50c86))) (q (q (w 0x3c40480010052 0x18ec03a880a8057 0x401587f306de 0x6401800f1012) (w 0x123402582731001 0x12ec178824916c6 0x414493400f80d6 0x2746b9402b97b6)) (q (w 0x21cc259890a805b 0xc540ec822502ca 0x12e1e7883302ae 0x2e6440385570af5) (w 0x12035c07d010e 0x9ba03ac54118c2 0x1b1c1a280650202 0x6dc0f88cb902ca)))) (q (q (q (w 0x55c18a890911d6 0xf32032c1950dce 0x17e111808b00be 0xc542b0859d13d9) (w 0x20cc02f81f302ae 0x55c18a816500de 0x3742a4807480bf 0x154052805100d6)) (q (w 0x223c49d81510012 0x17c0ec81e503fe 0x187c0cb806510e6 0x23ac1e78833095e) (w 0x1460828af88013 0xb0202ac17d03dd 0x133202fc05b0136 0x1b02032c097006a))) (q (q (w 0x151c33e806300f6 0xc40a9838680d7 0x1cc40d188e08063 0x1f6358831e80eb) (w 0x20603a8b8f1275 0x21e25f84c10ae5 0x15545a382c90762 0x2761e48bf51272)) (q (w 0x27604e84790591 0x19fc30b80870d81 0x24e42aa84d7014e 0xd34470806306be) (w 0x18e404e893b0e62 0x1904488864305ba 0x24e2043c081126a 0x18c677835f065a))))))) (q (q (q (q (q (q (w 0xbd449d807505ba 0x21c00e40758c72 0x25203ac8e100ea 0x1d4398893b010e) (w 0x206040893480eb 0x20203ac0750c86 0x1d603a89110c82 0x2472040c12d054d)) (q (w 0xd0402983610036 0xd4426e8453105e 0xe4c0a4841b105e 0x147c089401b8776) (w 0x8f4313862505d6 0x21ac04582670782 0x1b1c2d883830712 0xd842b083650682))) (q (q (w 0x24dc47c810b0e42 0x24d448e841b0776 0x3e443540878346 0x4b40a888871a0e) (w 0x68c49a86e7010e 0x14c20d801b1096 0xf0420f8ca08037 0x6e00d893a810f)) (q (w 0x8e40b580670701 0x2c2033c41b02da 0xcd4234832300b2 0x113401b806309ba) (w 0x67441540378836 0x16664e835d10d6 0x1b603682f702c9 0x212c04ec19d1056)))) (q (q (q (w 0x21ac1e88160814b 0x221c02c8131014a 0xbac51f80e303b2 0x24dc47c80b10572) (w 0xde202cc84b0346 0x21aa040cc9d0102 0x1644258081013a 0x10c03380370116)) (q (w 0xd2a02cc41b0346 0xcfc19a882b01c6 0x1b4040c1d908a2 0x19c01b808b0836) (w 0x1b60d180431096 0x2f6c12181c91239 0x1a4081837907f2 0x674036882a80d3))) (q (q (w 0x16401e806910d6 0x19c01b808b0102 0x6c20d80431096 0x11a00dc1a31276) (w 0xf60ea8023013e 0x31e403a801b0119 0x11e091893a8037 0x1c5c12e85030105)) (q (w 0x84c37b86810532 0x1aec01288fc80b3 0x23e449982371676 0x961e38935126e) (w 0xb0c01282f91239 0x32bc348807f089e 0x9637b831f168e 0x20c412182f91265))))) (q (q (q (q (w 0x21aa034c91d021e 0x9449c806905fa 0x24ec5fa88e1008e 0xc7c2278b46804b) (w 0x21ac5fa82fd1272 0xe3c38b40479276 0x82c21e406981da 0x10e40ef84031096)) (q (w 0x1b3c5c08887168e 0x1584488859d00d2 0xd041a283430112 0x242c65c810f08d6) (w 0x180402383c70222 0x1bdc49b88f91266 0x2e3c49a891d17ea 0x11e470893b012a))) (q (q (w 0xcac435869d0745 0x19ec1e482f900f6 0x24ec48e8025008e 0x2384398893b0246) (w 0x1a7418f401b8036 0x2fd402c825d16be 0x289446e402582ba 0x2584066885f0b3a)) (q (w 0xf24012815d17ea 0x162c09f8c60808f 0x3182034c1150956 0x29940828a4b08aa) (w 0x1604152406d8dce 0x2374034806d107e 0x155c18f869100d3 0x1b630f80cd10be)))) (q (q (q (w 0xd9c2558097099d 0x206516856480eb 0xe2203ac0750b02 0x292c07a83b3156e) (w 0x7dc03a883f024a 0x24c34880e306aa 0x1b0435b805b00be 0x1b9c31d861f0aae)) (q (w 0x217c08788e30bf6 0x322c46d407591ba 0x23740878075006a 0x2d7c34080590a06) (w 0x238c31d85fb00da 0x33442f859d008e 0x1a041ba408397ea 0x1a54042831f16be))) (q (q (w 0x2fd4199808311ca 0x662041c001008e 0x21418f8b5f0d02 0x1d2044cbf50d2a) (w 0x16a408780011afa 0x20203ac8dd10be 0x43c2d480750a8a 0xcac34e83a310be)) (q (w 0x16434088e517ea 0x4fc2bd407591ba 0x12ac5168c93107e 0x237438e8075006a) (w 0x155c5fa868100b2 0x217a03ac0890002 0xc7c0c5869100d2 0x18ec2fd807516be)))))) (q (q (q (q (q (w 0x1bdc041808911ca 0x238c000855717ea 0x289c46e4069808e 0x1b40c5803b10be) (w 0x32bc34e88e50bf6 0x191c5fa86f7063e 0x217a036c04711c6 0x1d646e8a2705fa)) (q (w 0x1a40368b5f00b2 0xda034c00117ea 0x2a94034406d8116 0x10bc20e40698dee) (w 0x79c085815f025a 0x12ac63040818dce 0x20e2aa84390292 0x20c41f808111b9))) (q (q (w 0x1a44472810710f6 0xc7c0ac8aa5015e 0x42040cbf50dee 0x31e45fa808100ea) (w 0xe400e8069008e 0x3b203ac01b0e66 0x84c02c80110472 0x11c5fa860100ea)) (q (w 0x1ccc01c801d00d2 0xd6202ccb8f0036 0x2374513885f019a 0x90c0a988930ce6) (w 0x217c17f873880d3 0x4c05c80b3005a 0x1a438e89f1001a 0x2fd44718b8f11ca)))) (q (q (q (w 0x1a6341807e805b 0x3340f0402d805a 0x2fd4023802d0b3a 0x94034899a805b) (w 0x31e446e802d0426 0x1ccc01c801d00b2 0x106c0ce40258036 0xb6085813b1066)) (q (w 0x1b4016804310a9 0x11e28683708087 0xca434e803f075e 0xc7c023801480b3) (w 0xf0402186950a72 0x1724099816b00b2 0x2154016806c808f 0x1cbc0218bf0805b))) (q (q (w 0x1af434a805982d6 0x1645f8406997e2 0x2c8c09c808480b3 0x1a5414786b9166a) (w 0x152c48c883300b2 0x1a639780690a8a 0x25742bd81470b15 0x54293844b0a7a)) (q (w 0x5203ac31f0d7a 0x1a403a869b065a 0x1cbc012819717e2 0xd1c58440698036) (w 0x1a5418f80150d0a 0x6f203acbf100b2 0x51c0da81270886 0xb84173819302ea))))) (q (q (q (q (w 0x1b2c36b86ff0af6 0x1c94395895d09ae 0x4c275869b094a 0x692006c1ad001a) (w 0xae401f8283094e 0x1a4006807500b2 0x945f88047032e 0x5aa006c01b0e5e)) (q (w 0x2fc400685390086 0x21c012801b0e5e 0x3600d802517e2 0x4e20d808b0061) (w 0x8451380e90099 0x1e451280528043 0x2fc4397800d10e6 0x945da801b004a))) (q (q (w 0x945da400d8036 0x1a5405840318036 0x20bc36b803f0e4e 0x215420d83770292) (w 0x19fc26b403f832e 0x20cc19f85510d82 0xb2021c6590276 0xc5a016c61f041a)) (q (w 0x21cc01689470ca6 0x10c4a180210486 0x860ab80530216 0x79c43981ad111d) (w 0x1cc0858165061e 0x19c1878270805b 0xfc0108919005a 0x945f8872f0062)))) (q (q (q (w 0x112a006c00d0036 0x2a340028cef0b16 0x1a540428bb7063e 0x1afa010c19700c6) (w 0x250a016c69b0896 0x2464339867d05f6 0xfe011806c8063 0x20cc1a4806f0376)) (q (w 0x1a7401886c10a96 0x4540168005151a 0x65c03189190b16 0xb60ab8021128e) (w 0x14031812f09ad 0xb40318cef065a 0x75402e81bc805b 0x1c9426b80e10dae))) (q (q (w 0xfa021c0910d36 0x20cc2a586bd0d3a 0x10c002803117ba 0x45448c894700c6) (w 0x2c8c2c58c93032e 0xb431c807b006a 0x2ea010c1570042 0x249a016c69d013e)) (q (w 0x2fc4006872f0042 0x21ca010c01b004a 0x18c05f8031944a 0x215405f892700f2) (w 0x34031802100a6 0x6c397802517e2 0x21405180a0801b 0x5400b80188037)))))))) (q (q (q (q (q (q (w 0x662de85b70022 0x144a010c1891241 0x119c2358be10546 0x63c17189e90ac6) (w 0x1a0c0df871d05fe 0x1fc5c084250092 0x1a7401d8961168e 0xc84061857f1412)) (q (w 0x6465186f7195e 0xe400e800d17ea 0x57c0f28326804b 0x1074243857b025a) (w 0x245442286e70216 0x2d450486911226 0x30c2bf8021004a 0x2584190803b0d9e))) (q (q (w 0x32bc34e80191946 0x3437b8a0917ea 0x1ae2012c039003a 0x6c04d85f918b2) (w 0x30200dc0850d32 0x334c0a183730612 0x128c072857f0ffa 0x10e63c88dc807f)) (q (w 0x258441f8a2d1925 0x11c10381a6808f 0xc8401d80c30afe 0x2fd465780191946) (w 0x2d1c37b8a09061a 0x940218039003a 0x151c5af4019801a 0x17b45998434804b)))) (q (q (q (w 0x2201cc57f00e2 0x21cc0ec804b0056 0xa6c41989ed194e 0x6442a800d062a) (w 0x16c36040098e62 0xae03f807b0cfe 0x155403781fb0431 0x151c2a980051066)) (q (w 0x8e402a403b8a66 0x20cc0d5823b00fe 0x3dc082887313da 0x1cc410a802b17b6) (w 0x3400c85f303b2 0x21cc4f688328087 0x2424006817101f6 0xbec16780190e62))) (q (q (w 0x1172023c5fb1a62 0x2f6c324801f1142 0x34c402082cf008e 0x10c4a185fb05f6) (w 0x242400685f303b2 0x1b9c00c87311232 0xee29f803a803f 0xe442a8009003e)) (q (w 0x844a3891907d6 0x2600c800d0e62 0x1c42f68b330049 0x2f6c015401f8afe) (w 0x9600685f303b2 0x14fc5af8555026d 0x1bc15f816503c6 0x942a38553103e))))) (q (q (q (q (w 0x340858d9911c6 0x1061ab80548073 0x41442f807f0472 0x9610a802501ee) (w 0x238c5dd870d0abd 0x644758025145a 0x236c41f80390c82 0xba40288250804b)) (q (w 0x237412783530066 0x12f2019c8db00de 0xedc1608033145a 0x33a434e86ad0d52) (w 0x155418f807d00de 0x151c2a98b5f103e 0xe401285330a7e 0x2394320801f107e))) (q (q (w 0x3400488dd11b6 0x16fc20b80048013 0x2c03880310442 0x1cc42ce800d0afe) (w 0xc542b0401f8032 0x21ca012c7310032 0x3dc08281ef04aa 0x8e41ab82b902ca)) (q (w 0xac039807f000e 0x1e00c8731042a 0x1a018c2591231 0x215401280310076) (w 0x8448c83eb003e 0x167400c800d0e62 0x28940a040078012 0x5fa00fc00d0afe)))) (q (q (q (w 0xd5c30d40258a7e 0x33ec36c855f145a 0x2d7c00f85070a1a 0x15fc03880e1004a) (w 0x64004859d001a 0x1fa00fc00711ba 0x1c9407b86d70082 0x16746ed869b0ac2)) (q (w 0x3441f80a9042a 0x20fc00c88eb08b2 0x1c46e801f14fa 0x2003c0090b3a) (w 0x172a004c839133a 0x26d4685847b0106 0xd40328097093e 0x8840bb854d0afa))) (q (q (w 0x43c47e8942803f 0x1cc4010800b10e6 0x7c0bb80090442 0x323c651857d01a6) (w 0x2e0068019000e 0x5dc004812b11c5 0x47c02780008063 0x23ac06380310132)) (q (w 0x2400f800b11ba 0x323c2be817701a6 0x3400c80071946 0x345b38ca28013) (w 0x2e00c8731062a 0x35541a9847d0001 0x15f432c807f1856 0x1a6c1de401f801a)))))) (q (q (q (q (q (w 0x16fc2dc800507fe 0x17ec15b40319946 0x7c0af8943025a 0x4143738c8f03b2) (w 0x2154006803110e6 0xac1f640318032 0x251c00580310c86 0x1c2a687310042)) (q (w 0x2e004800d0032 0x8600680a91945 0x40478d7d1a15 0x127c42f81051aaa) (w 0xd4276846d1bb6 0x328c2ce854d0afa 0xc646e8019001a 0x41440f822510bd))) (q (q (w 0x4b45ba815f06ba 0x238c2fd8031056e 0x3464781d9003e 0x7e46e883f0dce) (w 0x7c321802b020d 0x2374472883f0042 0x1c2a680090016 0x1cc41804007801a)) (q (w 0x640068007032e 0x1904246800e800f 0x240c00240098bf6 0x28d2005c64d051a) (w 0x6c02f862f057a 0x1bfc3698695010a 0x141108a98801f 0x43c2bf802510e6)))) (q (q (q (w 0x28a40cb8927062a 0x109c0f7401b924e 0x7e16c82d70a26 0x1fc34286bd07ba) (w 0x1bfc36b80ab0e56 0x2c8c59a800f0036 0x1a540058943195e 0x104c48c8927032e)) (q (w 0x342a38731000e 0x36c43940218032 0x13403980210b7e 0x250c59a800f0036) (w 0x32bc34a800b1646 0x1cc448c8927032e 0x64003800d0826 0x128c5fe86368017))) (q (q (w 0x1cac369800b000a 0x104c0cb8caf12ba 0x1cc400c80070d2a 0x15c51880fc800b) (w 0x14005c54d0ca6 0x160038695001a 0x7a007c64d1205 0x1fc34286bd05aa)) (q (w 0x1842f6857f0196 0xc0465786d70156 0x1a540078547000a 0xd6a00dc00d000e) (w 0x1af4095800307ba 0x16746ed850d10be 0x3c51688e30036 0x23ac2098b5f0a8e))))) (q (w 0x1a54055872b11ba 0x32bc37f86d700c2 0x64003800d000a 0xfc013857a8007) (w 0xc044ae80030946 0x140038695001a 0x3400386950016 0x7))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9798992004),(1,192),(4,3800484190580187349017),(6,224),(8,119860593524869),(9,118210453102632),(10,119860593524871),(11,119860593524883),(12,253),(14,1753174),(17,106115557081140),(20,80273342496821),(22,104465954103336),(23,15100207189),(27,126456790745272),(30,106115556081704),(34,15101075528),(36,1035946125621264531),(51,12953550900),(53,1031448023484866600),(59,123709420699676),(63,172),(69,12953526312),(86,126458938441830),(142,1130533264211607716),(173,15436791927),(212,109414159106183),(232,106115557187636),(294,391842306719981593),(306,1135011021691519029),(309,123708011643037),(334,138001461330070),(401,869295894830612630),(406,1794241),(467,1013428127618572441),(489,8486470657790193090694),(529,7121298993149788815517),(532,1581233),(622,12953534641),(861,60480052568102),(1350,130857454641328),(1362,2048193),(1374,56630687875094),(1386,126457259827241),(1510,1892542),(1626,1695934),(1659,1049465172316979241),(1708,85765463941141)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1968572 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x1a2c12f847f0239 0x1e1138422800b 0x5c00a80110001 0xc8c0968abc8003) (w 0x2b41328335091a 0xdc1358453003a 0x641c9822d074e 0x32d40008547008a)) (q (w 0x34001832d0836 0x213c35d884c8017 0x3c6ac815e801f 0x1a441c0812d04ce) (w 0x4c39586d707a6 0x1ac045800b154a 0xcb420d8cb50002 0x3e0ec8003001a))) (q (q (w 0xbc441824d108d 0x86c007801d00ee 0x22c0168453000e 0x2c001800d0836) (w 0x54c0d4857a800f 0x1b0467b80050052 0x1b5436b807f0d0a 0x42a38aa50092)) (q (w 0x16196841b196a 0x4b4133829d1549 0x1af43488abd0c52 0x211c004891f0cfa) (w 0x2b4017848d11e2 0x2b54002801d02b6 0x42a38045000e 0xc196841b196a)))) (q (q (w 0xc214800b001a 0x1af433e8cf6800b 0x8c26e869d151a 0x1403381d1007a) (w 0x106c65a80010a8e 0x2f340068003065a 0xa000c0030836 0x400684af008a)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h28 h41 h44 h58 h60 h64 h81 h91 h106 h111 h120 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1968572 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R u1 Z3 1),(R u1 Z3 1)⟩,Z797,Z1551,(R Z2537 u81 81)⟩,⟨⟨Z175,Z3969,Z175,Z175⟩,(R u91 Z980 91),(R Z1760 u106 106),(R u120 Z2793 120)⟩,⟨⟨Z470,Z4089,Z470,Z470⟩,(R u85 Z1156 85),(R u101 Z1932 101),(R u121 Z3150 121)⟩,⟨(R Z643 u5 5),(R (R u91 Z1389 91) u123 123),Z2258,Z3495⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3904,(R u1 Z42 1),(R u1 Z42 1)⟩,Z816,(R u127 Z1589 127),Z2610⟩,⟨⟨(R Z272 u5 5),Z4001,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1037,Z1801,(R u127 Z2849 127)⟩,⟨⟨Z502,(R Z4117 u106 106),Z502,Z502⟩,Z1213,(R u37 Z1971 37),(R Z3210 u128 128)⟩,⟨Z687,(R u21 Z1452 21),Z2335,Z3559⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3926,(R u1 Z91 1),(R u1 Z91 1)⟩,Z897,Z1635,(R u60 Z2655 60)⟩,⟨⟨(R Z347 u69 69),Z4035,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1855,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u91 Z544 91),Z4143,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1235,Z2046,Z3323⟩,⟨Z735,Z1507,Z2371,Z3645⟩⟩,⟨⟨⟨Z146,Z3947,Z146,Z146⟩,Z929,(R u101 (R u65 Z1698 65) 101),(R Z2697 u124 124)⟩,⟨⟨(R u1 Z408 1),Z4070,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1109 85),(R u101 Z1889 101),(R u121 Z2977 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3415⟩,⟨Z781,Z1532,Z2439,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3869,(R u1 Z10 1),(R u1 Z10 1)⟩,Z804,(R (R Z1575 u27 27) u63 63),Z2560⟩,⟨⟨Z180,Z3973,Z180,Z180⟩,Z989,Z1770,Z2797⟩,⟨⟨Z474,Z4099,Z474,Z474⟩,(R u85 Z1167 85),(R u101 Z1937 101),Z3166⟩,⟨Z648,(R (R u91 Z1393 91) u123 123),(R (R Z2273 u106 106) u124 124),Z3501⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3908,(R u65 Z62 65),(R u65 Z62 65)⟩,Z820,(R u91 Z1596 91),(R Z2619 u179 179)⟩,⟨⟨Z291,Z4017,Z291,Z291⟩,Z1041,Z1813,(R u120 Z2888 120)⟩,⟨⟨(R Z510 u106 106),Z4124,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u120 Z1217 120),(R u101 Z1987 101),(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128)⟩,⟨Z700,(R u21 Z1464 21),Z2342,Z3603⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3930,(R u1 Z103 1),(R u1 Z103 1)⟩,Z903,Z1646,Z2663⟩,⟨⟨Z372,(R Z4039 u106 106),Z372,Z372⟩,(R u21 Z1080 21),Z1867,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u185 185)⟩,⟨⟨(R u91 Z548 91),Z4158,(R u91 Z548 91),(R u91 Z548 91)⟩,(R Z1256 u27 27),Z2052,Z3328⟩,⟨Z743,Z1513,(R Z2378 u106 106),Z3663⟩⟩,⟨⟨⟨Z155,Z3951,Z155,Z155⟩,Z942,Z1723,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R (R Z429 u41 41) u137 137),Z4074,(R (R Z429 u41 41) u137 137),(R (R Z429 u41 41) u137 137)⟩,Z1128,(R u101 Z1894 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z596,Z1328,Z2188,Z3425⟩,⟨Z785,Z1538,Z2474,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3892,(R u65 Z23 65),(R u65 Z23 65)⟩,Z808,(R u91 Z1580 91),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z184,Z3981,Z184,Z184⟩,(R (R Z1011 u28 28) u148 148),Z1782,Z2806⟩,⟨⟨Z479,Z4105,Z479,Z479⟩,Z1182,(R u101 Z1941 101),(R u64 Z3174 64)⟩,⟨(R Z669 u69 69),(R u91 Z1425 91),(R u37 Z2284 37),Z3517⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3912,(R u65 Z67 65),(R u65 Z67 65)⟩,Z824,Z1606,(R Z2642 u123 123)⟩,⟨⟨Z317,Z4022,Z317,Z317⟩,(R u21 Z1049 21),Z1819,(R u120 Z2895 120)⟩,⟨⟨Z517,Z4131,Z517,Z517⟩,(R u120 Z1221 120),(R Z2009 u111 111),(R u64 (R u60 Z3277 60) 64)⟩,⟨Z719,(R u85 Z1482 85),Z2348,Z3612⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3934,(R u65 Z118 65),(R u65 Z118 65)⟩,Z921,(R Z1656 u128 128),Z2677⟩,⟨⟨(R Z378 u136 136),Z4043,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u21 Z1085 21),(R u37 Z1873 37),(R u121 Z2934 121)⟩,⟨(R u91 Z557 91),(R u121 (R u91 Z1274 91) 121),(R u120 Z2056 120),Z3359⟩,⟨Z771,Z1519,Z2387,Z3670⟩⟩,⟨⟨⟨Z160,Z3955,Z160,Z160⟩,(R Z960 u27 27),Z1729,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z447 65),(R Z4081 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1132 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z3112 57)⟩,⟨Z613,Z1337,Z2205,Z3445⟩,⟨Z789,Z1542,(R (R Z2484 u111 111) u128 128),Z3773⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3898,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z812,(R u91 Z1585 91),Z2591⟩,⟨⟨Z190,Z3993,Z190,Z190⟩,Z1022,Z1796,(R u120 Z2839 120)⟩,⟨⟨Z491,Z4112,Z491,Z491⟩,Z1193,(R u37 Z1960 37),(R Z3206 u128 128)⟩,⟨Z678,Z1432,(R u101 Z2320 101),Z3525⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3920,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R u1 Z849 1) 21),(R u64 Z1622 64),Z2647⟩,⟨⟨Z333,Z4026,Z333,Z333⟩,(R u85 Z1060 85),(R (R Z1842 u44 44) u164 164),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z530,Z4136,Z530,Z530⟩,Z1225,(R Z2035 u56 56),Z3318⟩,⟨Z723,Z1496,Z2359,Z3637⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3941,(R u65 Z128 65),(R u65 Z128 65)⟩,Z925,(R u37 (R u1 Z1666 1) 37),(R u120 Z2685 120)⟩,⟨⟨Z403,Z4066,Z403,Z403⟩,(R u85 Z1105 85),(R u37 Z1879 37),(R u121 Z2942 121)⟩,⟨Z566,Z1294,(R u121 Z2109 121),Z3384⟩,⟨Z777,Z1525,(R Z2406 u63 63),Z3743⟩⟩,⟨⟨⟨Z165,Z3964,Z165,Z165⟩,Z969,Z1750,(R Z2777 u56 56)⟩,⟨⟨Z460,Z4085,Z460,Z460⟩,(R u21 Z1142 21),(R u37 Z1910 37),(R u121 Z3137 121)⟩,⟨Z617,(R u91 Z1372 91),(R (R Z2221 u111 111) u123 123),Z3475⟩,⟨Z793,Z1546,Z2488,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,Z800,Z1553,Z2541⟩,⟨⟨Z176,(R Z3970 u106 106),Z176,Z176⟩,Z981,(R Z1762 u106 106),(R u120 Z2794 120)⟩,⟨⟨Z471,Z4090,Z471,Z471⟩,(R u85 Z1157 85),(R u101 Z1933 101),Z3158⟩,⟨(R Z644 u5 5),(R (R u91 Z1390 91) u123 123),Z2267,Z3496⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3905,(R u1 Z43 1),(R u1 Z43 1)⟩,Z817,(R u91 Z1591 91),(R Z2615 u179 179)⟩,⟨⟨Z284,Z4003,Z284,Z284⟩,Z1038,Z1808,(R u127 Z2850 127)⟩,⟨⟨(R Z507 u106 106),(R Z4118 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,Z1214,(R u37 Z1972 37),(R u127 Z3252 127)⟩,⟨Z689,(R u21 Z1456 21),Z2336,Z3560⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3927,(R u1 Z92 1),(R u1 Z92 1)⟩,Z898,Z1638,(R u60 Z2656 60)⟩,⟨⟨(R Z349 u69 69),Z4036,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1076,Z1857,(R u57 Z2923 57)⟩,⟨⟨Z545,Z4146,Z545,Z545⟩,(R u57 Z1242 57),Z2048,Z3325⟩,⟨Z736,Z1510,Z2375,Z3647⟩⟩,⟨⟨⟨Z149,Z3948,Z149,Z149⟩,(R Z930 u81 81),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u1 Z411 1),Z4071,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1110 85),(R u101 Z1890 101),(R u121 Z2979 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3417⟩,⟨Z782,Z1533,(R u64 Z2445 64),Z3752⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3870,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z805,(R (R Z1576 u27 27) u63 63),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z181,Z3974,Z181,Z181⟩,Z990,Z1771,Z2798⟩,⟨⟨Z475,Z4100,Z475,Z475⟩,(R u85 Z1168 85),(R u101 Z1938 101),Z3168⟩,⟨Z651,(R u91 Z1421 91),(R (R Z2275 u106 106) u124 124),Z3503⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3909,(R u65 Z63 65),(R u65 Z63 65)⟩,Z821,(R u127 (R u91 Z1597 91) 127),Z2627⟩,⟨⟨(R Z296 u69 69),Z4019,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1044 21),Z1814,(R u120 Z2889 120)⟩,⟨⟨(R Z511 u106 106),Z4125,(R Z511 u106 106),(R Z511 u106 106)⟩,(R u120 Z1218 120),(R u101 Z1996 101),(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128)⟩,⟨Z702,(R u21 Z1467 21),Z2345,Z3604⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3931,(R u1 Z104 1),(R u1 Z104 1)⟩,Z904,Z1653,(R u60 Z2667 60)⟩,⟨⟨(R Z375 u136 136),Z4040,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u21 Z1081 21),Z1868,(R u121 Z2931 121)⟩,⟨⟨(R u91 Z550 91),Z4159,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u121 (R u91 Z1265 91) 121),(R u120 Z2053 120),Z3351⟩,⟨(R Z745 u143 143),Z1514,(R Z2380 u106 106),Z3665⟩⟩,⟨⟨⟨Z156,Z3952,Z156,Z156⟩,Z943,Z1726,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z434 65),Z4077,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1129,(R u101 Z1895 101),(R u57 Z3013 57)⟩,⟨Z598,Z1334,(R (R (R Z2191 u41 41) u44 44) u171 171),Z3427⟩,⟨Z786,Z1539,Z2479,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3895,(R u65 Z25 65),(R u65 Z25 65)⟩,Z809,Z1582,Z2588⟩,⟨⟨Z185,Z3983,Z185,Z185⟩,(R (R Z1013 u28 28) u148 148),Z1785,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z480,Z4106,Z480,Z480⟩,Z1187,Z1957,Z3178⟩,⟨(R Z670 u69 69),(R u91 Z1426 91),(R u37 Z2290 37),Z3519⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3916,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 (R u1 Z836 1) 21),Z1609,(R Z2644 u123 123)⟩,⟨⟨(R Z323 u5 5),(R Z4023 u106 106),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1050 21),Z1822,(R u120 Z2897 120)⟩,⟨⟨Z519,Z4133,Z519,Z519⟩,Z1222,Z2011,(R u64 (R u60 Z3283 60) 64)⟩,⟨Z720,(R u85 Z1487 85),Z2353,Z3613⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3935,(R u65 Z125 65),(R u65 Z125 65)⟩,Z922,(R Z1657 u128 128),(R u120 Z2679 120)⟩,⟨⟨Z385,Z4044,Z385,Z385⟩,(R Z1102 u150 150),(R u37 Z1875 37),(R u121 Z2939 121)⟩,⟨(R u91 Z558 91),(R u121 (R u91 Z1277 91) 121),(R u120 Z2057 120),Z3372⟩,⟨(R Z772 u111 111),Z1520,Z2389,Z3690⟩⟩,⟨⟨⟨Z161,Z3959,Z161,Z161⟩,(R Z962 u27 27),Z1732,Z2753⟩,⟨⟨(R u65 Z450 65),(R Z4082 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1133 21),Z1905,(R u57 Z3124 57)⟩,⟨Z614,Z1338,(R (R Z2217 u111 111) u123 123),Z3449⟩,⟨Z790,Z1543,(R (R Z2485 u111 111) u128 128),Z3774⟩⟩⟩,⟨⟨⟨⟨Z35,Z3900,Z35,Z35⟩,Z813,(R u127 (R u91 Z1586 91) 127),Z2592⟩,⟨⟨Z191,(R Z3995 u106 106),Z191,Z191⟩,Z1023,Z1797,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z496,(R Z4114 u106 106),Z496,Z496⟩,Z1194,(R u37 Z1961 37),(R Z3207 u128 128)⟩,⟨Z681,Z1434,(R Z2325 u111 111),Z3546⟩⟩,⟨⟨⟨Z87,Z3922,Z87,Z87⟩,Z883,(R u64 Z1626 64),(R u60 Z2649 60)⟩,⟨⟨Z334,Z4027,Z334,Z334⟩,(R u85 Z1062 85),(R (R Z1843 u44 44) u164 164),(R u120 Z2908 120)⟩,⟨⟨(R Z533 u27 27),Z4139,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u120 Z1226 120),Z2042,Z3319⟩,⟨Z724,Z1500,Z2365,Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3943,(R u65 Z129 65),(R u65 Z129 65)⟩,Z926,(R u37 (R u1 Z1672 1) 37),(R u120 Z2686 120)⟩,⟨⟨Z404,Z4067,Z404,Z404⟩,(R u85 Z1106 85),(R u37 Z1882 37),(R u121 Z2943 121)⟩,⟨Z567,Z1296,(R Z2112 u106 106),Z3385⟩,⟨Z778,Z1527,Z2435,Z3746⟩⟩,⟨⟨⟨Z172,Z3966,Z172,Z172⟩,(R u91 Z970 91),Z1751,(R u120 Z2790 120)⟩,⟨⟨Z463,Z4086,Z463,Z463⟩,(R u21 Z1144 21),(R u37 Z1911 37),(R u121 Z3138 121)⟩,⟨Z619,(R u91 Z1373 91),(R (R Z2222 u111 111) u123 123),Z3488⟩,⟨Z794,Z1547,(R u57 Z2490 57),Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,Z801,Z1556,Z2547⟩,⟨⟨Z178,Z3971,Z178,Z178⟩,(R u91 Z982 91),(R Z1763 u106 106),(R u120 Z2795 120)⟩,⟨⟨Z472,Z4092,Z472,Z472⟩,(R u85 Z1159 85),(R u101 Z1934 101),(R u64 Z3161 64)⟩,⟨Z645,(R (R u91 Z1391 91) u123 123),(R (R Z2270 u106 106) u124 124),Z3498⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3906,(R u1 Z44 1),(R u1 Z44 1)⟩,Z818,(R u127 (R u91 Z1592 91) 127),(R Z2616 u179 179)⟩,⟨⟨Z287,Z4006,Z287,Z287⟩,Z1039,Z1809,(R u127 Z2852 127)⟩,⟨⟨(R Z508 u106 106),(R Z4119 u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,(R u120 Z1215 120),(R u37 Z1973 37),(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128)⟩,⟨(R Z692 u142 142),(R u21 Z1458 21),Z2340,Z3598⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3928,(R u1 Z101 1),(R u1 Z101 1)⟩,Z899,Z1643,(R u60 Z2661 60)⟩,⟨⟨(R Z352 u69 69),Z4037,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1077 21),Z1865,(R u57 Z2925 57)⟩,⟨⟨(R u91 Z546 91),Z4148,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u57 Z1245 57),(R u120 Z2049 120),Z3326⟩,⟨Z741,Z1511,(R Z2376 u106 106),Z3651⟩⟩,⟨⟨⟨Z150,Z3949,Z150,Z150⟩,(R Z932 u81 81),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u1 Z414 1),Z4072,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1111 85),(R u101 Z1891 101),(R u121 Z2981 121)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3418⟩,⟨Z783,Z1536,(R u64 Z2451 64),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3871,(R u65 Z19 65),(R u65 Z19 65)⟩,Z806,(R (R Z1578 u27 27) u63 63),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z182,Z3975,Z182,Z182⟩,Z992,Z1773,Z2799⟩,⟨⟨Z477,(R Z4103 u106 106),Z477,Z477⟩,(R u85 Z1170 85),(R u101 Z1939 101),(R u64 Z3172 64)⟩,⟨Z654,(R u91 Z1422 91),Z2276,Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3910,(R u65 Z64 65),(R u65 Z64 65)⟩,Z822,(R u127 (R u91 Z1598 91) 127),Z2639⟩,⟨⟨Z305,Z4020,Z305,Z305⟩,(R u21 Z1046 21),Z1817,(R u120 Z2891 120)⟩,⟨⟨Z512,Z4126,Z512,Z512⟩,Z1219,(R u101 Z1997 101),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨Z707,(R u85 Z1475 85),Z2346,Z3608⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3932,(R u65 Z116 65),(R u65 Z116 65)⟩,Z908,(R Z1654 u128 128),(R u120 Z2674 120)⟩,⟨⟨(R Z376 u136 136),Z4041,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u21 Z1082 21),Z1869,(R u121 Z2932 121)⟩,⟨(R u91 Z554 91),(R u121 Z1268 121),(R u120 Z2054 120),Z3352⟩,⟨(R Z748 u143 143),Z1517,(R Z2381 u106 106),Z3666⟩⟩,⟨⟨⟨Z158,Z3953,Z158,Z158⟩,Z946,Z1727,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z441 65),Z4079,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1130 21),(R u101 Z1896 101),Z3105⟩,⟨Z604,Z1335,(R (R (R Z2193 u41 41) u44 44) u171 171),Z3428⟩,⟨Z787,Z1540,(R (R Z2482 u111 111) u128 128),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3896,(R u65 Z27 65),(R u65 Z27 65)⟩,Z810,(R u127 Z1583 127),Z2589⟩,⟨⟨Z186,Z3987,Z186,Z186⟩,(R (R Z1014 u28 28) u148 148),Z1787,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z486,Z4107,Z486,Z486⟩,Z1188,Z1958,(R (R Z3183 u58 58) u190 190)⟩,⟨Z671,(R u91 Z1428 91),(R (R Z2299 u41 41) u173 173),Z3521⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3918,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R u1 Z842 1) 21),Z1620,(R Z2645 u123 123)⟩,⟨⟨(R Z326 u5 5),Z4024,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1057 21),(R (R Z1839 u44 44) u164 164),(R u120 Z2901 120)⟩,⟨⟨Z521,Z4134,Z521,Z521⟩,(R u120 Z1223 120),Z2029,(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩,⟨Z721,(R u85 Z1488 85),Z2354,Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3938,(R u65 Z126 65),(R u65 Z126 65)⟩,Z923,(R Z1658 u128 128),(R u120 Z2680 120)⟩,⟨⟨Z400,Z4048,Z400,Z400⟩,(R u85 Z1103 85),(R u37 Z1876 37),(R u121 Z2940 121)⟩,⟨Z560,(R u121 Z1280 121),(R u121 Z2102 121),Z3375⟩,⟨(R Z773 u111 111),Z1521,Z2395,Z3696⟩⟩,⟨⟨⟨Z163,Z3961,Z163,Z163⟩,(R u91 Z967 91),Z1734,Z2771⟩,⟨⟨Z455,Z4083,Z455,Z455⟩,(R u21 Z1140 21),(R u37 Z1906 37),(R Z3129 u63 63)⟩,⟨Z615,Z1339,(R (R Z2219 u111 111) u123 123),Z3470⟩,⟨Z791,Z1544,(R (R Z2486 u111 111) u128 128),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3901,(R u1 Z37 1),(R u1 Z37 1)⟩,Z814,Z1587,Z2593⟩,⟨⟨Z261,Z3997,Z261,Z261⟩,Z1024,Z1799,(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z497,(R Z4115 u106 106),Z497,Z497⟩,Z1199,(R u37 Z1969 37),(R Z3208 u128 128)⟩,⟨Z683,Z1437,Z2329,Z3547⟩⟩,⟨⟨⟨Z88,Z3923,Z88,Z88⟩,Z894,(R (R Z1627 u28 28) u160 160),Z2650⟩,⟨⟨Z335,Z4028,Z335,Z335⟩,(R u85 Z1064 85),(R (R Z1844 u44 44) u164 164),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u91 Z541 91),Z4141,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u120 Z1227 120),(R u120 Z2043 120),Z3321⟩,⟨Z728,Z1501,Z2369,Z3641⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3944,(R u65 Z130 65),(R u65 Z130 65)⟩,Z927,(R u37 (R u1 Z1678 1) 37),Z2689⟩,⟨⟨Z405,(R Z4068 u106 106),Z405,Z405⟩,(R u85 Z1107 85),(R u37 Z1885 37),(R u121 Z2944 121)⟩,⟨Z576,Z1305,Z2135,Z3390⟩,⟨Z779,Z1529,Z2437,Z3747⟩⟩,⟨⟨⟨Z173,Z3967,Z173,Z173⟩,(R u91 Z971 91),Z1754,(R u120 Z2791 120)⟩,⟨⟨Z466,Z4087,Z466,Z466⟩,(R u21 Z1145 21),(R u37 Z1912 37),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z621,(R u91 Z1375 91),Z2254,Z3489⟩,⟨Z795,Z1548,Z2511,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,Z803,Z1561,Z2551⟩,⟨⟨Z179,Z3972,Z179,Z179⟩,(R Z985 u81 81),Z1765,Z2796⟩,⟨⟨Z473,Z4093,Z473,Z473⟩,(R u85 Z1166 85),(R u101 Z1936 101),(R u64 Z3162 64)⟩,⟨Z647,(R (R u91 Z1392 91) u123 123),(R (R Z2272 u106 106) u124 124),Z3500⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3907 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,Z819,(R u127 Z1595 127),(R Z2618 u179 179)⟩,⟨⟨Z288,Z4013,Z288,Z288⟩,Z1040,Z1811,(R u120 Z2886 120)⟩,⟨⟨(R Z509 u106 106),(R Z4122 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,Z1216,(R u101 Z1985 101),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨(R Z695 u142 142),(R u21 Z1462 21),Z2341,Z3601⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3929 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,Z901,Z1644,(R u60 Z2662 60)⟩,⟨⟨Z353,Z4038,Z353,Z353⟩,(R u21 Z1078 21),Z1866,(R u57 Z2927 57)⟩,⟨⟨Z547,Z4152,Z547,Z547⟩,(R u57 Z1254 57),(R u120 Z2051 120),Z3327⟩,⟨Z742,Z1512,(R Z2377 u106 106),Z3661⟩⟩,⟨⟨⟨Z151,(R Z3950 u106 106),Z151,Z151⟩,Z936,Z1712,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u1 Z420 1),Z4073,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1112 85),(R u101 Z1892 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z592,Z1325,Z2170,Z3424⟩,⟨Z784,Z1537,(R (R Z2457 u44 44) u176 176),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3872,(R u65 Z21 65),(R u65 Z21 65)⟩,Z807,(R (R Z1579 u27 27) u63 63),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z183,Z3979,Z183,Z183⟩,Z1001,Z1774,Z2804⟩,⟨⟨Z478,Z4104,Z478,Z478⟩,(R u85 Z1171 85),(R u101 Z1940 101),(R u64 Z3173 64)⟩,⟨(R Z665 u69 69),(R u91 Z1423 91),(R u37 Z2278 37),Z3506⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3911,(R u65 Z65 65),(R u65 Z65 65)⟩,Z823,(R u127 Z1599 127),(R Z2641 u123 123)⟩,⟨⟨Z308,Z4021,Z308,Z308⟩,(R u21 Z1048 21),Z1818,(R u120 Z2892 120)⟩,⟨⟨Z516,Z4128,Z516,Z516⟩,Z1220,(R u101 Z2000 101),(R u64 (R u60 Z3276 60) 64)⟩,⟨Z718,(R u85 Z1481 85),Z2347,Z3609⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3933,(R u65 Z117 65),(R u65 Z117 65)⟩,Z920,(R Z1655 u128 128),Z2676⟩,⟨⟨(R Z377 u136 136),Z4042,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u21 Z1083 21),Z1870,(R u121 Z2933 121)⟩,⟨(R u91 Z555 91),(R u121 Z1271 121),Z2055,Z3353⟩,⟨Z751,Z1518,Z2383,Z3668⟩⟩,⟨⟨⟨Z159,Z3954,Z159,Z159⟩,(R Z957 u27 27),Z1728,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z443 65),Z4080,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1131 21),(R u101 Z1898 101),(R u57 Z3111 57)⟩,⟨Z612,Z1336,(R (R (R Z2194 u41 41) u44 44) u171 171),Z3430⟩,⟨Z788,Z1541,(R Z2483 u111 111),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3897,(R u65 Z32 65),(R u65 Z32 65)⟩,Z811,(R u91 Z1584 91),Z2590⟩,⟨⟨Z187,Z3990,Z187,Z187⟩,(R (R Z1015 u28 28) u148 148),Z1788,(R u120 Z2838 120)⟩,⟨⟨Z488,Z4108,Z488,Z488⟩,Z1190,(R u37 Z1959 37),(R Z3205 u128 128)⟩,⟨Z677,Z1431,(R u101 Z2311 101),Z3524⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3919,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 (R u1 Z847 1) 21),(R u64 Z1621 64),(R Z2646 u123 123)⟩,⟨⟨Z331,Z4025,Z331,Z331⟩,(R u21 (R Z1059 u5 5) 21),(R (R Z1840 u44 44) u164 164),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z525,Z4135,Z525,Z525⟩,(R u120 Z1224 120),(R Z2034 u56 56),Z3317⟩,⟨Z722,(R u85 Z1493 85),Z2358,Z3635⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3940,(R u65 Z127 65),(R u65 Z127 65)⟩,Z924,Z1659,Z2683⟩,⟨⟨Z401,Z4065,Z401,Z401⟩,(R u85 Z1104 85),(R u37 Z1878 37),(R u121 Z2941 121)⟩,⟨Z565,Z1288,(R u121 Z2106 121),Z3376⟩,⟨(R Z775 u111 111),Z1524,Z2400,Z3742⟩⟩,⟨⟨⟨Z164,Z3963,Z164,Z164⟩,Z968,Z1735,(R Z2776 u56 56)⟩,⟨⟨Z459,Z4084,Z459,Z459⟩,(R u21 Z1141 21),(R u37 Z1907 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨Z616,Z1340,(R Z2220 u123 123),Z3471⟩,⟨Z792,Z1545,(R Z2487 u128 128),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3903,(R u1 Z39 1),(R u1 Z39 1)⟩,Z815,(R u127 Z1588 127),Z2594⟩,⟨⟨(R Z270 u5 5),Z3999,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1036,Z1800,(R u120 Z2842 120)⟩,⟨⟨Z499,(R Z4116 u106 106),Z499,Z499⟩,(R Z1206 u56 56),(R u37 Z1970 37),Z3209⟩,⟨Z684,(R Z1446 u124 124),Z2330,Z3553⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3925,(R u1 Z90 1),(R u1 Z90 1)⟩,Z896,Z1634,Z2651⟩,⟨⟨Z336,Z4032,Z336,Z336⟩,(R u85 Z1066 85),Z1845,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z542,Z4142,Z542,Z542⟩,(R u120 Z1228 120),(R u120 Z2045 120),Z3322⟩,⟨Z731,Z1503,Z2370,Z3644⟩⟩,⟨⟨⟨Z141,Z3946,Z141,Z141⟩,Z928,(R u101 (R u65 Z1692 65) 101),(R u120 Z2692 120)⟩,⟨⟨Z406,Z4069,Z406,Z406⟩,(R u85 Z1108 85),(R u37 (R Z1888 u5 5) 37),(R (R u121 Z2945 121) u123 123)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3412⟩,⟨Z780,Z1530,(R u64 Z2438 64),Z3749⟩⟩,⟨⟨⟨Z174,Z3968,Z174,Z174⟩,(R u91 Z979 91),Z1757,(R u120 Z2792 120)⟩,⟨⟨Z469,Z4088,Z469,Z469⟩,(R Z1154 u151 151),(R u37 Z1913 37),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z622,(R u91 Z1384 91),Z2256,Z3493⟩,⟨Z796,Z1550,(R u121 Z2516 121),Z3823⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
