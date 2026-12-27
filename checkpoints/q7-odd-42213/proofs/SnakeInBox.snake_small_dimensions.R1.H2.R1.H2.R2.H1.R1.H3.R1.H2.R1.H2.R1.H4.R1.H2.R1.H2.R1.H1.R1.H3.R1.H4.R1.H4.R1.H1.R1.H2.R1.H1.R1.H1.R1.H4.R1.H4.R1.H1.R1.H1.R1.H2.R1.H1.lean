import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912449571) (lf 57349) (lf 57349)) (lf 1417261) (lf 7449862223) (lf 7315726385)) (node (node (lf 11342585993) (lf 876611) (lf 11342585993) (lf 11342585993)) (lf 12550856883) (lf 1108007568553951430) (lf 17114833147)) (node (lf 10738630792) (lf 139100905971885) (lf 15101321431) (lf 3326229)) (node (lf 125905692565637) (lf 15503909063) (lf 8781695141208057757862) (lf 3318163))) (node (node (node (lf 1335443) (lf 138549740404776) (lf 1335443) (lf 1335443)) (lf 15906218125) (lf 12396644407632502292496) (lf 549504032302579762)) (node (node (lf 927837190414786694) (lf 125358687682646) (lf 927837190414786694) (lf 927837190414786694)) (lf 1098981675319459988) (lf 14832853147) (lf 141304224653501)) (node (lf 6241624085) (lf 17114325179) (lf 53332555735073) (lf 3162407)) (node (lf 88859811084653856798556166) (lf 1044949476048404616) (lf 128108608659625) (lf 3195259))) (node (node (node (lf 13221601413) (lf 12214362166) (lf 13221601413) (lf 13221601413)) (lf 16040583343) (lf 14430150867) (lf 9224480056518695862450)) (node (node (lf 3422740499) (lf 139653278580836) (lf 3422740499) (lf 3422740499)) (lf 1107989974220161190) (lf 6510321741) (lf 572024230268092478)) (node (lf 1297089473536073744) (lf 565315) (lf 1859683) (lf 3326259)) (node (lf 22542605918217) (lf 1794253) (lf 7315693613) (lf 125353990062096))) (node (node (node (lf 13355835527) (lf 15301640256) (lf 13355835527) (lf 13355835527)) (lf 4362477585) (lf 1098999269653364932) (lf 7986798647)) (node (lf 14295408787) (lf 4362575931) (lf 1135030266232471756) (lf 3195139)) (node (lf 55528357437477) (lf 15369674949) (lf 8707908163813707907236) (lf 3293511)) (node (lf 1044931881915941000) (lf 14027432133) (lf 7449927727) (lf 1335363)))) (node (node (node (node (lf 286727) (lf 98967321215016) (lf 286727) (lf 286727)) (lf 4094009381) (lf 16040730831) (lf 60480387940400)) (node (node (lf 3020038157) (lf 16913031292) (lf 3020038157) (lf 3020038157)) (lf 33538661834789) (lf 135254830145734) (lf 17114816699)) (node (lf 14698111123) (lf 35738356244535) (lf 140202699612375) (lf 3293463)) (node (lf 8412526037914533249156) (lf 127007486173319) (lf 1908841) (lf 3228003))) (node (node (node (lf 2483101701) (lf 12080144436) (lf 2483101701) (lf 2483101701)) (lf 7449485359) (lf 15101206733) (lf 2007251)) (node (node (lf 2951695242168969052172) (lf 138552827412566) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 30239992635415) (lf 9224371956933029675162) (lf 9445872513900345000124)) (node (lf 12819112091) (lf 17114325167) (lf 53332622835744) (lf 3309863)) (node (lf 127005338443943) (lf 647245) (lf 1925227) (lf 3342715))) (node (node (node (lf 7231862348606289805445) (lf 123157516910646) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26941189333009) (lf 14430134419) (lf 16443547861)) (node (node (lf 14161240211) (lf 139653412798566) (lf 14161240211) (lf 14161240211)) (lf 8254890043) (lf 8389369941) (lf 9445881521099734106334)) (node (lf 15100813457) (lf 1614019) (lf 1876069) (lf 3309887)) (node (lf 468400752277356552) (lf 1925327) (lf 68726792429645) (lf 138548129792016))) (node (node (node (lf 1188959098322862084) (lf 16912449600) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 97318457409704) (lf 9003002017000365523092) (lf 17114783927)) (node (lf 14295670933) (lf 8389107771) (lf 53332690001999) (lf 3293443)) (node (lf 29140078338053) (lf 125907840311429) (lf 1892455) (lf 3244363)) (node (lf 876603) (lf 15906480325) (lf 69826438291503) (lf 14362001443)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087604776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12685025453) (lf 13893165199) (lf 974931)) (node (node (lf 1216014783430647814) (lf 123159530176596) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 29140413874196) (lf 6241869907) (lf 68727664902236)) (node (lf 4093911067) (lf 69823350956079) (lf 14967038159) (lf 3326235)) (node (lf 25841275035655) (lf 15637995717) (lf 860263) (lf 3342701))) (node (node (node (lf 4630683653) (lf 123157382692916) (lf 4630683653) (lf 4630683653)) (lf 4058562945784431820814) (lf 1008921229322190992) (lf 2023635)) (node (node (lf 7674566190327676371080) (lf 15033262176) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 531458844581576726) (lf 6510321755) (lf 2089087)) (node (lf 122058542678170) (lf 35738356162593) (lf 123709890896033) (lf 3244331)) (node (lf 127005875364007) (lf 647235) (lf 1007723) (lf 98965710602256))) (node (node (node (lf 4764803079) (lf 15772074038) (lf 4764803079) (lf 4764803079)) (lf 35737416605737) (lf 51132995510293) (lf 1040503)) (node (node (lf 5704425491) (lf 17047576702) (lf 5704425491) (lf 5704425491)) (lf 8254873627) (lf 139103053766869) (lf 9445881518900173848766)) (node (lf 417827) (lf 1613893) (lf 59930162274341) (lf 3195205)) (node (lf 128104984289447) (lf 1679437) (lf 139104127590573) (lf 12080021539))) (node (node (node (lf 11342520455) (lf 14362001475) (lf 11342520455) (lf 11342520455)) (lf 3959857203) (lf 52232641470487) (lf 2056315)) (node (lf 47832446984199) (lf 4362575917) (lf 69825364418639) (lf 3178761)) (node (lf 88255274414894044026257412) (lf 56630687948871) (lf 4353927054535982596166) (lf 3178833)) (node (lf 1532077) (lf 8707854109071898083468) (lf 131407143362735) (lf 15301640227)))) (node (node (node (node (lf 1597573) (lf 125355600674856) (lf 1597573) (lf 1597573)) (lf 11611185293) (lf 1712209) (lf 1007667)) (node (node (lf 13892722831) (lf 15772319828) (lf 13892722831) (lf 13892722831)) (lf 1098981675319574692) (lf 8255135771) (lf 68726725247036)) (node (lf 6241394709) (lf 11732696719620923932718) (lf 1843297) (lf 3227941)) (node (lf 56627600613383) (lf 15638077637) (lf 7047258153) (lf 3342703))) (node (node (node (lf 11074084997) (lf 15772057652) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 5704933395) (lf 2056371)) (node (node (lf 1204243) (lf 126459138850916) (lf 1204243) (lf 1204243)) (lf 1107989974220161190) (lf 53332555767885) (lf 69826438225983)) (node (lf 4362346513) (lf 292768064666468384) (lf 1153045214564941984) (lf 3211569)) (node (lf 8486285992611741450374) (lf 876635) (lf 2056427) (lf 13087408144))) (node (node (node (lf 9597689991) (lf 1597504) (lf 9597689991) (lf 9597689991)) (lf 4362477613) (lf 50583239688212) (lf 8523800679)) (node (lf 5704687637) (lf 16845889723) (lf 139103053717709) (lf 17249059040)) (node (lf 1466531) (lf 11953940561512599404548) (lf 486445941139210276) (lf 3162439)) (node (lf 1044931881915957412) (lf 6241755205) (lf 1135037413930401964) (lf 524323))) (node (node (node (lf 9731907717) (lf 15301640259) (lf 9731907717) (lf 9731907717)) (lf 92484965266054652776169490) (lf 531476438915366934) (lf 8523833435)) (node (lf 10738630792) (lf 68723570810925) (lf 140202833862875) (lf 3326221)) (node (lf 99517145063557) (lf 12027736546106338197510) (lf 4353927053985891008550) (lf 3162463)) (node (lf 1925295) (lf 7449747535) (lf 1144045712696787118) (lf 876579))))) (node (node (node (node (node (lf 155653) (lf 16912769148) (lf 155653) (lf 155653)) (lf 3288703013) (lf 6375989263) (lf 7315529777)) (node (node (lf 1187977) (lf 1925187) (lf 1187977) (lf 1187977)) (lf 12282388627) (lf 122060220809414) (lf 16980599003)) (node (lf 1269787) (lf 103916332548268) (lf 140202833862863) (lf 3211543)) (node (lf 125906229436549) (lf 14430036103) (lf 9076843046387410583718) (lf 3342687))) (node (node (node (lf 1597587) (lf 139649252048936) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 15101206735) (lf 2023669)) (node (node (lf 1187857) (lf 126458199326806) (lf 1187857) (lf 1187857)) (lf 1499191) (lf 14967070875) (lf 141304224522429)) (node (lf 270233571573268492) (lf 12819292335) (lf 53332622934096) (lf 3211559)) (node (lf 88859811120685952352403462) (lf 127556637982856) (lf 15638257833) (lf 3219847))) (node (node (node (lf 11074183301) (lf 13087719478) (lf 11074183301) (lf 11074183301)) (lf 16040452239) (lf 14698586323) (lf 16980549861)) (node (node (lf 3025491222364862709779) (lf 15435915366) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1531963) (lf 8389402717) (lf 572022031244836926)) (node (lf 1319057) (lf 581699) (lf 6913040483) (lf 3162431)) (node (lf 468400752277372964) (lf 1925325) (lf 8389501005) (lf 126453501706256))) (node (node (node (lf 13356032135) (lf 15435874368) (lf 13356032135) (lf 13356032135)) (lf 91880723694654925561987088) (lf 990909030104334484) (lf 7986667575)) (node (lf 117110136283283) (lf 68723839311931) (lf 1826911) (lf 3227907)) (node (lf 29139809902597) (lf 14295801989) (lf 9003056068993060733092) (lf 3342663)) (node (lf 385069) (lf 14832771277) (lf 8523735119) (lf 1597603)))) (node (node (node (node (lf 548871) (lf 100066832859176) (lf 548871) (lf 548871)) (lf 7315234853) (lf 14027448463) (lf 60480119504944)) (node (node (lf 9887797121270329483268) (lf 17046683715) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 33538661720085) (lf 1108007568553951430) (lf 2072701)) (node (lf 14698373275) (lf 69823350956091) (lf 14967070935) (lf 3326231)) (node (lf 8412526040113556504708) (lf 127008023044231) (lf 7047274597) (lf 3309923))) (node (node (node (lf 4630585349) (lf 13087703092) (lf 4630585349) (lf 4630585349)) (lf 4228243495) (lf 14027432081) (lf 2007219)) (node (node (lf 114908697059465) (lf 139652339056726) (lf 114908697059465) (lf 114908697059465)) (lf 34638307581975) (lf 1810525) (lf 9445872513899808129212)) (node (lf 12819112079) (lf 1144019321196298414) (lf 53332488618016) (lf 3326247)) (node (lf 100616656707719) (lf 630851) (lf 893035) (lf 9663963152))) (node (node (node (lf 1105927) (lf 125356540198966) (lf 1105927) (lf 1105927)) (lf 3288719401) (lf 14698569875) (lf 16443547829)) (node (node (lf 945853788618653843) (lf 16912449643) (lf 945853788618653843) (lf 945853788618653843)) (lf 4228341811) (lf 8389369933) (lf 9445881521099734106302)) (node (lf 1335331) (lf 1630403) (lf 59930162520133) (lf 3326271)) (node (lf 97318121824421) (lf 1794243) (lf 68726792429613) (lf 139647641436176))) (node (node (node (lf 9731907719) (lf 17046683712) (lf 9731907719) (lf 9731907719)) (lf 97318457409680) (lf 1098999269653250196) (lf 16577781975)) (node (lf 117110136283269) (lf 35738221977645) (lf 69825498701911) (lf 3318163)) (node (lf 55528894341157) (lf 125908377182341) (lf 61029808365639) (lf 3260747)) (node (lf 10994736881380318609442) (lf 13758931085) (lf 110621361574202983892762670) (lf 14362632278)))) (node (node (node (node (lf 1106053) (lf 116559507521576) (lf 1106053) (lf 1106053)) (lf 11879686285) (lf 16040845519) (lf 974899)) (node (node (lf 9731956871) (lf 125358553464916) (lf 9731956871) (lf 9731956871)) (lf 32988905898004) (lf 8255152219) (lf 68727664902204)) (node (lf 4093861909) (lf 69823216705591) (lf 17114587351) (lf 3211553)) (node (lf 56628003282983) (lf 13356277897) (lf 7047274537) (lf 3211631))) (node (node (node (lf 4630814725) (lf 125356405981236) (lf 4630814725) (lf 4630814725)) (lf 11879702695) (lf 1728595) (lf 2023603)) (node (node (lf 7674638247921714299016) (lf 15772418144) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 531454995955236886) (lf 68725718605909) (lf 69827243663455)) (node (lf 122058542678158) (lf 292768064666468384) (lf 141302345474209) (lf 3260715)) (node (lf 127005338427527) (lf 745551) (lf 1941739) (lf 100065222246416))) (node (node (node (lf 2617434119) (lf 138550679928886) (lf 2617434119) (lf 2617434119)) (lf 26941055115281) (lf 50583239802948) (lf 974951)) (node (node (lf 46732801122323) (lf 139654889193596) (lf 46732801122323) (lf 46732801122323)) (lf 12819341499) (lf 123709890928845) (lf 9408965512754617893054)) (node (lf 811043) (lf 55531042086981) (lf 486445941139456068) (lf 3227973)) (node (lf 128104984289445) (lf 5436448837) (lf 130307497500845) (lf 12080930868))) (node (node (node (lf 1122439) (lf 14362894422) (lf 1122439) (lf 1122439)) (lf 3557187603) (lf 52232641372183) (lf 8523849851)) (node (lf 1252030384766599174) (lf 68723839311917) (lf 12913288357932669026382) (lf 3293449)) (node (lf 99517413531813) (lf 56630151012359) (lf 4353927054535982596134) (lf 3211601)) (node (lf 1925293) (lf 1695823) (lf 140203773255855) (lf 15302156388)))) (node (node (node (node (lf 1204359) (lf 126455112319016) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 6510223439) (lf 811091)) (node (node (lf 11745222791) (lf 138552693194836) (lf 11745222791) (lf 11745222791)) (lf 1098981675319574676) (lf 4501428942933745877018) (lf 141304224768221)) (node (lf 6241624097) (lf 11732696719070832541742) (lf 53332690051153) (lf 3260709)) (node (lf 56628540203047) (lf 14027366537) (lf 7047258153) (lf 3252619))) (node (node (node (lf 13221568645) (lf 138550545711156) (lf 13221568645) (lf 13221568645)) (lf 11745419407) (lf 6107619411) (lf 1859795)) (node (node (lf 1543675923) (lf 15301697636) (lf 1543675923) (lf 1543675923)) (lf 135252682399922) (lf 68725987057749) (lf 572024230805094494)) (node (lf 6509830161) (lf 35738289045536) (lf 9445746397716005126304) (lf 3227955)) (node (lf 8486322024707295297670) (lf 12175328519692063703106) (lf 1941613) (lf 116557896908816))) (node (node (node (lf 11208302727) (lf 14227767360) (lf 11208302727) (lf 11208302727)) (lf 35737416572945) (lf 121510330785941) (lf 8523800663)) (node (lf 46732801122309) (lf 9224227824150620029082) (lf 1008927827197329612) (lf 17249042656)) (node (lf 1859747) (lf 14295867589) (lf 130307497435301) (lf 3211591)) (node (lf 8560081976655523119240) (lf 7315497029) (lf 1957999) (lf 1335360))) (node (node (node (lf 11342520453) (lf 15302418532) (lf 11342520453) (lf 11342520453)) (lf 12282405043) (lf 531472590289027094) (lf 8523833403)) (node (lf 1310868) (lf 8389107765) (lf 15101321435) (lf 3211535)) (node (lf 125906229469349) (lf 14430101703) (lf 131407143297191) (lf 3211615)) (node (lf 1532067) (lf 6375989319) (lf 7449976913) (lf 1925155))))) (node (node (node (node (node (lf 548869) (lf 17046683683) (lf 548869) (lf 548869)) (lf 4094042157) (lf 14027448519) (lf 60480388137040)) (node (node (lf 11342585993) (lf 1925315) (lf 11342585993) (lf 11342585993)) (lf 12550824083) (lf 135254830145746) (lf 16980598971)) (node (lf 1270064576834265106) (lf 138551150198956) (lf 15101321423) (lf 3227927)) (node (lf 6641602578041397330052) (lf 15503777927) (lf 9076870068535266164902) (lf 3162467))) (node (node (node (lf 873787397950718084) (lf 100067638165556) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719399) (lf 14027448465) (lf 2056437)) (node (node (lf 44533509398541) (lf 14362173526) (lf 44533509398541) (lf 44533509398541)) (lf 34638307680295) (lf 14698569883) (lf 9445872513900345131228)) (node (lf 414348759649124364) (lf 140200551833775) (lf 436900847076114464) (lf 3227943)) (node (lf 100617059377319) (lf 127557309087880) (lf 15638241449) (lf 3277179))) (node (node (node (lf 13221666949) (lf 116560447045686) (lf 13221666949) (lf 13221666949)) (lf 1450033) (lf 14295916691) (lf 16980549845)) (node (node (lf 10403094675) (lf 15772467302) (lf 10403094675) (lf 10403094675)) (lf 4228358203) (lf 68725718556749) (lf 141304358887647)) (node (lf 1843361) (lf 680003) (lf 106993846205060452603936802) (lf 3211583)) (node (lf 468396903785332744) (lf 1695939) (lf 8389500973) (lf 9664552976))) (node (node (node (lf 891803995215036551) (lf 876608) (lf 891803995215036551) (lf 891803995215036551)) (lf 97318390276241) (lf 1098999269653364884) (lf 17114783975)) (node (lf 12147925125) (lf 4094124085) (lf 53332690034775) (lf 3252619)) (node (lf 55528894308389) (lf 15369543813) (lf 9003074083391570215076) (lf 3162443)) (node (lf 483373) (lf 15906513101) (lf 8523735087) (lf 14227767331)))) (node (node (node (node (lf 286739) (lf 11274813480) (lf 286739) (lf 286739)) (lf 7315365933) (lf 14966972615) (lf 59380607877168)) (node (node (lf 112161729912964) (lf 17047249022) (lf 112161729912964) (lf 112161729912964)) (lf 32988906012708) (lf 1794139) (lf 68727732019293)) (node (lf 119859250946194) (lf 35738356211759) (lf 17114587355) (lf 3244315)) (node (lf 1368103) (lf 8486466157489704943750) (lf 7047274597) (lf 3342691))) (node (node (node (lf 4630618117) (lf 116560312827956) (lf 4630618117) (lf 4630618117)) (lf 7449468967) (lf 123709085556881) (lf 2056439)) (node (node (lf 114910844690577) (lf 125359358771296) (lf 114910844690577) (lf 114910844690577)) (lf 279253416822489110) (lf 53332555817045) (lf 9335178535360133824700)) (node (lf 14966841505) (lf 35738356260913) (lf 123710025212065) (lf 3162411)) (node (lf 127005875314855) (lf 745549) (lf 909419) (lf 10939924496))) (node (node (node (lf 1543577607) (lf 126456051843126) (lf 1543577607) (lf 1543577607)) (lf 35737416622097) (lf 8043744303020015894674) (lf 16443416757)) (node (node (lf 1220629) (lf 16913358972) (lf 1220629) (lf 1220629)) (lf 4228341787) (lf 123709890978005) (lf 9445881521099733975230)) (node (lf 303139) (lf 1728707) (lf 59930162520101) (lf 3350935)) (node (lf 128104447402149) (lf 1925339) (lf 110016824868412175078228012) (lf 11274616867))) (node (node (node (lf 92918464454791) (lf 14227767363) (lf 92918464454791) (lf 92918464454791)) (lf 1466419) (lf 1761367) (lf 16577781943)) (node (lf 954862087049461892) (lf 4362575925) (lf 69825498701903) (lf 3326211)) (node (lf 55528894275589) (lf 8412670172895966150788) (lf 56631493189671) (lf 3293515)) (node (lf 1433773) (lf 15906611405) (lf 140203773452495) (lf 15033172003)))) (node (node (node (node (lf 1204357) (lf 117659019165736) (lf 1204357) (lf 1204357)) (lf 15906250925) (lf 16040714383) (lf 1007715)) (node (node (lf 113809185431687) (lf 126458065109076) (lf 113809185431687) (lf 113809185431687)) (lf 99517816152213) (lf 6376087635) (lf 68727664771132)) (node (lf 6241624091) (lf 69823216672815) (lf 17114587343) (lf 3178789)) (node (lf 30239321546759) (lf 15638077639) (lf 7047274537) (lf 3285391))) (node (node (node (lf 9463472261) (lf 126455917625396) (lf 9463472261) (lf 9463472261)) (lf 12819243183) (lf 5839167571) (lf 2056419)) (node (node (lf 7674638256168252850316) (lf 138553498501216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 531458844581478422) (lf 6241869909) (lf 69827243532351)) (node (lf 122058542629006) (lf 35738289143856) (lf 1153045214564942032) (lf 3309867)) (node (lf 127005875298439) (lf 876623) (lf 1958123) (lf 9664200720))) (node (node (node (lf 4764917767) (lf 139650191573046) (lf 4764917767) (lf 4764917767)) (lf 3288703017) (lf 50583239802900) (lf 974935)) (node (lf 3556941829) (lf 12685107355) (lf 139103322218709) (lf 141304359002337)) (node (lf 1351843) (lf 55531042021381) (lf 486445941139456036) (lf 3293509)) (node (lf 128104447385737) (lf 6241787981) (lf 139104127393965) (lf 12214255651))) (node (node (node (lf 11342520455) (lf 15033172035) (lf 11342520455) (lf 11342520455)) (lf 3959873587) (lf 531476438915366982) (lf 8389615707)) (node (lf 1252047976952643590) (lf 8389140541) (lf 12913288357382577635406) (lf 3326217)) (node (lf 95119098552453) (lf 56630687883271) (lf 4353900032388126785574) (lf 3293521)) (node (lf 1433763) (lf 5436465223) (lf 1144045712696983758) (lf 15435874339)))) (node (node (node (node (lf 1335431) (lf 11275165736) (lf 1335431) (lf 1335431)) (lf 12684992653) (lf 6510223437) (lf 811059)) (node (node (lf 13892706439) (lf 139652204838996) (lf 13892706439) (lf 13892706439)) (lf 1098977826827436180) (lf 14967087323) (lf 139105067180253)) (node (lf 4093812749) (lf 12819325111) (lf 53332690051105) (lf 3309861)) (node (lf 56628540137479) (lf 127557309087940) (lf 860201) (lf 3162491))) (node (node (node (lf 10000375941) (lf 139650057355316) (lf 10000375941) (lf 10000375941)) (lf 16040452263) (lf 5839151123) (lf 1859763)) (node (node (lf 3422724115) (lf 15772450916) (lf 3422724115) (lf 3422724115)) (lf 135252212596902) (lf 6510321749) (lf 572024230805094462)) (node (lf 6510092321) (lf 35738154827808) (lf 1153045214564843680) (lf 3277107)) (node (lf 1384489) (lf 1695949) (lf 8389501029) (lf 117657408552976))) (node (node (node (lf 13355786375) (lf 14362001472) (lf 13355786375) (lf 13355786375)) (lf 4362477609) (lf 117112149942421) (lf 8523800631)) (node (lf 10182981059645083369476) (lf 1548349) (lf 1135030266232520916) (lf 3162371)) (node (lf 1351717) (lf 15369609413) (lf 9003074085041039229124) (lf 3227975)) (node (lf 1044928033423917192) (lf 5167947789) (lf 8523735143) (lf 548899))) (node (node (node (lf 1122437) (lf 15435874371) (lf 1122437) (lf 1122437)) (lf 12550840499) (lf 531476438915268630) (lf 8255135803)) (node (lf 1212552) (lf 8389107757) (lf 123710025162959) (lf 3244303)) (node (lf 125905424130181) (lf 15503843527) (lf 9076870068535266394310) (lf 3277151)) (node (lf 1925307) (lf 7449731143) (lf 7449976881) (lf 1335403))))) (node (node (node (node (node (lf 155655) (lf 17046986878) (lf 155655) (lf 155655)) (lf 7315267629) (lf 14966989007) (lf 60480388137008)) (node (node (lf 1384585) (lf 16912449603) (lf 1384585) (lf 1384585)) (lf 1482805) (lf 135254360342726) (lf 17114816731)) (node (lf 12550627475) (lf 1564735) (lf 17114603743) (lf 3277079)) (node (lf 8412490009117514285188) (lf 127008023109831) (lf 9076870067985174806694) (lf 3195235))) (node (node (node (lf 1409359877) (lf 12080119860) (lf 1409359877) (lf 1409359877)) (lf 4228259887) (lf 123709085573265) (lf 2007267)) (node (node (lf 26940249612297) (lf 15772336214) (lf 26940249612297) (lf 26940249612297)) (lf 34638307680279) (lf 16846119067) (lf 9445872513900345131196)) (node (lf 414364153214615564) (lf 17114325175) (lf 53332622934048) (lf 3260711)) (node (lf 96218610196615) (lf 127557309071496) (lf 128108541542568) (lf 3309947))) (node (node (node (lf 13221798021) (lf 117659958689846) (lf 13221798021) (lf 13221798021)) (lf 35737416622121) (lf 14698602707) (lf 16980549813)) (node (node (lf 14161191059) (lf 138553901154406) (lf 14161191059) (lf 14161191059)) (lf 4094124083) (lf 6241820749) (lf 140204578824383)) (node (lf 15100813457) (lf 811075) (lf 15504023779) (lf 3277119)) (node (lf 468400752277372936) (lf 1794255) (lf 7315497005) (lf 15771762704))) (node (node (node (lf 1122313) (lf 1925184) (lf 1122313) (lf 1122313)) (lf 797232803100295312) (lf 1098995421161226388) (lf 17114783959)) (node (lf 14295408773) (lf 68723570860085) (lf 69825498701915) (lf 3260675)) (node (lf 55528088969221) (lf 125908377247941) (lf 9003074085041038983332) (lf 3195211)) (node (lf 483375) (lf 14832738501) (lf 69826438291535) (lf 14228414548)))) (node (node (node (node (lf 548883) (lf 11274838056) (lf 548883) (lf 548883)) (lf 11879686309) (lf 16040714439) (lf 1007735)) (node (node (lf 1216014781417381894) (lf 117661971955796) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 32988906012692) (lf 6376104027) (lf 68726792364093)) (node (lf 2214813717) (lf 69823350956087) (lf 140202699579599) (lf 3277083)) (node (lf 30239724216359) (lf 14027382981) (lf 57731273498665) (lf 3309933))) (node (node (node (lf 2483200005) (lf 117659824472116) (lf 2483200005) (lf 2483200005)) (lf 7449600047) (lf 15101206673) (lf 2023651)) (node (node (lf 6493974569610265067656) (lf 126458870415456) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 531458844581576742) (lf 68725987057755) (lf 9445872510601273245884)) (node (lf 122056529363086) (lf 35738356260897) (lf 123710025113761) (lf 3195179)) (node (lf 127004935774343) (lf 876621) (lf 876643) (lf 92368640737296))) (node (node (node (lf 2617319431) (lf 12214689846) (lf 2617319431) (lf 2617319431)) (lf 4362477615) (lf 1744981) (lf 2023543)) (node (node (lf 3556941843) (lf 17046683755) (lf 3556941843) (lf 3556941843)) (lf 8254906427) (lf 139103322218715) (lf 9445881521099197104318)) (node (lf 319523) (lf 1859779) (lf 55531981545509) (lf 3178821)) (node (lf 97318121824393) (lf 1053962173398220994) (lf 139104127590605) (lf 11275624488))) (node (node (node (lf 9731907719) (lf 14228676692) (lf 9731907719) (lf 9731907719)) (lf 3691421747) (lf 52232641470535) (lf 16577650871)) (node (lf 47832446984211) (lf 68723839311925) (lf 69825364451415) (lf 3350935)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 61029808136231) (lf 3342667)) (node (lf 1417379) (lf 14832738445) (lf 140203773452463) (lf 15033720928)))) (node (node (node (node (lf 1335429) (lf 123156577386536) (lf 1335429) (lf 1335429)) (lf 12684992677) (lf 8781650092566125265038) (lf 1007699)) (node (node (lf 11745239183) (lf 14227955796) (lf 11745239183) (lf 11745239183)) (lf 846776247694688404) (lf 8255168603) (lf 563017030879117372)) (node (lf 4093911061) (lf 11732417495893935570990) (lf 9371954918371161194702) (lf 3195173)) (node (lf 56628540153895) (lf 15637995657) (lf 860261) (lf 3309935))) (node (node (node (lf 10000343173) (lf 12080472116) (lf 10000343173) (lf 10000343173)) (lf 16040468655) (lf 6107603027) (lf 2056403)) (node (node (lf 7674638256168252850312) (lf 139653010145376) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 104465887019174) (lf 8389369947) (lf 69826975227999)) (node (lf 1318945) (lf 35738289143840) (lf 1013431976714698912) (lf 3326251)) (node (lf 6715398561535624495238) (lf 745539) (lf 1925347) (lf 9664225296))) (node (node (node (lf 4765048839) (lf 548928) (lf 4765048839) (lf 4765048839)) (lf 35737416605713) (lf 46734747664404) (lf 974903)) (node (lf 5704425477) (lf 12819325083) (lf 139103322218701) (lf 17249059068)) (node (lf 1368227) (lf 11953868503918561476612) (lf 468429893160960036) (lf 3342661)) (node (lf 792726454291169416) (lf 7315529805) (lf 1067481769849749676) (lf 12215148598))) (node (node (node (lf 9731907717) (lf 15033983072) (lf 9731907717) (lf 9731907717)) (lf 3691405331) (lf 423386199232135190) (lf 8389615675)) (node (lf 10738630792) (lf 4094074925) (lf 123710025195735) (lf 3178765)) (node (lf 125905692598437) (lf 12027664488512300269574) (lf 4353927054535982366758) (lf 3277139)) (node (lf 1532079) (lf 6376005711) (lf 1076488969238724782) (lf 15436374118)))) (node (node (node (node (lf 1597575) (lf 15771959336) (lf 1597575) (lf 1597575)) (lf 15906349229) (lf 6510223377) (lf 679987)) (node (node (lf 13892968591) (lf 123159664394326) (lf 13892968591) (lf 13892968591)) (lf 9002857884217955877012) (lf 14832853203) (lf 141304224653533)) (node (lf 6241296397) (lf 140200551866551) (lf 53332689952801) (lf 3326245)) (node (lf 88858040197222780681601030) (lf 114362498449544) (lf 15638257893) (lf 3187075))) (node (node (node (lf 11074117765) (lf 12214337590) (lf 11074117765) (lf 11074117765)) (lf 12819226767) (lf 102157552558725185994768402) (lf 1728691)) (node (node (lf 5570207763) (lf 138553766936676) (lf 5570207763) (lf 5570207763)) (lf 135252682399910) (lf 68725987057741) (lf 572024230804963390)) (node (lf 53330676293649) (lf 1597507) (lf 1153045214430625952) (lf 3309875)) (node (lf 26940786663461) (lf 1679555) (lf 7315693645) (lf 123154966773776))) (node (node (node (lf 11208351879) (lf 15033172032) (lf 11208351879) (lf 11208351879)) (lf 3288670225) (lf 121510330671253) (lf 7986798679)) (node (lf 12147925139) (lf 35738222026805) (lf 1135030266232520908) (lf 3187075)) (node (lf 29140078370853) (lf 13758931077) (lf 9003074085041039229092) (lf 3260743)) (node (lf 1044931881915957384) (lf 7315628109) (lf 7449927759) (lf 1597475))) (node (node (node (lf 11342520453) (lf 15436636262) (lf 11342520453) (lf 11342520453)) (lf 12148170899) (lf 122609976631495) (lf 114248139091603012690067514)) (node (lf 1310856) (lf 139100906021045) (lf 140202833862871) (lf 3178773)) (node (lf 125906229502117) (lf 13893165191) (lf 9076870068535266394278) (lf 3293535)) (node (lf 1053944579064430754) (lf 5302181903) (lf 7449747505) (lf 1925283))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x213233fc5b10cfd 0x18cc15f48d58b22 0x18ac15042b7856e 0x9ec15d4297852e) (w 0xafe33986be8543 0x114a46bc43508f1 0x1afa46cc6910c2e 0xe8246dc6110c2e)) (q (w 0x184423b48dd8b46 0x1894355447788fa 0x143c240447d8d5e 0x189c2b346ab8cce) (w 0x63c15745618ac2 0x1cc40b781eb062a 0x1b8c36f86e50e2a 0x159e32e80110dba))) (q (q (w 0x15fa357c2430141 0x1af246fc6330c7a 0x25405948e18bba 0x1b22471c3cf011a) (w 0xac2472c6310c6e 0x13ec1e748e78c32 0x187c23c48e98a0a 0x18a423148eb8c26)) (q (w 0x18dc232446388d6 0xac2235c6450d4a 0x1a0435248ed84de 0x10d422a48ef8c8a) (w 0x23ce333848491e3 0x122247ac6730d29 0xdec241c4830c62 0xd8c233448989fa)))) (q (q (q (w 0x1e5439348f781d6 0x23e60a280fe8e4f 0x119247dc5430ae1 0x1e8c3b348fd81d2) (w 0x240634086a891ff 0x1aa2481c14501f1 0x241636a86810602 0x217a483c5910c15)) (q (w 0xada484c0ff028a 0xc9c15d490b864e 0x1694430490d8cd2 0x16942ae490f901a) (w 0x19ac0d685829223 0xe042c149138702 0x12641688104922b 0x12661c0848685a3))) (q (q (w 0xa4248bc6730d75 0x1404242491984de 0x247630b86ba9237 0x118248fc4bd08b1) (w 0x1a04353492186b6 0x23f632688fc9247 0x5cc0bd88bd03fd 0xe0c241492582aa)) (q (w 0x24a618786be924f 0x22b2480c6d51201 0x194435e492b8b1a 0x24be38180f2925b) (w 0x118a498c70301e9 0xc1c19d493386b6 0x12ac2dd86ac926b 0x204c0748808926f))))) (q (q (q (q (w 0x24ee28984829273 0x24f641280e91089 0x20b2375c6eb0e11 0x3a444e47098c8a) (w 0x191c384493f907a 0x250632886be8e13 0x1db24a1c5dd120d 0x7ac1dd87350f02)) (q (w 0x38c13f829a928b 0x25261c18024928f 0x1cda4a5c3070575 0x119239bc1eb0dde) (w 0x19a415d494d8882 0x254646d8474929f 0x115a4a9c1ab056d 0xa0c15d4955886a))) (q (q (w 0x256630e855692af 0x1c124adc51311e5 0xf841d247058f36 0x1bbc385495d8746) (w 0x257e10781fe8e17 0xcea4b0c383090d 0xa0c0124963861e 0xc7e18f81fe92cb)) (q (w 0x121a4a4c34b1291 0x150c2ab49678c7e 0x5540ab81dc92d3 0x25b62dd847c92d7) (w 0x4ca4b7c4f7124d 0x140424149718a0e 0x25d633c86be92e7 0x25de318863f0579)))) (q (q (q (w 0xaf24bcc6830951 0x187c22b497b8cd2 0x1cd639a81ea92fb 0x25fe32284d51201) (w 0x26060a285070a79 0x77a4c1c5dd0d85 0x9aa4c2c5a3035e 0x259415e4987841e)) (q (w 0x25960d6866d070a 0x77c0ee8325130d 0x17742b84987856e 0x19bc15e49898a86) (w 0x55c0ac87d71317 0x130c17d8694931b 0x26462de8698931f 0xcf24c9c08301f1))) (q (q (w 0x20c07f4995826e 0x197418782ae932f 0x266e130833c9333 0x158a4cec79f0e59) (w 0x267437b499f86c2 0xa3a4cec08b03d6 0x5740e149a18c3e 0x269634086c89347)) (q (w 0x1cc44d3c79b0dc5 0x86c2ec49a98022 0x7fa4d5c55d0ac6 0x1da24d6c2ff0602) (w 0x269e1dd8011134e 0xa324d7c2f50d29 0x1e6c3b449b184de 0x26d630a85549367)))))) (q (q (q (q (q (w 0x26de32d84eb08e9 0x15724dcc13f0a55 0x1a1432049bb8b9e 0xb7414d49bd850a) (w 0x270613782ae937f 0xb5c19549c38cba 0x1bb24e2c133025e 0x9fc06546ed8dde)) (q (w 0x114c30d85528ddf 0xc7410b81fe938f 0x9ec150829d0536 0x272e14086409393) (w 0x273622983510ab9 0x16644e7c1650385 0x274e14081fe93a3 0x275621a865b08e9))) (q (q (w 0x270a4ebc6730d21 0x1a0c32049c3861e 0x276e06c845493b3 0x57414849dd897a) (w 0x10d4331847493bf 0x278e34481fe93c3 0x1a4a4f2c2ef0679 0x17f434949e78b8a)) (q (w 0x27ae20f852893d3 0x1b8e37286e30021 0x1b96148861f08a9 0x1a424f6c2ef0d29) (w 0x91419d49ef87b6 0x6c44e982ba93e3 0x9ec14c49f382ae 0x27de0d481fe93eb)))) (q (q (q (w 0x7aa4fcc3070d79 0x186414749a99352 0x27b64f682ef13f7 0xaba398c73103d5) (w 0x185c34849fd8c3a 0x18542a949ff88aa 0x1da63b483ba9403 0x114c501c6170d29)) (q (w 0x281e27186d2940b 0x27424dec4491379 0x85c14d4a0984ba 0x28362e8855e9417) (w 0x1afa507c35108ad 0x1b740084a118c32 0x12f422a46dd8dbe 0x284e25e85268dbf))) (q (q (w 0x278a4eac4eb13a9 0x143436949e38b72 0x285e2258640942b 0x1b2a50cc4e30a4d) (w 0x184c1564a1b8d02 0x31408642ad856a 0x28761b58562856b 0x1b4a50fc5bd0d21)) (q (w 0x186434a4a21864e 0xaea512c28f1447 0x13ac4114a2784da 0xa0c3204a29902a) (w 0x6b44064a2b888a 0x12f44784a2d907e 0x28c603b80b0945f 0x24a2519c0d9145d))))) (q (q (q (q (w 0x198c23d49298cba 0x28de0a180fe946b 0xbec51cc0d9051d 0x28f622084849477) (w 0x28fe2e282f90d25 0x13d41dd88ff0ef5 0x290611d80a091ff 0xcf2521c0870201)) (q (w 0x85c1824a4584b6 0x29262808536948f 0x181a525c35108c5 0x18742aa4a4d8b76) (w 0x23c2528c291149f 0x295606c8a538992 0xa6252bc61b0ae1 0x8543538639041e))) (q (q (w 0x296e2ee86ba94b3 0x7fa52ec4c908a9 0x13dc2404a5f8bde 0x11242434a61888e) (w 0xa6a532c66f14c7 0x141c3664a67819a 0x29ae2a1857294d3 0xaf23a8c7a30ea1)) (q (w 0x57414b4a6d80c6 0x29c620785f894df 0x14d2539c61b0ae9 0x151c2bf4a758956) (w 0x29e611c81b894ef 0x29ee31f89770576 0x29e253ec05b01fd 0x121c15e82bb14da)))) (q (q (q (w 0x29fe2ee857294f3 0x14fa540c6150ae1 0x2a1626b8a838852 0x23a6415883911d1) (w 0x29e2543c5010a79 0x16f43494a79931a 0x176c1b785869513 0x3fc01b80fa9517)) (q (w 0x2a3e2558462951b 0xa7414d82d3148d 0x29ce539847a948f 0xe7a548c4ab11e9) (w 0x194415f4a9386a2 0xdc01c8296857f 0x2a5e2ee8894952b 0x257a4c1c6511305))) (q (q (w 0x1742c1495f846a 0x235e32a88d69533 0x245a54dc0e908cd 0x18f414c4a9d8bba) (w 0x19942c14a9f8c4e 0x189c31e829c9543 0x2a9633585869547 0x2a9e32684411535)) (q (w 0x120a376c6ed0021 0x13fc2414aa989ee 0xc7e192831e9557 0xa72556c1f70609) (w 0xae2557c64b0306 0xc943658ab1847a 0xaf2559c6690d02 0x8e613d82a10472))))))) (q (q (q (q (q (q (w 0x11d255ac66d0541 0x12ac4784ab786de 0x2aee1c283a49573 0x23ca505ca0b0539) (w 0xc1c15b4abd89fe 0x1b0c560c18d157f 0x2b162ee86069587 0x1b4a537c2dd14dd)) (q (w 0xa82563c3070bb6 0x150c2ba4ac9863e 0x16ec33886ac9597 0x272611c89c8959b) (w 0x105a564c6691591 0x2acc4d644178132 0xd840c34ab384f6 0x1f22567c29d08ce))) (q (q (w 0xa8c4c64ad184be 0x2b5626a846495a7 0x1ed256bc0d914b9 0xbd45224ad984be) (w 0x2b7617a885295b7 0x1d4a56fc2f5118d 0x26ce1ac83bb1366 0x2432570c5bd0b86)) (q (w 0x18d42b24ae384f6 0x7fc19086cc95cb 0x18b43684ae793c6 0x105435746cf8d9e) (w 0x1b4602f8a408d5f 0xe322fac5b50be9 0x16d42fb438d8696 0x11361a6844c8bef)))) (q (q (q (w 0x6da1b6c34906d9 0x55c0dd41b782ae 0x6e60ab81b88377 0x175a2fcc5b50bf1) (w 0x16cc2ec45d78b66 0x61e0aa81868bb3 0x6220c2c1550309 0x5540c5418982aa)) (q (w 0x257e0aa895e8317 0x1732520c5b514e1 0x53c0cf45cd8b56 0x68e0a781a2833f) (w 0x9e20d0c14f0341 0xd1421f427982a2 0xd661a08358887f 0xde21bbc34306ed))) (q (q (w 0xd041ab43798686 0x17ae2d685ea86af 0x5ba2a2c5af0a89 0x5340b8416f829a) (w 0x2416323890482e3 0x267a4c2c0751309 0x190c506499f8c92 0x28763248a1c941b)) (q (w 0x2382538c64d1535 0xc0452c48e18cb2 0x27ce33689f294b3 0x259253dc63114f5) (w 0x197c2bb49658696 0x2b862d58ae09537 0x238a53cc2a314f1 0x5342b348e3803e))))) (q (q (q (q (w 0x1ba637480108acf 0x42370c6e10021 0x1cb40f540118dce 0x1cb639781ea8dcf) (w 0x9e20f5c73303d5 0x1cf413c472f8e76 0x1cee39f82788e67 0xeea13cc74104f1)) (q (w 0x1d9c1dd473d8eca 0x1d063b583ba8e7f 0xeea3b2c76d0775 0x1ddc21f43bb8ede) (w 0x1d9e3c48544887f 0x15123b5c78d0a89 0x1e2c2a2476d8f0e 0x15163c285448edf))) (q (q (w 0x19fa3bbc7a50cfd 0x1e8433f47858f52 0x1e263d3867e8f0f 0x1d0a33fc79d0cfd) (w 0x1e7c39047438f3e 0x1d663cf87588e43 0x1b9a3bcc79f0ef1 0x1e7c39e46e78f3e)) (q (w 0x15163cf85448e7b 0x1c5a33fc79f0cfd 0x1e8c37047178f46 0x1cb63d1872c8dc3) (w 0x1db239fc7a30e7d 0x1e8c3c3476d8f46 0x1c663cd87188f0f 0x1d4a392c79b0e49)))) (q (q (q (w 0x1e6c3ae47538f36 0x1cbe3cd872e8ebb 0x1c6a3b3c79b0ecd 0x1e543af471b8f2a) (w 0x463ca80108ebf 0x1d020f5c79503d5 0x1e0437947418f2a 0x1d563c087548de7)) (q (w 0x1dd23b0c7810ec1 0x1e043bf47758f02 0x1ba63c086e88eff 0x1d2a3b2c7810ec9) (w 0x1d3438f474b8e9a 0x1c463a687108e3f 0x1bd2395c74d0e55 0x1d3438046f58e9a))) (q (q (w 0x1be63a686f88e03 0x9213cc74d04f1 0xf14012474d910a 0xd361a68024878b) (w 0x921a4c3490049 0xcfc01247818fbe 0xd2e1a58024867f 0x921a7c34f0049)) (q (w 0xf2c01243bf877e 0x1e2e40880248797 0x923c6c87b0049 0x2164012479590de) (w 0x1e7644480248f37 0x923cfc88d0049 0x210c01247a190e6 0x1e9643f80248f47)))))) (q (q (q (q (q (w 0x923d3c8770049 0x1ee401247a99056 0x8e01183ce804b 0xf3a3dcc7e3079d) (w 0x7c1e740198032 0xf3e3ff87b8803f 0x1e023a6c7ff0e99 0x1f8419f47818296)) (q (w 0xd3e0ad834e867f 0x1dba3b5c1530ed5 0x54c2a2476f82a6 0x1db60a9876c8a8b) (w 0x1e2a3b3c1530ecd 0x1fcc3c6478b8f9e 0x1e563f387948f1b 0x1e723cdc7db0f35))) (q (q (w 0x201c3cf479d9006 0x1e863f587a08f3f 0x1e923d1c7d70f45 0x1fbc3d347a58fee) (w 0x1ea63e987a88f4f 0x2962012c7ad0049 0x27cc15b47ad8c8e 0x1f7e1a08ae08f73)) (q (w 0x238a3f1c66f14f1 0x59452848118026 0x1a642dd85649057 0x119c255863b1087) (w 0x156242cc64908c6 0x2564146486f82ca 0xd8c1a6487382ca 0x13542328463088a)))) (q (q (q (w 0x9c44d448778c8a 0xa3c0b1887b84e6 0xe40c3487f8526 0xcf2442c29d1416) (w 0x19b42c1488985da 0x7a471c1ad111b 0x29aa4acc4f90a06 0x1aa24f9c5dd1586)) (q (w 0x29662eb8a51843e 0x119423183e90c6e 0x11ae26a846b0c8a 0x26140ee820f0315) (w 0xa3a0c5c1af0b46 0xc7c4a7498584de 0x2b0e1a8846694f3 0x36422b4ae18866))) (q (q (w 0x384073878a95d3 0x81c1ed894495d7 0x2bb62aa85570b56 0xcea577c5dd1069) (w 0x165c4194af184c2 0x2bd62cb88c095e7 0x22fa57bc5971095 0x165c4494af98b2e)) (q (w 0x25dc0d5834c95f7 0x296652c86a495fb 0x118c47e84450691 0x11841f48a5895ff) (w 0x191447786811603 0x6b42bf4b0389aa 0x2c1e0b2828c960b 0x2c1a584c35108d1))))) (q (q (q (q (w 0xcf2585ca890c32 0x8fc0574b0d85ba 0x10c14c4b0f846a 0x2c4e3a783569623) (w 0x2c562aa86150d21 0x269e21c8437134d 0x175a58bc41d0a55 0x25f41474b198436)) (q (w 0x64c0cc89a892fb 0x2c7634086cc9637 0x150c2ee81970ae5 0x2c862738974963f) (w 0x2c8e20d841d0775 0x29aa592c637090d 0x24dc3064b27832e 0x97419e49378a56))) (q (q (w 0x16ac2d686069653 0x53c0a681c29657 0x1d943c785cc965b 0x2cbe13b82b08f1f) (w 0x114a598c54b0c41 0x139c2934b33895a 0x70a59bc4ad166b 0x2cee2a78b398346)) (q (w 0x2cf633385131639 0x248a59fc6671639 0x21e444585530b76 0x1b4a5a0c341068e) (w 0x19c0e44b438a26 0x1a143544b4582ba 0x2d2604c80b4968f 0x2cd258bc4b9162d)))) (q (q (q (w 0xfac0464b358962 0x2d2e178833c87d7 0x150c5a6c1970ae9 0x38c075833e969f) (w 0x2d4e1bf839e96a3 0x1aaa58fc65d163d 0x13644904b5586f6 0x7c011879a96af)) (q (w 0x2b3435d4b598032 0x18641574acd8c0a 0x2d760ca82b296b7 0x234400c801f0f3d) (w 0x2d86255845496bf 0x18125b1c5bb0c09 0x1fc25b2c5ab0b5a 0x2d9e0a681530aaa))) (q (q (w 0x221c5b4c5bd0aa5 0x2dae1a0834710f2 0x2c525b6c6731511 0x1d1a5b7c5bd0976) (w 0x2dc6162831903d6 0x11925b9c65311f5 0x16c43484b75819a 0x2de6301852a96ef)) (q (w 0x120a5bdc2750c41 0x19dc34a4b7d8a22 0x1b4a5c0c2e916ff 0x193447b4b838cce) (w 0x17840c9857291ef 0x89c11486bc970b 0xd141a08452970f 0x89c11486c29713)))))))) (q (q (q (q (q (q (q (w 0x16c42d686bc9717 0x8945ad8b86971b 0xc42ac4b5b844e 0x2e4639e8770971f) (w 0x2e4e33583810901 0xc41ab86ed0ead 0x9ec14d4b958682 0x2e661938b1c972f)) (q (w 0x15d25cdc5af0aa9 0x24c3cd4b9d8c3a 0x89c11282ac973f 0x2e8e11382ae9743) (w 0x18825bbc5ab16ed 0x5340e24ba58a86 0x81434c4ba7829e 0x17241a989c69753))) (q (q (w 0x2dfe1718b7e9757 0xf4c5d6ca010d21 0x144c4354baf8b92 0x2ece02a85749763) (w 0x2ed6114822514d5 0x269a5dbc5430aa9 0x2e2422a845906a6 0xfec2008570934f)) (q (w 0x2ece0298bb29773 0xaba5ddc3d306ad 0xb3c18c4bbd860e 0x2f062a18552977f) (w 0xb025c7c167171d 0x18e43544bc38cde 0x16b435d4bc5853e 0x19ec4a04bc78b62)))) (q (q (q (w 0x11445ca4bc98616 0x2f163238bc49797 0x15f25e6c64d1135 0x150c5d94bcf8702) (w 0x2b2a5e9c65317a3 0xb7419b4acb8ca6 0xb8419b4bd5860e 0x2f662dd86a497af)) (q (w 0x13b429483f90d75 0x2e6e2d58b9a97b7 0x1536346854d0c41 0x2152346ca010d25) (w 0x11c1a44a018a26 0x2f7e01781c497bb 0x64011801f0f19 0x2f8e1ed83ba97c3))) (q (q (w 0x1b325d4c2071751 0x110424c4be58db6 0x2fa63298a6a97cf 0x1afa5e6c6471799) (w 0x5545ee4beb860e 0x2fb6271848297bb 0x2d625f7c08b024d 0xbd419e4b5990ce)) (q (w 0x15660ae855897e3 0x12125f9c1971595 0xf5c4e34bf58c7e 0xdbc5f64bf787a6) (w 0x16ac2d7855297f3 0x2ff633d86bc97f7 0x49a5ffca3d10d9 0x6341604c01820a))))) (q (q (q (q (w 0x3016011834a9807 0x301e1e983d711b1 0x1a52604c2f31351 0x59c2ab4c0b8cea) (w 0x91c1288734981b 0x3046188833a981f 0x1e82609c657164d 0x229c0118019003e)) (q (w 0xc6a60bc515182b 0x282c5674c198e8e 0x23dc326827f01c6 0x2586337896091ef) (w 0x114a089c1130935 0x183c3604acf886e 0x186449446c18d86 0xff42ba46c38562))) (q (q (w 0x19842a1858f164e 0x81c2aa4b27832e 0x30761b784829837 0x137a60fc3810749) (w 0x130c2934c21878e 0x26be26189ae9847 0x309627684e70ec9 0x309e27684e70ed1)) (q (w 0x2d7a599c4371665 0x1af25afc8d10046 0x5842ab4c298cba 0x30b6289889c9857) (w 0x222a617c5db0d81 0x14445ac4c318a26 0x19845a64c338a16 0x30de2de860c986b)))) (q (q (q (w 0xa6261cc4ab0a4d 0xa7261dc15902aa 0xdbc2454c3d8c72 0x122c31d8582987f) (w 0xdec1c18c049883 0x1b0e32e86c2980b 0xcf2621c6750d21 0xe042414c4585e6)) (q (w 0xdec2888480988f 0x312e03783a49893 0x31364ae836d0745 0xd2c0ac89d9079d) (w 0xc3c36149d9869e 0x15f411e81b68d87 0xec1ce41b78b06 0xdb41ce4c4f874a))) (q (q (w 0xa8c4c68a7a98a3 0x2c46588829a931b 0x17da629c1970385 0x2cfc4d28c558482) (w 0xd7c215839e98af 0x11241a6435f80f2 0x2be10780ae98b3 0xaca62dc45f053d)) (q (w 0xcea62ec14f02a2 0x2e244364c5f976a 0x2ee65dc852898c3 0x2362631c05706ed) (w 0xaba632c5c906a6 0x319e330830d0336 0x15c2634c19d0565 0x2ee4635c3f907ea)))))) (q (q (q (q (q (w 0xdcc0ce85749773 0x31be284848098db 0x15ca636c66118d9 0x19c430a86d30bb6) (w 0x1a4a638c6530d2a 0xf0426e4c7385de 0xd840c344dd89c2 0x4438380f289c3)) (q (w 0x2dc01a808c98eb 0x4f45094035816a 0x31e6187833698ef 0x141463dc4230a79) (w 0x4bc11f80a098fb 0x8c27d823f8262 0x2a7263fc4230852 0x17dc3654a9d8cb2))) (q (q (w 0xf41f7808c9903 0x320e05880b70426 0x321603e80e50201 0x1ab2643c6691435) (w 0x138c23a4ab99572 0x322e26a84629913 0x2a62646c5bd0d19 0x16c07e4a9980b6)) (q (w 0xbbc6464c8f857a 0x32462cb8818991b 0x121a649c0770201 0x1cc1a64c9592ee) (w 0x326620f852a992f 0x138264dc06b146d 0x2a8c2b144e186c6 0x1b743a78358993b)))) (q (q (q (w 0x1abe35786d2993f 0x23c20c3ca0b030d 0xff41bc4ca1819a 0x329609b85269947) (w 0x4ca653c5911589 0x19ec35f4ca98142 0x1abe31c86ae9957 0x23d2656c64d0535)) (q (w 0x9045584caf8976 0x32c622084869563 0x296a659c5e30d75 0x11042304a5b8cb2) (w 0x1b3455889e2996b 0x4d2558c31f0d9e 0xd842304cb7821a 0x150c2c585549973))) (q (q (w 0xbcc5d4833c9977 0x24b6339892c9753 0x1256247849508a9 0x32f60a78151055d) (w 0x2dae43c859716d5 0xd1465fc4c908a5 0x330e4438cc18682 0x331613786570561)) (q (w 0x2c2a663c30f1115 0x12ec5c44cc985de 0xa6c13f8bdc9997 0x31419f4ccd852e) (w 0x27a64f486bc999f 0xd1c1a2826f0c41 0x334e2758c7699a3 0x335636782430265))))) (q (q (q (q (w 0x222a667c0e7199d 0x333c2324cd7936e 0xd041a2845699b3 0x20a466ec0d919b7) (w 0x19143238cdf90da 0x338e3458b6a99c3 0x21b2672c0d912a9 0xbec4c24ce79982)) (q (w 0x21b44ee882899d3 0x221c1a286450c8e 0x33b625e8c6099d7 0xd8443c4cef90da) (w 0x33ce176828e99e3 0x2d444148cf584de 0x7ac3bb4b51819a 0xc3c184820319ef))) (q (q (w 0xcdc146833d061a 0x22043ee82ed027a 0xcda67cc26f076e 0x2d442324cc7998e) (w 0x12946758cef16a3 0x165c2a94ceb8942 0x331a67dc3470682 0x1ab435282dd0daa)) (q (w 0x21c42798474998f 0x222c39b8b3f0f06 0xc34187830904b2 0x1a8419b833d060e) (w 0xd141d8834305ba 0x2cfe1db88810fba 0x33f621781470a6d 0xc3c19d82610f6e)))) (q (q (q (w 0x331c59f89011116 0x195c25084a3094e 0x2cfe4438ceb10ea 0x1edc663c42f0a6d) (w 0x4dc25084a30272 0x12842528cd899ff 0x21d467f8b3e9a03 0x21044438ce119d6)) (q (w 0x16f467d4b3f90ae 0x192451d886c99c3 0x2cfc420826f19c6 0x20a43268ce699d7) (w 0x339a675cb3f19d6 0x2cfe6758b3f1a02 0x2ea419e80a51339 0x4f417a852b024e))) (q (q (w 0x1444087dd0986 0x20c3db40a58756 0xc3408180a48757 0x18c423240a58612) (w 0x267632286810da6 0x37404482f10245 0x19fc3bb86ff03d6 0x11ec153862119f2)) (q (w 0x22043ee83450686 0xedc1a3800f000a 0xc3432b8103000b 0x12044c309061e) (w 0xc24187830d0cae 0x1bfe3228b50800b 0x17b45a8c37d0af9 0x2940444ce78cca))))))) (q (q (q (q (q (q (w 0x8c26c86fe8113 0xcfa37fc8830192 0x4cc04c86ff1926 0xc1c04487b70286) (w 0x21b466780a5110e 0xd141a18c89027a 0x113c67640898cae 0x155a044c089014b)) (q (w 0x37409246ff8b36 0x9f413f810c81bb 0xb7417688290536 0x4963228ccf066e) (w 0x26da644c17b052d 0x33ba675c3450686 0x215c09e8089024a 0xcda676c841167e))) (q (q (w 0x34061778cff827a 0x4f4681c2f5066d 0x22467688871a0b 0x22642b8841167e) (w 0x33ec4078c8910f1 0x191c35685bb04ba 0x89467b4ced8d02 0x9bc4e082df0c42)) (q (w 0x12ac0668ced1052 0x4944368c6108ae 0x22043ee83450d62 0xb741db83470682) (w 0x195c19d8337040a 0x1c143984125910e 0x1f7466282df01ea 0x1c16007800b1102)))) (q (q (q (w 0x12f4436844119b1 0x333c14d4cc58956 0xac41368cc518c2 0x1f740f5870701ea) (w 0x21c4007800b1102 0x1c14414864705ba 0xcdc19d820516b6 0x2dea005c8870cae)) (q (w 0xd1c1a2800f8592 0x1c1417a800a8e0b 0x256a005c657066e 0x332c43687058882) (w 0x21c4005888b024a 0x199c0528bfe8017 0x2c187888b1862 0x21c442b8875027a))) (q (q (w 0x2cfc42088750112 0x14dc21480188017 0x14da044c5010912 0xcfa092c4fd0846) (w 0x2922044c8830112 0x49404480230852 0x33ec43c40899106 0x2260a28088824b)) (q (w 0x2ffe1a2834308f5 0x334073895510d9 0x33161a0807d01f2 0x331266ccae91051) (w 0x2c0448871028a 0x1dfc3c44089967e 0xc2415384f30c42 0x48408c8337061e))))) (q (q (q (q (w 0xec44aa8c611982 0xedc1a38341068a 0xec623a886d0cae 0x22419f80c501f5) (w 0x15fa044c00b028a 0x6419f43b78396 0x3646794cc18046 0x2e2267bc26f198b)) (q (w 0xe40804d078956 0x176431d85651a13 0x4341b581f108ce 0x192459f833f028a) (w 0x342e1b08466967f 0x21e43248b3f0192 0x1354269888719c2 0x2c0448d0710da))) (q (q (w 0x39467b88288017 0x314667833f10da 0x2e42088570016 0x1bfa044c66b090d) (w 0x1bfe1a3834102ca 0x61259fc6491a15 0xd8442c4ccf8436 0x341e25e887490b3)) (q (w 0x1262685c08701f9 0xd0c5a644998cd6 0x156c2344b4d868e 0x34362cf81b68ab7) (w 0x1b3a687cacb10f9 0x115c4364d118a0e 0x345628a86ce9a27 0x2b52628cc4f18a1)))) (q (q (q (w 0x19744454d178c8a 0xd1433886810c42 0xd0c51a4d19868e 0x50c4c94a35868a) (w 0x347619481329a37 0x50c68fc08101ed 0x11941f384669a43 0x349612d833a9a47)) (q (w 0x222c693c6731251 0x34ae27185071a53 0x34b620c84ab0a6d 0x175a697c4d308c5) (w 0x31543664d3187d2 0xd842ae4d338d92 0x34de2758d269a6b 0xa6a69cc0cd051d))) (q (q (w 0x29c4231863f0d46 0xbd40024d3b81d2 0x1edc130833d0676 0x34f6288801e800b) (w 0x11045abc64516ad 0x239e32b88e69a7f 0x129e34284a70219 0x34fc24184a31a79)) (q (w 0x195c66844a38706 0x138c3338d2899a3 0x128c2418487110e 0x215c22088830706) (w 0x128e420800b19de 0x9bc14782ed10ad 0x3e406680e91052 0x50c00288569a53)))))) (q (q (q (q (q (w 0x21b40818d29026e 0x12ac652400580e6 0x21c405280048207 0x16420800b0946) (w 0x23f2251c673135d 0x87c0868303094a 0x129c35486a505aa 0xcea253c64509aa)) (q (w 0x329613089af8272 0x138c29b842f0f6e 0x34a61a2834308ea 0x34a269ec3850745) (w 0x1b54445830f028a 0x195c005801b094e 0x1443a84d51082 0xec451a44a790ae))) (q (q (w 0x215c32b83450686 0xec60028841094e 0xe142a381af1541 0x28d60668cf4894f) (w 0x21c4550c501124d 0x1443a800b0762 0x34a609c83368763 0x4e45f8c26117e1)) (q (w 0xe0c69584829a83 0x350e17a89849a57 0x255443680e91052 0x34ac4388341019a) (w 0x221c0a2807301f2 0x2c00288750762 0x1cc07f40059082 0x10a41ae839e8017)))) (q (q (q (w 0x34ae2ee892c8763 0xa72002c00510ad 0x3344aa4d4582f6 0x35261b084629a8f) (w 0x51429f4d4b81d2 0x21f45a6880e9a9b 0x2d3632b8b4c9a9f 0x37c13f84490195)) (q (w 0x12244b7801e9aa3 0x354e04383a692df 0x203a660c01f1981 0xcf25a6c87d169a) (w 0x220c6604d558272 0xe0c1d8896e9983 0x16945a643b180e6 0x3e24b7c5890b3e))) (q (q (w 0x355e0a28b4d819a 0x1cc1a0834508ae 0x33042118b529ab3 0x352c26684d306c2) (w 0x35660398d5910da 0x353a6adc2210bb1 0x353e2c4859f0b4a 0x356e32b8d5b0ac2)) (q (w 0x3576211896f074d 0x12a26afc96f1081 0x158c6ad8635099e 0xcfc07281830092) (w 0x146a8844709ee 0x35646ae8cc10c96 0x12a2024cd5f1082 0x1a0c19f844b09f6))))) (q (q (q (q (w 0x158c4d58183099e 0xe8c024838d0a8e 0x144418cc11abe 0x21046ac8d5d0c96) (w 0x10a46a783a68093 0x12642086570092 0xd9419f80df1205 0x2cfa024cd590092)) (q (w 0x31fc29b4d4f888a 0x5144f084ab09c6 0x21c46a7886d18c2 0x1f419f80df1aa2) (w 0xd0c6ac80490106 0x12642080051106 0x14da630c5470ac5 0x108c0a28c7f8a0a))) (q (q (w 0x322c43b835b003e 0x110c670888709aa 0x356643c88830fc2 0x2b546adcce1110d) (w 0x2b5632688791ab2 0x2b524bcc4f712f1 0x21b256ac04901d2 0x2b560668ad519b6)) (q (w 0x1f419f827f0539 0x155c0ae80f900e6 0x191c2cb83470682 0x21e40a28ce1110e) (w 0x3302024cad50092 0x12466f4ad58a06 0x13dc27e8cc099b7 0x3386187833499bf)))) (q (q (q (w 0x21c26acccdd10d9 0x357627184750a02 0x357e27c86870951 0x358620384090d9d) (w 0x35761a283431ab9 0x16420580ab047d 0x357429b812f01f2 0xbb414780cd028a)) (q (w 0x20a4137800510ae 0x102e42086570092 0x3340ae885916d5 0x221c17d828f051a) (w 0x9bc66d840b09aa 0x12602488291082 0xe7a205c0cd19d1 0xbcc4f34cdb80fa))) (q (q (w 0x9bc18782b093cf 0x358e070833e99d3 0xa326b2c25d0c15 0xc1c0984d6785de) (w 0x35ae22484989ad3 0x22126b1c0e71ac5 0x5742b04d6d810e 0x35c609e88889adf)) (q (w 0xe924b1c13d12c5 0x320c68d4d7386fa 0x50c6bbc0991aeb 0x107c3db8d798106) (w 0x215c09e852b0832 0x3304255804910ea 0xe7a6bdc4d909a2 0x35f62418073080e))))))))) (q (q (q (q (q (q (q (q (w 0x356a680cd0110ad 0x11044794d5b9af6 0x21d41838d009aff 0x107c3db4d018092) (w 0x4c409b81430a56 0x21d400284e31a02 0xeac1d34d018092 0x34042918419083e)) (q (w 0x356c43c896f06c2 0x221c255804910ea 0xcfa1d5c8411af6 0x2a9c07c803b00e6) (w 0x149c43881371aa2 0x141a2834308ea 0x210432b804910ea 0x2fc442b496f81d2))) (q (q (w 0x2fc609b81430f6e 0x1f419f84450ddd 0x2fc409780f900b2 0x25bc27180e9000a) (w 0x12ac1d5882900b3 0xcfa1d5cd7b110e 0x21b24b7c07100f6 0xd1425583ab08a6)) (q (w 0x12ec22943ab8682 0x124665887497e3 0x340402c886c9a03 0x221c02488750986) (w 0x164205882880b3 0x338a02cc8871082 0x1641d5846306c2 0x21d44438ccb10da)))) (q (q (q (w 0x33e442b40598092 0x164345884119a2 0x1822668c04910ea 0x1ab467685bb083e) (w 0x26742ed8243135a 0x21d444187e101d2 0x215c34086470092 0x21d467783ab00b2)) (q (w 0x4c40a187b70092 0x492002c005026a 0x7fc35685bb0ba2 0x141948321135a) (w 0x1f841a1847509c6 0x210432b83451106 0x334441486470756 0xd0c66b80590d02))) (q (q (w 0x160248875068a 0x28e2092c5bb19f5 0x19144a6413584de 0x3344ee886d0c13) (w 0x21d41a282dd130a 0x1443880590092 0x35624cec8410756 0xeac4ce86ad0c8a)) (q (w 0x210402c826f1a32 0x29443a4125824a 0x3a44a640a58092 0x20a43238cef1083) (w 0x12443a8879024a 0x1443880590756 0x296052886c8093 0x158a092c3611969))))) (q (q (q (q (w 0x494052494d953e 0x21c402480590c86 0x21b2002c3ab000a 0x4b407f4049923e) (w 0x1433784850576 0x29618382c080b3 0xcfc141844900b1 0x16600283a30706)) (q (w 0xa0c22484990fc5 0x21c039833f025b 0x121202cc00500b2 0x330466f83ab888e) (w 0x1f8e002866f0852 0x12124cec13f15e1 0x12251cc4470a16 0x21d407e80cd01ce))) (q (q (w 0xe9c1d184050fc6 0x1261a0805900fa 0x30c202cc0e91a25 0x136444382fb11ea) (w 0x121441484610956 0x19bc2208aa70c92 0xe419f47e3800a 0x18f4141805b0ac6)) (q (w 0x1415d82b70c56 0x158c667855c9863 0x21d265ac6290c76 0x15d426a81bf1ae2) (w 0x1a5c43e88870b2a 0x15842b185bb0a8e 0xa3c149861902ba 0x12ac32483470686)))) (q (q (q (w 0xbb434c4ccf85da 0x158c06689de99a3 0x9b4315863d01fa 0x19a4193890d1862) (w 0xd141a189b71116 0x277e0248871000a 0x142758ae31115 0x277c41484751863)) (q (w 0x21c432a83450686 0xcda4efc8750092 0x23e44ef4cd785da 0x32d4667846099bf) (w 0x1924070896f101e 0x2a34066845710da 0xd04143814501f6 0x124438865513be))) (q (q (w 0x162024ccdf068a 0x1661a08345019a 0xcf4407825b0f6d 0xb740bd81370292) (w 0x16414d829d01f6 0x124414827b0c96 0x12642b89df000a 0x353a4b7c1ad03b9)) (q (w 0x103466049df81c2 0x11842438485093a 0x1f8e33784410fc6 0x63407e83971929) (w 0xd0c22b8575019a 0x16241a38341068a 0x21f432980050cde 0x1f8c4364ccf8b3e)))))) (q (q (q (q (q (w 0x1f8e0248005199e 0x974667c2ed0669 0xadc183885719bf 0xd1c1a18575031a) (w 0x1cc53d4ced800a 0x20a40748a7101fa 0x203c00287e119da 0x21c432a858910fa)) (q (w 0x1242cf85a50fc6 0x215c57887b694f7 0xadc09b8083060e 0x3340c680fb01fa) (w 0x29ec43684570aea 0xd141a1859f10fa 0x162400283470682 0x1f8c43886550092))) (q (q (w 0x1924661886c8093 0x1832024c0490c86 0x4e444447e38b76 0x33b6183833494f7) (w 0x28825ffc65517fd 0x6342ba4a218cd2 0x6340d68d0e99f3 0x1bfc485880f19f7)) (q (w 0x11d44458c311052 0xd0c32a8597136e 0x12443c8005068a 0x340637f880e9863) (w 0x191409b8c23110d 0x1214271846701f6 0x21c4002866f0882 0x40c2304d0f9862)))) (q (q (q (w 0x29b402e862b01fe 0x121c2718d0f1ac6 0x143378441090a 0x3402081cc3110e2) (w 0x6b44074c31810e 0x142c6859b10fa 0x40e0818cee9a03 0x343e024859710f1)) (q (w 0x30c60248c3110f1 0x344e26a864508c1 0x346626a86d511dd 0x40c43a8c3111f1) (w 0x30c60d682bc8207 0x353e074864d0539 0xa7443686471985 0x1642ab815d1a9e))) (q (q (w 0x12443c83470682 0x14081882904f6 0x11407e40499a1e 0x17464a41038076) (w 0xa3a64ac66f00b6 0xd840244cc384da 0xd0c67d4ce399c6 0x91419a4cfb800a)) (q (w 0x19bc51e4d0f860e 0xfa427c8ad49aa3 0x1a0436a88ef0d9a 0x19446ae4ad589aa) (w 0x14dc1cd80fe9ab7 0x356c26a8049028a 0x2b521cdcce3110e 0x23bc10f831f0cd2))))) (q (q (q (q (w 0xe6c44586d51202 0x1444187e109aa 0x338c44386450092 0x203c67d82b68737) (w 0x141b088790dfe 0x1bfe00283270092 0x142c288835b1981 0x21c43378441090a)) (q (w 0xd0c37f888b136e 0x21d40248005068a 0x19bc43846ff8736 0x2b2444589c9136e) (w 0x20a413d80e91416 0xd0c1cd88750dfe 0x141a288830fc2 0xe6e67188870c8a))) (q (q (w 0x203c31e89650b05 0x16342cd82bd10fa 0xd841b188791a02 0x162402480050fc2) (w 0x163467846ff8736 0x1437f866d10fa 0x1ab21cdc39b0092 0x351c07e46ff8956)) (q (w 0xd041c0839310e2 0x2b561cd886d0092 0x114c42b8121066d 0x255406680fb026e) (w 0x299415d8871060e 0x160c0da833f0506 0x21b41a0834515aa 0x142a3866d0736)))) (q (q (q (w 0xa7256ac04906ca 0xcca660c27b0c96 0x5243db812104b6 0xc1c42b8d07026e) (w 0x3340c680fb056e 0x165422b84530aea 0xd1c1a083450686 0x194c1cd886d000a)) (q (w 0x33be1cd8cee99c7 0x192c0bd80df0539 0x33ee04380fe99e3 0xcfc1418cf119b1) (w 0x21b40028341068a 0x21f4671880f0736 0xd940244cd995aa 0x341e09b80fe9a03))) (q (q (w 0x91442b8d478676 0x1c415b81df060e 0x203c6808cd90356 0x1456a887d19c6) (w 0x21f266cc5a515ab 0x33644078ce30b3e 0x35b407e487d95aa 0x336603988f895ab)) (q (w 0x191c56a80df067e 0x21f467788750206 0x126002827b0092 0x203c3db8adb10ad) (w 0x3ec0438083026e 0x124443805901fa 0x20a41cd8d588093 0xb3c19a40498092))))))) (q (q (q (q (q (q (w 0xe6e39281a280b3 0x15e210cc2190309 0xb3c19b4579831a 0x21f60bd8cc08f6f) (w 0xcda56dc5a311c5 0x23ac1594ce385de 0x64011879499df 0x1e52680c899003e)) (q (w 0x31626acc0df01ca 0x19ac24184850716 0xc2405d89a898b3 0x356e1578c670566) (w 0xa626aec2370bf1 0xae26b1c17b04fa 0x10d423d4d6d8cda 0x103c02e838c9af7))) (q (q (w 0xdb26c0c39d074e 0x15f21b6c04508be 0x123c1dd4d838cca 0x19ac5f34d8587be) (w 0x272e33689ca97cf 0x361e18983151289 0x67a6c4c0470309 0x362e2b88575045a)) (q (w 0x105a6c6c54711c5 0x36c3764417884a 0x12ec5024d8f81a6 0x111407186ee9b23) (w 0x133c22389788ddf 0x364e16b810c92f3 0x36562118429003d 0x7fa643c31f190d)))) (q (q (q (w 0x1a9410f8d9785a6 0x21ec1474d998d52 0x496324812490f7 0x31be333844718dd) (w 0x31d24c7c673131d 0xa4c13782730066 0x363263ac451051e 0x134c4904d8d8b42)) (q (w 0x3c45ae816e9243 0x1cd439886e90e32 0x367610586989b37 0x90e12184150bed) (w 0x367617c8d9d0519 0x3c4159805708f5 0x36861fa83789b3f 0x3e26d1c7650f11))) (q (q (w 0x2043e64da5826e 0x369e130825d0f56 0x2aba6d4c36f08ed 0x16f45b34aaf81ca) (w 0x29fc3fa4b678fe2 0x54c0a7859f14ff 0x19442c48b670b12 0x73418f82b896cf)) (q (w 0x1fec0a5829d1416 0xaf20e6c66904f6 0x36b63c08dab8356 0x2d9e5b38ae31009) (w 0x16246d7c25d1659 0x4f46114db18fb2 0x53c2d18a7e9b67 0x2014328858902a6))))) (q (q (q (q (w 0x36d649a894e94ff 0x73406f80e51b59 0x2004323827b0cd2 0x36c43e68a7f16ce) (w 0x77418e895e839b 0x6ac03882b703be 0x1fec06f80e50f02 0x9ec56a4a7f839a)) (q (w 0x29fc43e862316cf 0x7841088d9694ff 0x52c0bc807b052e 0x21c0f04d978ff6) (w 0x191c16983050422 0xa840e6829d052e 0x32a6d6ca7f04f6 0x7fc16b89c90c52))) (q (q (w 0x365c3c08dad02e6 0x8e40e687fb0296 0x9ec15e81ab0542 0x3943c041cd94fe) (w 0x6ac0e682d781be 0x73613d8a7f057a 0x29da3c0c5bd1629 0x16743e64a778362)) (q (w 0x2da6cbc1cd14ff 0x9743ec4dad8292 0x7343e68d97165a 0x247648e8478839b) (w 0x2cb60a8814f1331 0x36ba6cbc1cd0faa 0x18fc14e4daf8b3a 0x36de6d787d89b63)))) (q (q (q (w 0x21c47c4db98f9a 0x3ea6dccdb91b77 0x23e4038814505ae 0x26b416b8ccc9b7b) (w 0x7742b181a9035e 0x5fc5064ccd8a8e 0x37062208b3e9b7f 0x1fc4043817b1999)) (q (w 0x16442cb87cd0fea 0x1fec0a585890b3a 0x2cb43ec4ccd8c8e 0x37160e687d51b87) (w 0x4f45bccb790679 0x1a9416e84ab0fb2 0x5342aa85bb1246 0x36e43f6864702a6))) (q (q (w 0x37144028681199a 0x69c16b8d20999b 0x369c13081d70f56 0x26b409e833d048a) (w 0x1fb43fd814b05ba 0x33343f8817b1b72 0x1f9216bcdb70f9a 0x33407484ab11e2)) (q (w 0x1fa416b8c890d52 0x1f341838647167a 0x371440286811b6e 0x7343ea8657197a) (w 0xb5e3ec8ccd0fe2 0x14ac59ec70b1645 0x10dc478813d01ea 0x3a43f284bd08aa)))))) (q (q (q (q (q (w 0x1f740068009019a 0x31746dc87ed0ff2 0x1f763ec81cd0faa 0x12ac2dd82dd0d59) (w 0x1fe6295860d067a 0x3176130841f027e 0x36bc3e687dd1a41 0x1a043ec8c5d0f56)) (q (w 0x1eae3238db90fda 0x20123eec547179d 0x7343ea87ab1b86 0x2f3e6cb88048f57) (w 0x7fc2f781a911bd 0x1fec0a58d630532 0x157c50686a102f6 0x1fd43f8854702f6))) (q (q (w 0x16742c885970f9a 0x1eac2c487d9179e 0x1f5432b82d70c8e 0x138c367414b839a) (w 0x18dc24542d78bb6 0x138c52d47ab8da6 0x54421a86208fe3 0x13ac35d47fb82a6)) (q (w 0x12ec4784bcf8ce6 0x333606680e90fca 0x10cc2388c3911f9 0x54c3fd86210fca) (w 0x195c0a8814f0566 0x308a3fdc1cd0faa 0x146436d86cd09c6 0x32f41838b2d100a)))) (q (q (q (w 0x1f5432b814b1002 0x4f43fd8671039a 0xa740bd8ad48ff7 0x1f343fd86330c46) (w 0x52c4008ccd1b5e 0x36bc6de87cc8ff7 0x1fee3fd87ed1873 0x1eaa666c5910fe9)) (q (w 0x176c1b786670a26 0x15cc2ba8805060e 0x1fd46668b2d197a 0x1f5432b8153029e) (w 0x1fd63fd87e9039a 0x149c29583f709e9 0x188434a8437065e 0x1e0c25d8be50ce2))) (q (q (w 0x1c14289870b0fca 0x32f4402830701ea 0x53c3f68b2d0566 0x54c006800902a2) (w 0x1f540a588010cae 0x1fa43fa866b039a 0x263ec8c390ff6 0x3f2006c44511ed)) (q (w 0x3da0a5cba700ce 0xd84234414f80e2 0xe142c141538c92 0xf942ae41cd835e) (w 0x1f6620c8d808fab 0x25b23f2c2ed0519 0x33452547e985ba 0x51428385388fdb))))) (q (q (q (q (w 0x1fee27585268feb 0x2f6c1fa8617136d 0x20163368a769003 0x2b2a47bc4190a51) (w 0x151c489496d8b1a 0x292e06689189227 0xa4453bc0cd1a15 0x243e8814d02a2)) (q (w 0x2cb606c89189597 0x52a53fcacb14fd 0x2b2c3e68291019a 0x53400487d102a2) (w 0xd1c3b7400994fe 0x5361a387668297 0x15120a8c3470ed5 0xd1c3b64545868e))) (q (q (w 0xdb61f3836c868f 0x21023b3c0e91ab1 0x16345f4476b8c9a 0x1dbe2c68bd28edb) (w 0x36123e6c6491971 0x192c6b147d18b56 0x244e2d089129083 0x262253fc593163d)) (q (w 0x8400649898b16 0x2b2e2628c64801b 0x2c0a0c5c0130315 0x3a457f4b038daa) (w 0x1e3e2d5878e95ff 0x315a58fc65d16b5 0x193469d4b5b8cce 0x2da62cb8b68974f)))) (q (q (q (w 0x367a5e9c6551af5 0xef46104be58cc6 0x308612c8c4497d3 0x33ba558c6691561) (w 0x196c48e4c398cc6 0x16043178584923b 0x161613f8cf08b03 0x2622609c58f1825)) (q (w 0x196c5e749898cb2 0x62e03a818a979f 0x2fda5d5c4c51755 0xf545d74bf787aa) (w 0x301e2628c06975f 0x31161d180451899 0xeea626c1651231 0x155a62bc4ad0972))) (q (q (w 0x156a632c54302ca 0x1aa423e8bc50c6e 0x31962c68c648ab7 0xb1405d8bb31351) (w 0x70c148828d044e 0x198413789c10566 0xa324d4c009032e 0x9bc4d481c3040a)) (q (w 0x9c14849a9832e 0xa8c002826f1352 0x150c0cb858f038a 0x26a660985ad02ca) (w 0xa4265ec1510c41 0x2464f4ccd82da 0x33be36a89a4993f 0x2e62678c1970565)))))))) (q (q (q (q (q (q (q (w 0xb1c1574b998cd2 0x27f42b94d3b858a 0x22bc609881693fb 0x22f45f04d599092) (w 0x1a04334864097c3 0x214c57188d29ac7 0x6ac0ee4d7b9076 0x166c4114d8180e2)) (q (w 0x6c00980ec9b0b 0x1cfc3bd84f29b2f 0x369e2df85529b3f 0x327c1dd84b308a5) (w 0xaca6d7c0090dda 0x114a6dbc0ef04ee 0x30224f7c4c513de 0x115422986950062))) (q (q (w 0x80c0b84c098012 0x36f638a81709b73 0x3ea6e1c0e51925 0x61c6a74dc581be) (w 0x14aa0c3c0e90c9a 0x195c42a4dc78276 0x195c4234dc98ca2 0x16f465d4dcb8caa)) (q (w 0x373e2f786d29b9b 0x297a4dac9b51511 0x19942c38a5f8b6a 0x894116860a9ba3) (w 0x185c3088cb29ba7 0x182c103878e9bab 0x14c07a4dd78c0a 0x120a07ac2b1055e)))) (q (q (q (w 0x1742414dd980c6 0x542808c589bb7 0x17044a240158042 0x242ab855507b6) (w 0x19ac1c08a609bbb 0x19e427786ba94c3 0x239e47386bc9bbf 0x14da6f0c76306f1)) (q (w 0x13c44a24b6196c2 0x626f1c00909de 0x2e626f2c42d084e 0xf542934de78daa) (w 0x2443f4de98a52 0x2c6e0048b1a90ff 0x1b72576c00915d9 0x2400846dd8012))) (q (q (w 0x1b8600486e08023 0x1b8a376c0090dd9 0x2437446e38012 0x1cd600487348dd3) (w 0x1cc239bc0090e6d 0x2437347318012 0x1cb6004872c8dcf 0x269a0f5c00903d5)) (q (w 0x244a249a78012 0x303e0048c0e928b 0x2e525e5c0091795 0x245b84b958012) (w 0x356e0048d5a96e3 0x31d26c3c0091b0d 0x2443d4c758012 0x363e0048d8e90f7))))) (q (q (q (q (w 0x2842004c0091b35 0x16fc30646138c26 0x1ba439481a09423 0x1f762cf87dc9b37) (w 0x25126f5c6e90e69 0x16842bf4ded84ae 0x75a6f7c547035a 0x1b743784df18102)) (q (w 0x5bc374871c8de3 0x1cc4392819e9be7 0x37de27886c09beb 0x18844d384931b45) (w 0x368e27586c0934f 0x8c00c801f0f4d 0x1bb41dd4df99166 0xcf41848c0e9bf7))) (q (q (w 0x18742b94dfd866e 0x19bc2424dff8566 0xa42701c4491c03 0x17244a24e0582ca) (w 0x1a5434c86770cea 0x194432988c89c0f 0x18cc2d1857e9c13 0x55c4fb4e0b8c7a)) (q (w 0x324252810c93ef 0x383e6ed80f89c1b 0x384631f86310575 0xa34147802f1be5) (w 0x1aec1fb86049c27 0x1b844974e158bc6 0x7b40fb8302925f 0x30660f58c1883ef)))) (q (q (q (w 0x160a70bc16b0519 0x386633581af0716 0x386e27484e50ed1 0x274a70ec65b1641) (w 0x274e15b8a79034a 0x387e26480d91449 0x118a618c66d1861 0x161a710c36301ce)) (q (w 0x12ec22a4e23835a 0x34d62cf8d349c4b 0x2c12713c59d103d 0x292c07b4b058cda) (w 0x70603389c10382 0xeda525c0e901f5 0xede2db85b503a6 0xde2714c0cd14a5))) (q (q (w 0x1a9a715c7690eba 0x16cc2dc8e2d8c8e 0x3a471488989c5f 0x38c60cb82ae9c53) (w 0x38c2719c197038d 0x276a718c65304de 0x3c46fd4e35886a 0xd84324855c9c6f)) (q (w 0x214271cc5b70b66 0x2e442104e3b8572 0x377c27584f107ae 0x1774562891d0c16) (w 0x2e4632988830b52 0x15da71ec2b710a1 0x3344c94e3f983a 0x390e2e289449c83)))))) (q (q (q (q (q (w 0x290a722c0e10e99 0x169471c4e47819a 0x392e46b88991c93 0x3782726c6650d95) (w 0x36242ae4de18dda 0x16dc2d981f30abe 0x393e35a86209b13 0x1d32728c0cd1309)) (q (w 0x3bc23c495792ae 0x37c072874c9ca7 0x395e1c28a431cab 0x396600d8061196d) (w 0x396e00d805f196d 0x1ab2086c0df0219 0x9a272ec64709b6 0x397e0fc81f30b46))) (q (q (w 0x9aa730c0e101f9 0xcd2731c3a5085e 0xf3472c4e6585ea 0x399e0fc81fd0656) (w 0x39a602280c50695 0x9a2735c2f51199 0x61a736c1f903e6 0x24bc23d418784f6)) (q (w 0x12d426387689cdf 0x4f44334e718dc6 0x27c64f888669ce7 0x16cc2dc86450d49) (w 0x22f4492855e9ceb 0x16dc2d981fd03f2 0x16dc2da8b04924b 0x39de09e833a960b)))) (q (q (q (w 0x2344582896310a1 0x219c45982451cbe 0x184c1574e799cda 0x39f61838e769cf7) (w 0x22cc73c86650da6 0x219c12285b50b72 0x39fe1838e649cf3 0x199467786d3119a)) (q (w 0x219c12285b50b72 0xad40984e819cf2 0xcec16e8137052e 0x2344195830f19c2) (w 0x7f40fc81cb1d02 0xa8c7368245079a 0x4dc72b42b590ce 0x1994468830f0676))) (q (q (w 0x16d415a857f0b02 0x219c73682450b6e 0x219c1228cce856b 0x234433286d29caf) (w 0x16d42dc8307061e 0xad472b88389d03 0xd2a15ac8671d02 0x39406f8cef1cce)) (q (w 0x20e414b82f5119a 0x16d41db858705da 0xa8c73c85b70ffe 0xad419a82dd03a2) (w 0x219c74082451cda 0x399e1768838876f 0x74c31186330532 0xad419a82dd076e))))) (q (q (q (q (w 0x219c7408e6d048a 0xede4bb8484856b 0x2c1273cc2ed12f9 0x39b415a88511cbe) (w 0x23441878950856b 0x82439649518cca 0x19e40d08ddd0e46 0x14c2f185e50c2a)) (q (w 0x33845e486c11252 0x16a41878e7b0d86 0x6f42b482451106 0x195c2c482b509c6) (w 0x39b443385a1117a 0x23441878e7a9d07 0x16d43368e229d0b 0x3a0c4684e238b6e))) (q (q (w 0x16d40f985811ba2 0x21442db81fd0ffe 0x3a12741ce6d1c46 0x7442be8d830c9e) (w 0x388c4288e83031a 0x39b443385b70b6a 0x3912327c2b509c6 0x226407e8d8381ce)) (q (w 0x229c1b784e313c2 0xad41c08385039e 0x193c72f8b0510a2 0x25442bf4e459cda) (w 0x229c42886631c8a 0xdbc72f8381160a 0x39b415a84e30c9e 0xad643385b70b6a)))) (q (q (q (w 0x2512327c2eb1c2d 0xf5c1068c6b18ce 0x2ff430c86150cf2 0x17744708ac50c16) (w 0x91444185a90b22 0xc3c15a88c50ca6 0x219c1228ce110ce 0x15c42398b9092a3)) (q (w 0x177447086c10c2a 0x231432982450b22 0x9144d74b91856a 0x19bc4538b9110ce) (w 0x214455f895110a2 0x2ae44664e1792a2 0x33407482f51132 0xb742d985b90536))) (q (q (w 0x4dc67d4ab990ce 0x91455c833d1c8b 0x234433388a70c66 0x397e31188671c2e) (w 0x1ddc279851d1c0d 0x11e43108371092e 0x674371843d08f6 0x150c32988830566)) (q (w 0x1cb43bd81eb0e62 0xaac6ad4e078b52 0x5ac0b68e0701e2 0xcf4146828f0612) (w 0x91444185a9066a 0x23141378c670ca6 0xbb46adc867056a 0x5743f24e0790ce))))))) (q (q (q (q (q (q (w 0x9bc70388bd0abe 0x229c4288e5f1072 0x385c46886670cd2 0x219c2db85b30c46) (w 0x9b41378e3a9c2f 0x233271dc15d051a 0x192432188991c3e 0xcd41838e3b0abe)) (q (w 0x9142db85b305da 0x219a71dc8671c2e 0x2d0c4684e5f85da 0x2144741c30f1687) (w 0xc1c2da85b9056e 0x16e427f86d29d0b 0x3a1419a4e878b6a 0x219c70b82451cbe))) (q (q (w 0x3a261878e3c9d0b 0x1b4a745c30710ce 0x3a2c4688e8d8a0e 0x333c2da85b9060e) (w 0x38f2747c867048a 0xc1c7458e5f1ab6 0x22f474288a71cae 0x4f419e4d5b9c76)) (q (w 0x22cc43382451c77 0x16d42dc86d30a0e 0x219c1228ced1c2e 0x343e68788669c7b) (w 0x3384428827b0571 0x91471e88d11a1e 0x356c41c8e1710ce 0x22f432589249a1f)))) (q (q (q (w 0x38f623982ac924b 0x20e443386471cd5 0x39ae13d82bc9caf 0x22ca742c15d03b9) (w 0x1b4c27185070a52 0xc1c187832f11a2 0x772745c5b50b72 0xcec09b80f7052a)) (q (w 0x395c55c8867048a 0x356c41c88a71a1e 0xdbc21d8474852b 0x1b4c1d0876509c6) (w 0x1cd4468841918d6 0xc1c184830f1d16 0xd441ed820d052a 0x16e474285570aaa))) (q (q (w 0x150c44185a90b6a 0x214455c826d18ce 0x16346878e571cd6 0xad44628653124a) (w 0x219c70b8d5b1072 0x1d43a64295914e 0x2ae413f8295152a 0x229c6878e5705ba)) (q (w 0x3a0a14acd5b1072 0xe862da85b9060e 0x2a56104820d0aa9 0x219c12283a11a8d) (w 0x2ae473588509573 0xa546ad88391c2e 0x343e04087c69573 0x21441d0833b0272))))) (q (q (q (q (w 0x20e414a8ab91cd6 0x219c1228e171ab6 0xc3c33388d0852b 0x38e445e43a18742) (w 0x8bc4a24ab98b1a 0x356e04183a49a8f 0x19640cb8b9d1331 0x1104337891a973b)) (q (w 0x38e637687629c2f 0x395e433827b1ccd 0x39da498c6e11261 0x399e43382450742) (w 0x29ca378c6f100d1 0x1bc4539c37501e2 0x220c73388a71b6e 0xad446286530146))) (q (q (w 0xa541344e678052 0x70a14ac1f903e6 0x21440cb8e331cce 0x99c12286691ccf) (w 0xad446281f903e6 0xc9c7334e6b837a 0x6f41338e6b0d96 0x7e42da85b903e6)) (q (w 0x162415a88c5048a 0x91473e4267852a 0xb7471d4e6790ce 0x381c41c82991cd7) (w 0x199c33488a710a2 0x399c36586230c66 0x16d42dc85a5117a 0x207c0e986b1048a)))) (q (q (q (w 0x99e433829504ce 0x12ac3198a070a4d 0x191c16e86ad0532 0x1b6c4448839067a) (w 0x74c73989f1060e 0x7cc28c826704d2 0x16cc0fc85b50b72 0x74e14a8867048a)) (q (w 0x1a42133c7190e61 0x2eec4f8c6750966 0x10843b987510e7e 0x183401983d318d6) (w 0x220c2d485550aa6 0xad44628543048a 0x16242d288bd0b7a 0x28c15a88c50ca6))) (q (q (w 0x1b541358269119a 0x22cc14a81f903e6 0xc1c688429583a6 0x2d3422a47518b6a) (w 0x9147324a07886a 0x22cc14a88670ea2 0x3a3c41c4b4d83a6 0xb743538e2f0c46)) (q (w 0x9142d985b9066a 0x22cc14a88670ea2 0x74e5a688cd03a6 0x234214ac3071d11) (w 0xa3a4a8c1d312a2 0x395c15e4b4d9c82 0x219c1228295066a 0x214433781d311a2)))))) (q (q (q (q (q (w 0xc1c667429592a2 0x3446069892e92a3 0x9ac0518abf1721 0x74c46881f903e6) (w 0x229a703c295114e 0x9ac05182951722 0x74c46881f303f2 0x23447038851061e)) (q (w 0x39ea051c86703a6 0xc3c32c8b9d1c7a 0x73c0dc41d3832e 0x72c2af41cf80b6) (w 0x28c2db85b303a2 0x398a5c8c649052b 0x6340f9896d06de 0x28c0e881f9039e))) (q (q (w 0x2e4445e82b5118a 0x1cdc3cc4e079cda 0x13d423786208f33 0xce43bd82cf0596) (w 0x123c16e873f128a 0x16e42958529126e 0xff412288830b52 0xe9420c8a6b0bc2)) (q (w 0x19142a985bf0b82 0xe8c1a88b69119a 0x25b41b781f9039e 0x2ae44338e071166) (w 0x194c051818d03a2 0x39b45c888bd0a86 0x73c68382b5118a 0xce605181f9056a)))) (q (q (q (w 0x22f419c85dd14d5 0x39b40e88b911572 0x231432980a3031a 0x72c2b04339856a) (w 0x29d4229446f83a2 0x190c1a884e30dae 0x106414a846f14b6 0x182c45e86150c36)) (q (w 0x9a42ee8a6b0ae6 0x9142d981f903e6 0x231432980a3031a 0x1ac419c8899056a) (w 0x13d615a88c50b22 0x7e40f981bd04d1 0xcf40668da494eb 0x91421a82ed08ae))) (q (q (w 0xad40fc81cf10ce 0x11bc1a883391132 0x16cc0518a75103e 0xcd41838e869573) (w 0x233455c82ef114e 0xa5441c86230c86 0x29d440f81d1124a 0x23440518867048a)) (q (w 0xe9227ac8bd09ea 0x9ac134842f03a2 0xdbc0fc81cf03e6 0x63415a88c512da) (w 0x9a2135c4f50146 0x28c0fc81f303a2 0x9ae13588b289eb 0x327c2ba83731365))))) (q (q (q (q (w 0x34c1ed86150cea 0x364434a86990062 0x220c2d482ef144a 0x231432980a3031a) (w 0x12ec4338549056a 0x29d613583391132 0x192c40f89a30abd 0x9142db85b3124a)) (q (w 0x2ae62a480a3031a 0x233432182951b11 0x13d455c883914ea 0x23341778d9094eb) (w 0x11bc41c864306a2 0x165440f8925052a 0x16cc2a484f514ea 0x226415a88c50146))) (q (q (w 0xa56433826b0672 0x38ea237c5e11289 0x219c13582451cbe 0x7e40e78c4489eb) (w 0x22f44b6836f0672 0x63415a88c5052a 0x13d441c829703a2 0x91473580a30396)) (q (w 0x7cc134886704d6 0x59465d40a383f2 0x19cc34941cb8b7a 0x7461158944839f) (w 0x270a135c30f0d81 0x2c142bf8851031a 0xa4a14ac5b70b6a 0x1dac44c42b582ba)))) (q (q (q (w 0x18fc35188fc8673 0x16fc4a244f5852e 0x2a3462c476b8b82 0xd445474a75828a) (w 0x2da60ae85649573 0x207a5c8c0430309 0x9c41464c45924a 0x362613a82ae9a0f)) (q (w 0x15d2703c76f0dd1 0x9440e44e2f9636 0xdd44b64e3d82c2 0xc2c5fe4e418332) (w 0x397e2a881c29caf 0x37561fa8dd508e9 0x1b8a731c66b0fb9 0xcd2733c731032a))) (q (q (w 0xc9c7464e6b84ba 0x19d424786909cdb 0x19dc17386929ce7 0x3a1625f89449d07) (w 0x388e462836f1c45 0x1d42743c5a31609 0x135473a47518daa 0x12ac16e847c9ceb)) (q (w 0x3a2e22a828f1d13 0x19a42da85b91cd9 0xbcc12c83349cdb 0x3a3e10386049d1b) (w 0x16d42dc83270d95 0x378a748c8d10cd2 0x16e472e4e93849e 0x14642d983cd0786)))))))))) (q (q (q (q (q (w 0x1074260852a8787 0x3a56217853a9cbb 0xcda74bc72d0e45 0xf543024e99860e) (w 0x68274dc5c30d22 0xc2c39a4e979d2e 0x395407d4e9d8622 0x238274fc1450016)) (q (w 0x6e2750c5dd1502 0x396c3688e551a42 0xa8415b81330cda 0xf341e481fd03f2) (w 0x3a8e3b78bd29cb7 0x27ba752c0290dc5 0x1c405049ef886a 0xf240fc8d2101ee))) (q (q (w 0xf344e28131021a 0x2860fc81fd0656 0x3fc5468ddb0e99 0x23c418186fe821b) (w 0x7f42dc81f3019a 0x57c58d46ff8b66 0x16a40e481c702c6 0x3a4c30949c59106)) (q (w 0x22f4183816b066a 0x188c32184c712ae 0x1bfc478829304e2 0x38444c82ed198a) (w 0x2a3407d874d019a 0x20e443388830b52 0x22cc466800b1d3e 0x98468780f88dff)))) (q (q (q (w 0xbb44c28ce1019a 0x255e74f8839028a 0x5942b34d0f9166 0x72417882df02c6) (w 0x207c12e81c119c2 0xac407880ef1a1e 0x1bfc428826f061e 0x219c44185a9028a)) (q (w 0x19444598e9f1072 0x1d34063891a8383 0x3fc54680fb192a 0x338237fc66f028a) (w 0x255c40f825d05da 0x20e437f885110ce 0x22cc0e088a71d3e 0x38470f88988383))) (q (q (w 0x6346b688c48dff 0xc1c18581c7138a 0x346c3e34957866a 0x3e4033895704b6) (w 0x1d3405c82830dfe 0x3a7c41c814505de 0x57c43f4957903e 0x220c2d489c58526)) (q (w 0xcd41888119192b 0x3252687c04b067a 0x3340258d0f170e 0x207c54680fb12ae) (w 0xbbc0a288f50ce6 0x70474f88390ca2 0x1d324abc8b310ce 0x2a3407d80710dfe))))) (q (q (q (w 0xbbc0a2895701fe 0x3a7c0e0883910ce 0x46419b46ff9166 0x2144187898512af) (w 0x70417788f50dfe 0x22cc74f883910ce 0x1bfe1fe83ba8383 0x9bc2d984351d15)) (q (w 0x343e0c68576992b 0x634033825d038d 0x32943e34e8b903e 0x1b543a88981085e) (w 0xe5c2bf475190ce 0x96c71988c51ba2 0x16d40f980830f8e 0x19c2db81fd0ffe))) (q (q (w 0x3a4e71988c4872f 0xe5c3e3866504b6 0x219c0338e8b0106 0x38a4481881f10a2) (w 0xe5e5718751119a 0x2342745c2f50d31 0x290c45981c1072e 0x1d444668e29028a)) (q (w 0xe5e0e088d11166 0x39d444c80d91929 0x3a0474947518daa 0x974080833500ce) (w 0x26140668867103e 0x80c83910a2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,10779756650938334606390874889960962898313741484036),(5,1310855),(6,117110136438931),(7,4353872999243007352887),(8,1805979735667294212),(10,127008694263955),(12,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,657604719426961424),(26,62871669684270893737582734),(36,67),(44,553978492321488944),(68,127008023134406),(80,76775460515142781065568416),(81,1925297),(82,1107986125593821247),(87,52292129844532700460974216),(110,5598172856964450364400384191070212),(122,84024698282161779601981458),(128,581898920562542924254703059004),(129,1613957),(134,1058467972652466322),(137,36875705900513246224818197),(146,125908847091925),(150,118209782284435),(154,46733271162933),(165,222108194734179),(166,218259904036963),(167,92919471177863),(168,224307217989731),(169,1031445275242807444),(183,10773348923201055662084),(184,10773348927599370608644),(194,810742502202318980),(195,8412674664949647474820),(196,1026919682362613892),(197,1040456870329131143),(207,10846928735012546469894),(208,10847144907794660253702),(209,10847144912193109417990),(219,609136625549358428175966994566),(220,1035923583082487942),(221,1035927981531652230),(224,129201139941472),(229,563006585048571945),(230,9076843046387410346119),(231,69827377856572),(232,2150158270771006118244577152696359),(233,38387232159450402621153321),(245,1806001728584532012),(251,12685050031),(268,810740302977540228),(284,135252212621487),(287,8191282198221545406598),(289,16040902799),(307,1319612968828518444),(309,572017632124346423),(316,15089697890763104739346),(330,609137532280639129346793545781),(331,103366241058964),(336,135252682399925),(342,34088551759894),(346,90713736257556),(347,12752183462),(351,69827377741886),(360,155039394127890),(363,1153061705090981983),(399,9408893424920318804130),(412,1058466873141010516),(415,80273342496835),(419,216060880781411),(420,887298196832829572),(421,896305396087570564),(422,950348591616016516),(423,124804368744580),(427,1459212463857246212),(428,1459221259950268420),(431,112713230590085),(438,125359158239381),(443,1468220762757849094),(444,1468229558850871302),(454,1035945575865442438),(459,1058445425214488663),(461,14647174191377277050886),(464,1058464114294644791),(469,135254830178519),(472,1053968221987332231),(475,1108007568553730214),(477,15053020595190753755202),(479,923326993851793540),(481,9335110963770315677793),(482,932334193106534532),(485,986377388634980484),(487,119860593524899),(501,108313439215748),(517,81922005327925),(523,1071978770998018193),(543,14757800630218742456338),(550,981902380739747986),(561,120960574849172),(565,9445872501804441968788),(567,2251609940426824538008949281472556),(571,51682885550102),(574,1153060608667254972),(577,14899929286),(580,15101255887),(586,52232909922324),(588,15503909074),(593,69827377766465),(595,9408884439714383601799),(622,138553499295956),(624,959375034069352613),(634,77682818922107459954049172),(674,213861857525859),(678,309520677154868823049275588645),(684,743153319124181060),(685,5192923329947630627136762545610900),(688,1062977070777794724),(691,1416241616446957777358985134688689933623803908),(700,6161744005855072501830),(704,1071984270166769830),(706,125906229469331),(742,13429788191944442740780),(747,130307430383788),(748,138554371571884),(757,13503584176538181550126),(762,139654017630414),(763,131407076245678),(764,139654017433774),(772,1139531666433941652),(777,69825297104947),(807,454899300049502253),(831,14352134411077055889466),(838,4612172464368527114300),(853,1148536116574019782),(855,631423777164660390964994629766),(864,69826371108926),(865,572008834085085206),(871,1153061708313116862),(872,113260906021007),(878,1751936540138848260),(879,53332018872340),(880,1769950938648330244),(881,1787965337157812228),(882,414377898519330836),(883,1751958533056086060),(884,1823994134176776196),(885,3318039),(886,1842008532686258180),(887,117110136324243),(888,2435051291319650533380),(889,3318025),(890,3350793),(892,3350797),(895,123314529255307582965866562),(896,3350805),(898,17114521813),(900,139104663273524),(901,3350807),(904,3350811),(907,3219749),(908,3252517),(909,3285285),(911,3350821),(912,3186983),(914,3252519),(915,3285287),(917,3350823),(918,1769972931565568044),(919,14646976032994075500562),(920,1783483730447679532),(921,14757656497436332810258),(922,1819512527466643500),(923,1842030525603495980),(925,14905230450026009223186),(926,14352044320389790793794),(927,14499618272979467206722),(928,14794766178158820032578),(929,3187007),(933,3350847),(934,129202415255684),(936,77078356111403520249749557),(937,3252549),(938,3318085),(940,3187015),(942,3252551),(943,3285319),(944,3318087),(946,14942340130748496445506),(947,99515802632276),(948,14610298737421724516418),(949,269902968825080357342314709038),(950,60480052568102),(951,56631627014151),(954,3318097),(955,14757962780698666025018),(956,3187039),(959,3318111),(960,563007134804705316),(962,15053110685878018850874),(963,14499708363666732302394),(964,14905536733288342437946),(965,756685010740740136),(966,1026900988382969956),(967,307042076661112988414421516332),(970,954843394345042004),(972,1652879341253935148),(973,80273342496832),(974,1134987379439861884),(975,1143994578694602878),(976,963850593599782998),(977,819735405523927094),(978,1035908187637710950),(979,1008886589873487968),(980,810728206269186100),(981,77078097870495646521802942),(982,1153060604975915181),(987,553978492321488928),(988,1053969319149887660),(998,125908847075538),(1000,15053034108739421585474),(1002,73753035317191154398240964),(1004,8818588628804915724369),(1006,1108016365720871127),(1007,4612176960270029594628),(1009,130299107868720),(1010,35737685082148),(1012,1153060607592603709),(1014,120960573808661),(1016,122604070322279),(1018,140754602959068),(1020,5132068673491827663548964063805472),(1021,572010485164728352),(1024,38387748641262869798314016),(1026,8781695141208258961583),(1032,4746623651983288989274405549965447),(1045,3984965149811403989012),(1056,1031427681311695017),(1057,604183958513249628683049336892),(1068,8449568142649491169340),(1079,3984965149812410720297),(1081,3837377668281373466665),(1083,9335065928322052685958),(1085,2150098844208105591415719610859524),(1086,1031424932129874068),(1087,2150098844208105591415721020260358),(1090,73752887527039391577047177),(1092,35737685065760),(1094,8560329705973257527462),(1130,126456051867702),(1131,51682885672982),(1132,563009333223923780),(1133,69825297276990),(1134,8523332619641111781512),(1135,1071984270166614182),(1136,69827176489022),(1137,8560329705973257527465),(1138,1153061708313116883),(1139,4686004479955556556822),(1140,1013432525396541492),(1141,51682885394454),(1142,531458844581601302),(1143,9445881522748330311893),(1144,50583374045204),(1145,140202632470738),(1146,69827377725500),(1147,114905475432480),(1148,1843336),(1149,4353927054535982620742),(1150,120960574963893),(1151,311992929939422362203222278210),(1152,9408979022453115945148),(1153,15100706952),(1154,9408979012007419617453),(1155,60480052396080),(1156,9127592000),(1157,17114259622),(1158,17114259634),(1159,128099816046632),(1160,9003074083391570215081),(1161,1040457422433869993),(1162,9076843046387410722982),(1163,572025880072536158),(1164,30240126828564),(1165,135255031472338),(1166,572017632124526614),(1167,53332018757652),(1168,1099002018432434381),(1169,9445881522748867313852),(1170,1058473467928977508),(1171,14899929223),(1172,572024229194113079),(1173,1026943867390058592),(1174,69827377872958),(1175,2435213424755130548228),(1176,3173137230899041058820),(1177,120960574922900),(1178,105007722922016),(1179,5132068673494926748087891515539488),(1180,756686656652083240),(1181,17114521798),(1182,819737051435286580),(1183,1143996227424780340),(1184,69827176415294),(1185,69825901232176),(1186,262470492037476332793191841836),(1187,1098995419684708499),(1188,968383332164452484),(1189,135252212596799),(1190,73753035317174660314341540),(1191,140200484724914),(1192,105007722962992),(1193,104465886945415),(1194,47834460618772),(1195,418870503634599957),(1196,9408893443614701092999),(1197,17114521810),(1198,127557107761288),(1199,1053947328648847525),(1200,118211594346631),(1201,572010483352526896),(1202,8523292078996316242052),(1203,135254360244403),(1204,468430992873914404),(1205,127554691555464),(1206,56631627399206),(1207,8560329682331811217544),(1208,1148541612789596302),(1209,15101255878),(1210,572022030171070526),(1211,14161469606),(1212,1139534415481462938),(1213,140200014921894),(1214,382843355748802580),(1215,1148557008301629628),(1216,140754602959056),(1217,69825901346878),(1218,32989040254996),(1219,77077581113934462802067592),(1220,69825901404230),(1221,118209782366374),(1222,8486470663837037428870),(1223,69827377766453),(1224,68726255484988),(1225,10738630801),(1226,88515048603696),(1227,1310865),(1228,571992890495352870),(1229,35738154696721),(1230,53330676531217),(1231,1044961022799683748),(1232,45633759518740),(1233,743151116342337574),(1234,9445881522749001547998),(1235,6328078755365810186472406755085999035270105989186425964249092),(1236,463926290647785513),(1237,623995532908949338447685451972),(1238,9335106447525834768546),(1239,35738289045521),(1240,32989040255012),(1241,262473514794756239832709087236),(1242,4612172464368527048740),(1243,572010484829143110),(1244,436899746759057425),(1245,76473561146694288360972484),(1246,76473634987712128721838227),(1247,1098977826827305021),(1248,531458844581601318),(1249,571992890495377446),(1250,262463237818372264576912883718),(1251,3984965149814021595204),(1252,74357940971350594772287636),(1253,75566866777478066511241399),(1254,604186074354943536038968729682),(1255,3837377660034230853670),(1256,454892702644117542),(1257,77077654932443652016119970),(1258,572010484829167686),(1259,69827377856604),(1260,42041825443638678169279933591151755396),(1261,50583239802933),(1262,53332018872373),(1263,15369674899),(1264,423386199433461815),(1265,1148555905367113890),(1266,562985691106377760),(1267,68727664549933),(1268,38388007008286933571305521),(1269,53332622442513),(1270,563000535318700052),(1271,563017029469773901),(1272,68726725238869),(1273,55313042251845944516321374),(1274,1098981675453816996),(1275,8634116660276118233255),(1276,860257356004376686),(1277,67623992074260),(1278,35667370430758767011749926),(1279,563009333223923732),(1280,1004420926618452022),(1281,68725651431484),(1282,563000536661000252),(1283,720650713344696405),(1284,454899300049428518),(1285,1098977826827509908),(1286,9335097462319832473764),(1287,108307600261140),(1288,468429891953074224),(1289,53332622876704),(1290,9408965512754617868478),(1291,75566940623001157109170323),(1292,122602056810528),(1293,9445881522749001547966),(1294,8560320698775009263749),(1295,68727664844892),(1296,1148555359906676919),(1297,68725651243059),(1298,563000534983155732),(1299,135252682399795),(1300,9371909852130196578344),(1301,75566940623001156706558099),(1302,1040423327438913576),(1303,53332153114644),(1304,7674566190327676371077),(1305,53332153114677),(1306,81917978796085),(1307,1187976),(1308,16510574807),(1309,68725181423666),(1310,135254830145749),(1311,68727664451629),(1312,139654017376430),(1313,11342708884),(1314,292766963879641105),(1315,9298257996474201030804),(1316,1013430876867526816),(1317,14295670944),(1318,130299510718512),(1319,486445941139071012),(1320,77380587633871627382128813),(1321,68725315903508),(1322,68725315903541),(1323,4353927054535982473286),(1324,77380587633871626778149068),(1325,69827176489054),(1326,68725181661204),(1327,9408915964908889538722),(1328,127008694296791),(1329,135254360244371),(1330,118210789040275),(1331,1098981675319574549),(1332,9445881521099733999806),(1333,4353927054535982620710),(1334,1107994922022486151),(1335,99515734925349),(1336,117112082825397),(1337,35667149065317486306836487),(1338,1040455223880638626),(1339,1384469),(1340,9408893420521936748706),(1341,35737685065745),(1342,11208491143),(1343,572013784303329321),(1344,4538430527368699109446),(1345,1153045214430601376),(1346,1153060607928934560),(1347,1153045214095081632),(1348,68727664844860),(1349,9076838540034976899143),(1350,1310853),(1351,117111142907997),(1352,121504558719036),(1353,114362497957957),(1354,468429893160902701),(1355,1035944471051493460),(1356,9076843046387410083975),(1357,4058752127208035762214),(1358,69827377815646),(1359,124807187701924),(1360,15101255815),(1361,124806717800596),(1362,8781690634858913120422),(1363,118211795779765),(1364,123709756727494),(1365,140202833797318),(1366,138551150108844),(1367,125906229543045),(1368,633902377769191259588846256290),(1369,633902378470221580884208165026),(1370,127006345191605),(1371,896281203341713490),(1372,117107921231941),(1373,1044962121102721159),(1374,140202833797330),(1375,12282282047),(1376,12281438247),(1377,1098995421160833093),(1378,572016533284118576),(1379,9408965512753543241791),(1380,9408893420522138075298),(1381,68726255427661),(1382,42041784819391696973260029895880982608),(1383,50583642480708),(1384,1134986279256465449),(1385,14429905059),(1386,1099003665552130196),(1387,68725181661237),(1388,79169132568617),(1389,1040455772025577641),(1390,1135007166018068534),(1391,1135033556780195901),(1392,1098995416999551045),(1393,17114259637),(1394,9261364533069014925476),(1395,633902378211967181993612247202),(1396,46734747664437),(1397,959359089606967336),(1398,17282012711237326575327518455906025508),(1399,1035926878865449012),(1400,35738288914449),(1401,125356406022196),(1402,139653278580841),(1403,125356540239926),(1404,138553766936681),(1405,125358553505876),(1406,7785350250756844961924),(1407,8117526758669507674244),(1408,5192923331761572835450359744471250),(1409,9408979013657022865618),(1410,1058473471284535465),(1411,454896551270432809),(1412,9003002017000365129797),(1413,563005482785480745),(1414,103908211294240),(1415,7047444454062500708488),(1416,1098981675319574661),(1417,1747442840008957956),(1418,4612172464368527310884),(1419,53332018831392),(1420,130307430383781),(1421,2150190453584585897409895756611588),(1422,9445881522749001416894),(1423,69822679752751),(1424,572022030372397118),(1425,15053020599039849799746),(1426,138005219827910),(1427,463926292258414633),(1428,35738154770464),(1429,7181500464),(1430,46732935602212),(1431,531458844581347347),(1432,36876591420795475506798642),(1433,53332421550148),(1434,69825498669088),(1435,572010485097603104),(1436,5963285945831363328468749115490310),(1437,400189345532024710323142247254707551936518),(1438,10293760628022785482818),(1439,125908377288852),(1440,633901773675243358091503009859),(1441,75566940595984506878935166),(1442,743169262042349609),(1443,9445872510600199241915),(1444,7674777876553801015436),(1445,35737349496864),(1446,720655658999259186),(1447,35667149065325183895003177),(1448,9076870068535266394319),(1449,936862535100989575),(1450,140202162667727),(1451,139102516822221),(1452,119860593524800),(1453,77380661434351023514378446),(1454,4353679326865501896711),(1455,1144034165945630846),(1456,68010268644528307246350356),(1457,130299510718544),(1458,7181500496),(1459,1099003665686372500),(1460,9003074083391570214949),(1461,16913301571),(1462,69827377799228),(1463,4612154448320481894436),(1464,38085074315869460290191404),(1465,495453140528439366),(1466,1098999269653364757),(1467,8389484636),(1468,4021827107814434635808),(1469,4501537032622733484087),(1470,14430101702),(1471,68725651284027),(1472,8389361723),(1473,9408965508355497582782),(1474,4353900032388126597161),(1475,572024230804594735),(1476,6174711875),(1477,572022030170726447),(1478,69826908086334),(1479,3984965149810598518789),(1480,810742502202318997),(1481,127008492937426),(1482,3099395315889445421062),(1483,1098981675453816980),(1484,1153061709319749815),(1485,58830852235300),(1486,38387232159441056772317225),(1487,657605269786755136),(1488,30239858483222),(1489,4353679326866038972454),(1490,4501537035372787810354),(1491,1157564206750924981),(1492,563000535318634528),(1493,563007134804648013),(1494,4612172464368527310916),(1495,563007134804615245),(1496,122609975935040),(1497,4353900032388126400519),(1498,4353900032388327940143),(1499,486445941273698340),(1500,35667149065323536439697440),(1501,1459212464192790532),(1502,860252403705200678),(1503,11732696752056584101934),(1504,486445941273698372),(1505,968378385771675814),(1506,77380587498732848476881044),(1507,69826908086366),(1508,69825297129531),(1509,3431436709216217350150),(1510,134702322122836),(1511,572025879535558743),(1512,4353900032388327727111),(1513,47834460635158),(1514,105016044560416),(1515,35738289135648),(1516,9445872513900345000045),(1517,4686022498754461556768),(1518,108312969494662),(1519,3837107435808439205893),(1520,1026940575633997924),(1521,123314455468331288261861442),(1522,391858251249369095),(1523,15503909077),(1524,138553499295951),(1525,860257356004376670),(1526,14430027871),(1527,5435913577717680563731221784428548),(1528,563003285440184388),(1529,3837386693623241170985),(1530,135254830145715),(1531,468429892288651341),(1532,14429184071),(1533,58830852235332),(1534,572022031244574779),(1535,5839020054),(1536,698225990771489792647470661644),(1537,1107989974220161063),(1538,70730204196258027511496836),(1539,68725181653069),(1540,1393962650317358500624415881583126218140696582),(1541,68725651497020),(1542,3837377684774584655877),(1543,14905446628855839596585),(1544,571992890025566240),(1545,495452590638030889),(1546,981902380337037398),(1547,9408843900169905340502),(1548,38085074311363111413989420),(1549,3837377684773309620260),(1550,14899929159),(1551,1044962121573073032),(1552,68723839180832),(1553,68725987065888),(1554,122408425186410819356295234),(1555,119688342092277903713206338),(1556,572024230267830327),(1557,3837377684774584688681),(1558,1004420928631717972),(1559,131400163115070),(1560,127005875388585),(1561,122609976574016),(1562,3837386691973973729321),(1563,563007134804607024),(1564,423386197419933718),(1565,134153036538019),(1566,1130537659036631188),(1567,1108007568553951303),(1568,74357498236003469619675302),(1569,68726725247067),(1570,1058473467928412200),(1571,15503966423),(1572,135254360342735),(1573,1044949476047986823),(1574,454893802491289620),(1575,127557309087877),(1576,8560316187478465282246),(1577,3837386668332997222436),(1578,131407076245695),(1579,123314344747336099095494722),(1580,1040453574143000708),(1581,604181540181999570305777287332),(1582,76473782561597640269111313),(1583,292185285143143903719556767776),(1584,9003056070092773687460),(1585,1468220762757849127),(1586,463926291520200745),(1587,463906499438460975),(1588,4353895502396998729735),(1589,4353900032388126875727),(1590,3837386691974577709063),(1591,140202431144134),(1592,42374132388109497791028127430919815206),(1593,563017030878896181),(1594,230282539526695494737429979142),(1595,53332622876737),(1596,571992890830938144),(1597,1153045214564835488),(1598,140752589545632),(1599,1013430876397756576),(1600,633902378359595182179011248302),(1601,66800826099900788803485832),(1602,12148015237),(1603,633902378470239620021729198242),(1604,1031427680908943508),(1605,1139534415078654100),(1606,4612154448318535573557),(1607,1107986125593673863),(1608,125355600715816),(1609,87970863521925),(1611,950348591616041092),(1612,53332488224785),(1613,1187975),(1614,73753035317174659844440212),(1615,30225949706249592599789572),(1616,81919790997589),(1617,1468234508263809030),(1618,4362584081),(1619,69826236964912),(1620,67102983902949884982067334),(1621,572022030170832955),(1622,959370086871089300),(1623,572025878663045180),(1624,135254360367302),(1625,572024230804963407),(1626,70126147096801536703266948),(1627,8191336257911895769230),(1628,1099004217925476562),(1629,59380540940324),(1630,123314935137726998784917554),(1631,68725181661252),(1632,1031424932129833108),(1633,98410317651988),(1634,46733606690866),(1635,1013431976714305681),(1636,563005483121025065),(1637,68725986992195),(1638,454892702778163205),(1639,35738289086512),(1640,563009333223759925),(1641,572010484829167681),(1642,9445881505702812704928),(1643,35738289086496),(1644,1843335),(1645,114362498449541),(1646,5704802357),(1647,35738289086505),(1648,571992890830938160),(1649,562985691710398496),(1650,47834460618805),(1651,1148545463832297679),(1652,4686004455216075153430),(1653,69825498636355),(1654,105007723020336),(1655,9408979023553500029150),(1656,4353895502396998885398),(1657,35737685082132),(1658,35737819324436),(1659,46733606707253),(1660,6161744002556537618502),(1661,1384608),(1662,123709958094993),(1663,53330676531260),(1664,981901280825409620),(1665,68723839320096),(1666,68725986828350),(1667,32989308690468),(1668,90720447922309),(1669,1384596),(1670,609136323244116548223835111558),(1671,6161744005855139651654),(1672,210469755947025351500909035524),(1673,1139534415078768836),(1674,1153061708312993982),(1675,1139534415078768788),(1676,1148557009039925461),(1677,1212561),(1678,1148539962515521678),(1679,92919471177873),(1680,11342610577),(1681,1098995421161300116),(1682,292768063391268881),(1683,572025878461554743),(1684,35738289143825),(1685,69827377815614),(1686,1013431972687224913),(1687,1013427027905642644),(1688,130307430326444),(1689,77380661420849021262217422),(1690,9003074084491283415253),(1691,4686035998007800373303),(1692,81917643235378),(1693,531458295094239270),(1694,1044962120297414791),(1695,139102651064525),(1696,8389140497),(1697,562985691240636436),(1698,9003042531802678108308),(1699,2251609936497372893390938420232236),(1700,125908847075476),(1701,125908847075509),(1702,140752589652176),(1703,117110136520868),(1704,122060220833975),(1705,127557309071529),(1706,35738154827793),(1707,15100608533),(1708,69521499588933697965695072),(1709,127557309087889),(1710,139654017433777),(1711,9408852908469007302810),(1712,1153061706366836926),(1713,77078356151936474907336882),(1714,495453138984640553),(1715,562985691106394148),(1716,122056529363007),(1717,15503909011),(1718,1040435979809603750),(1719,1062977070777794597),(1720,53330676457520),(1721,1044962121103302792),(1722,8154397717272777048200),(1723,8154397743112306958472),(1724,121509995208849),(1725,1134976383651856436),(1726,968387732627292295),(1727,140202632470741),(1728,1044935730206638215),(1729,129206911672454),(1730,1144006672785416293),(1731,2576128490155799620174094440783916),(1732,531458844850053158),(1733,5963320608758734235036160794886150),(1734,1040457421293019305),(1735,15089819494550180372486),(1736,563003285440069692),(1737,119859586490514),(1738,1053966022494265479),(1739,116560313360519),(1740,5192923331761572821935160869372066),(1741,252559716987521837668862312452),(1742,563000534513369133),(1743,311992929976338370547801489474),(1744,1468229559052197894),(1745,572017632325853246),(1746,9933226017),(1747,468429893161033796),(1748,109407715909654),(1749,1107986125593845895),(1750,8301971678658546483336),(1751,170158797759864816824706172686144343425028),(1752,1098994319703179412),(1753,68725987065921),(1754,9408663734184577466400),(1755,531472588476825619),(1756,10773348927599706152964),(1757,1843369),(1758,14315123789751604518916),(1759,9335097462319832539309),(1760,125908511531156),(1761,99516540919941),(1762,12148015251),(1763,53332488618001),(1764,17047142519),(1765,14362787959),(1766,68726389776420),(1767,77078245480481981489201327),(1768,631419243840446821342454792354),(1769,57179973738535),(1770,4686004471161141469263),(1771,2515291169097210980392989583048770),(1772,122060220457095),(1773,122060220211335),(1774,17614380564842425028692158333682303012),(1775,572022031244812375),(1776,30830486412040401280090116),(1777,2576128491667288936085707345477676),(1778,8634089656273022886021),(1779,1148557008301703351),(1780,53332622811168),(1781,262463237744553761983627837444),(1782,17614096554156082120668583234478915601),(1783,9076870067985376010409),(1784,792726454291169425),(1785,247607956756593339174915981316),(1786,262460819745340580137078677510),(1787,572017631654699070),(1788,1008926177124515936),(1789,262470492037476332790507159556),(1790,122105418783588137889505312),(1791,35667370430758766541848598),(1792,122060220809399),(1793,122060220588179),(1794,454892702778335252),(1795,122407539720160235898421252),(1796,17047535735),(1797,1071983716921057446),(1798,14161494171),(1799,999917325514866823),(1800,14161526967),(1801,2028404386586195586886435954900998),(1802,4686022498755199959119),(1803,123709488275639),(1804,8560329705974398263431),(1805,119687567288493311217205314),(1806,572010485097619518),(1807,68725181481013),(1808,14765695109),(1809,1058446529088241735),(1810,563003285440184340),(1811,15771959401),(1812,1058445428234625111),(1813,262474119257666047147430658054),(1814,9445872513899807867061),(1815,1315888263718934519309604655732203339942871044),(1816,463904850171043881),(1817,3837386668332997222408),(1818,50583374045237),(1819,17614096576439607659654618920056406020),(1820,1472713363241877508),(1821,53330676514864),(1822,3837377666631099293704),(1823,67103315620048850452799526),(1824,463926292795170823),(1825,2535571103424878000936832075251758),(1826,1384481),(1827,11342708757),(1828,129207985938601),(1829,8671001131873198596118),(1830,9445881521099197178046),(1831,38387748645770867539173426),(1832,81917643251765),(1833,4353854987594686193683),(1834,129204764188806),(1835,572022031244599355),(1836,8191336262859966857351),(1837,8670969618226652553376),(1838,6510190624),(1839,32947065962167475334619174),(1840,14295392392),(1841,130857387729111),(1842,68723839320112),(1843,17613609726801645310645872814238875652),(1844,7342691439533838475398),(1845,35738289143849),(1846,140203504967863),(1847,2393539759583294909731088946479108),(1848,262471398990104467993576652804),(1849,68726725271643),(1851,53330676531248),(1852,382843356084346900),(1853,4686004471159463534630),(1854,105009870544944),(1855,105011749593136),(1856,8671010168207565119543),(1857,68726724976693),(1858,20771337609745776058621987510689316908),(1859,129208119910569),(1860,1153060608666214461),(1861,68726725247041),(1862,68723839320109),(1863,495453138984509485),(1864,140753260437630),(1866,9445746397716004733073),(1867,262474118076930293647676858374),(1868,105007723020320),(1869,563017031013433421),(1870,14905541226988472623148),(1872,4686004476659773259838),(1873,3800484190580992688135),(1874,14647012052442963582982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36741018d2d0c19 0x19dc5444c958416 0x16a464a8e130e62 0x387a696c28d1106) (w 0x1d444668e7585de 0x39b441c886710a2 0x22cc0e088d1072e 0x14c3718d2c9d27)) (q (w 0xcd44e082b1044a 0xa3401781451106 0x34b6177898504de 0x188c3188ac31919) (w 0xc2418686d30012 0x16e464a8d2d060e 0x33444185a90b6a 0x2614146802f028a))) (q (q (w 0x1d44466850705de 0x2264067826f0caa 0x141c08081bd1d26 0x23341778985028a) (w 0x219c73688510ea2 0x20e40e088d11166 0x11240864101872e 0x229c27f814512b6)) (q (w 0x22cc0e088d10202 0x165c2ce8c448203 0x402086c1010b12 0x164408041c18b3a) (w 0x384c101828c872f 0xac417680ef19c2 0x392444c843517ca 0x9bc4418597117a)))) (q (q (q (w 0xc3c328810d1072 0xe5c4628b0510a2 0x4042c481c1103e 0x229c33582948ea3) (w 0x207c1cb88c50ea2 0x20e408085890382 0x270214ac867021a 0x20e445985071d02)) (q (w 0x214432b8867021a 0x6340e0881f160a 0xa5446886650afe 0x16d41cb88c50b6e) (w 0x38b2080c1010b12 0x349c67088cd05ba 0x396a086c5b30b72 0xcec3e383070286))) (q (q (w 0x214409e810113d6 0x146412e86d9021a 0x145c433810111a2 0x11b41e683c90a32) (w 0x207c08088d109d6 0x31740a187c6821b 0x23341838e5b0c8e 0x4042dc8a9d1306)) (q (w 0x145c13d8c31118a 0x11b41e683c90a32 0x43408088d109d6 0xcec6f687c68383) (w 0x4dc0a183fd1bd2 0x3874050822d136e 0xc3c73d88db0d82 0x16a45e481c110a2))))) (q (q (q (q (w 0x146428b86551106 0x13ac23683cd0792 0x219c086810111a2 0x149c744833c8143) (w 0x40409e81010b66 0x28fc2f18e84821b 0xbbc5e788f5095e 0xc4408688cd0ce6)) (q (w 0x16a412e86d9199e 0x28441c85191106 0x40446884eb1792 0x4f4080410d903e) (w 0xa5630a85728383 0xf262ee839794b6 0xadc743818d118a 0x145e08084eb0caa))) (q (q (w 0x236c4c18e23136d 0x4042758517060e 0xbac0b4828c8a2f 0x684391872d0dc2) (w 0x1b044db822d0ade 0xc3c07780f111b6 0x16a413786c31386 0x4042758bc91106)) (q (w 0x5a428b885082d3 0x20e4468810d037a 0x402050c8670142 0x207c12e810d9ae2) (w 0x2b8c41c886702d3 0x33467945178142 0x31743e38d210d87 0x22ce57180a08ea3)))) (q (q (q (w 0x2434136862b0ea1 0x22cc41c85170b72 0x1b6c050810110ce 0x146405086b11d22) (w 0x82462945178202 0x13947408945118a 0x12ac20d852709c6 0x397416e86ad126e)) (q (w 0xc2418681c1067a 0x220c2d985a90b72 0x191c080851710a2 0x97473b825d1072) (w 0x4f429547518202 0x28fe20c84ab1167 0x1bc416e813f1bf9 0x574014829f0dd2))) (q (q (w 0x29cc7198db70386 0x23143118633032e 0x16d42dc8e4d0d96 0x28432a88830b52) (w 0x39fc080851710a2 0x38a428c86db04ba 0x2b0e0808867119a 0x6341558da91ba1)) (q (w 0x16dc0fe87ff03e6 0x16de67f810083e7 0x149c20d84b11289 0x397444185a90a52) (w 0x13944a247ff8202 0x96418487ff09d2 0x16a419e8337044e 0x145c4288e5d1106)))))) (q (q (q (q (q (w 0x395469047ff8202 0x14ac20c80b70126 0x1ffc16e86ad0956 0x1f1c0a180810382) (w 0x191c3a88c5d103e 0x20e405185b30b72 0x34843e340a38202 0x2334714833d04c2)) (q (w 0x207c0e082f510ce 0x20e405188cd1586 0x219c0b480a390ce 0x16ce07886e282d3) (w 0x1cd23a8cdb71872 0x392c37488bd02d6 0x11dc462843d06ea 0x16a415581f308f2))) (q (q (w 0x5a405086551106 0x9bc147828d005e 0x7ce051851710a2 0x1d4439882590219) (w 0x16a4184830d03e6 0xa3401786551106 0x145c428826f051e 0xbb40808cff0146)) (q (w 0x5ba086c8670146 0x1c643bb843d174a 0x1cd439881eb0dd2 0x7ce32a88830b52) (w 0x82c19e851f0c19 0x67453945a984b2 0x1b6c34581f30ea3 0xc3474086cf118a)))) (q (q (q (w 0x14642da83070612 0x6f405086b10caa 0xbc27284e302d2 0x9bc14685a9051e) (w 0x2144051810d10ce 0x219c67f81010a2e 0x28c43382ed0202 0x8ac11785728143)) (q (w 0xa8418385b68147 0x43605088a70cde 0x231450487dd1179 0x18641608a5b031a) (w 0x19bc2da8b4d04da 0x4dc18380a1114e 0x97419e813f0f8e 0x5a608688390202))) (q (q (w 0x2d0a0f9c26d1805 0x19bc2da85b902d2 0x5a618380a1114e 0x33428bc07b01f9) (w 0xa0c0d5828f0e9a 0x207c15d82b704da 0x284453866f02d2 0x436183810d1072)) (q (w 0x219a0b4c0e701f9 0x43643385b7021a 0x28445383a10b6d 0x436433810d10a2) (w 0xcd44e081bf0519 0x4438345a984de 0x5740eb45b581ea 0x22640e08a128b6f))))) (q (q (q (q (w 0x4022dcc10101d2 0x264c3e3474d9426 0x1dde0808137027e 0x149c3a684ab0671) (w 0x20e42dc81010eee 0x43219cc0a1114e 0x436433833905da 0x70419cc25d0675)) (q (w 0x229c33782a1060e 0xf0a0e0c81f0142 0xf0e41c8101089e 0x4041e18d051199) (w 0x20e40e088510742 0xf0e43380a1114e 0xe8408082dd19fd 0x21441e180a1114e))) (q (q (w 0x70643388390382 0x27721d0c13f1a49 0x7041e1ccc50c3e 0x219a0e0c10110ce) (w 0x138c6a88851173a 0x23141b780a1114e 0x23cc335810d11a2 0x22642208483090a)) (q (w 0x284453881f0382 0xe7a0e0c10d09c6 0x116403883510706 0x28445380cd1caa) (w 0x70429584191a16 0x40425e8867027a 0x16e41e188388b73 0x342a2dcc10110ce)))) (q (q (q (w 0xcac72c474d9b06 0x354424188f30e9a 0x7042dc88990882 0x229c1e681fd03f2) (w 0x28608684e30142 0x165c492410d9c4e 0x2842c483c31072 0x1b8a080c10d0202)) (q (w 0x1674050410d81b6 0x40608088668383 0x226472485971179 0x70440f80a10202) (w 0x4061fe860a8143 0x1d940e0c1610e69 0xcec08d833483f3 0x14402b81c683fb))) (q (q (w 0x300c0e1432b86f2 0x10041fb860a879b 0x1d361788e9c8b73 0x17046f14777867a) (w 0x1ae4305860717ee 0x1f1e595830b0622 0x377c31085e51675 0x1cfc39580c10cf2)) (q (w 0xcac3ad87630dc2 0x4023eec0550682 0x11d459587dd1baa 0x1ffe2838de68fbb) (w 0x40240fc0330391 0x1bb43b1832b1b42 0x195446b847500aa 0x45c19a4839886a))))))) (q (q (q (q (q (q (w 0xfec23d48518676 0x220e12e885090cf 0x2c7244cc0f10dd9 0x123c56748a78daa) (w 0x22f63ab83bb06b2 0xdd40e3804d17a5 0x1ccc31048c58332 0x3a8a466c5b103d2)) (q (w 0x368423a48d186ea 0x2b0e2598c0a924b 0x37ea582cbf70a55 0x65c6098db70b5a) (w 0x20fc3ff886a9677 0xb2c39d4b4390be 0x72411281a28597 0x13c45a14b4d838a))) (q (q (w 0x2fde02b81c4974b 0x377a601c5eb0c09 0x79439d4c0b8caa 0x19c435d4c3982e2) (w 0x19dc3494c458d5a 0x71c0f181a2992b 0x333e5a68db902e2 0x78c104831b0665)) (q (w 0xc6e6dc817103ca 0x14aa682c341193d 0x15bc35e4d2787a6 0x6546f04d2d8cf6) (w 0x2ffc18781d3055a 0x10d432a847b07f6 0x38cc6dc81c497ff 0x1ba46f0871d032e)))) (q (q (q (w 0x7146dc81c69b07 0x37460158c9e9b53 0x208c2a386651a19 0x12c1ba84ef1036) (w 0x20744078c9f1366 0x34361fd836f1032 0xaf433686691191 0x1dde3bb833a9bcf)) (q (w 0x38765e48ded981e 0x388e41887ff1079 0xa4a713c8251076 0x38b60b28e2985da) (w 0x2d32724c56f0d81 0xff44a24e4b8ade 0x39361a18917178e 0x1cea72ac3711289))) (q (q (w 0x27bc1dd4e598dd2 0x396e27784f10ce6 0xeec6eb872b1c95 0x2b32395c1c50686) (w 0xf4c64f4acd87fa 0xbac0b582929c97 0x1b0424986fe9cdb 0x1bfe3748e9d1282)) (q (w 0x245c15f822f1c99 0xcd471e8e9c9283 0x387409c811b00d2 0xeec3b286f5181e) (w 0x1e6a726cbc90092 0x2e40a28c850016 0xa841838df69cef 0x218c1fe883f0cda))))) (q (q (q (q (w 0x10d432a847506e2 0x58460d81c29cff 0x19ec15583150e6a 0x39fc35d8df70c2a) (w 0x1ba437683bb07fa 0x154024885f1cee 0xd5421a865508ea 0x39fe0b081c29837)) (q (w 0x37dc187825d0fb9 0x1f7672683fd06e2 0x11d402a83d91836 0xd5446b84350caa) (w 0x39343ee88269c9b 0x15422a83d9096a 0xd5446b865508ea 0x286a3eec43508ae))) (q (q (w 0x393633285ef0652 0x269c17082cf1cd5 0x35ec2a18b430c42 0x1d7407780c106f2) (w 0x19541dd87690dda 0x15422a83d90092 0x269e21a845706aa 0x21ac3fac6d50fe9)) (q (w 0x29641f289809d03 0x3a02742c6810d4a 0x35944344e879aca 0xfd42558e871d13) (w 0x115425a89a707fa 0x195423a88d70fba 0x359442f4e87886a 0x269c1fa83fd1d0e)))) (q (q (q (w 0x12d432a847511ae 0x294c21a84550fba 0x269e039879c8fbb 0x321407d80ff01be) (w 0x233459d8de09d0f 0x16bc31080c10022 0x1f742d883b50772 0x115c1ec804906aa)) (q (w 0x195423a805508aa 0x18823eec8d7086a 0x124c6ef83790ad6 0x4e403448cd8766) (w 0x26cc1b88e1d199e 0x1d6438f86f5119a 0x1d3c3ab87550e42 0x12464f83590182))) (q (q (w 0x195423a805507b2 0x38740778c9e9c3b 0x209c73b8c9e9c3b 0x387273bc05507b2) (w 0x11d402a83d90092 0x39dc42f4e1d8caa 0x235c0248e1d1cef 0x387621a865508ea)) (q (w 0xc1c3368e4910c5 0x63413d82b7057a 0x30be61785809c93 0xaac0cb88630b3e) (w 0x209c4308e49107e 0x10d432a847506de 0x233472a4e49831a 0x1c8c398872f0346)))))) (q (q (q (q (q (w 0x328c36041a38e5a 0x1d840d1830f03a6 0x39245e48251181e 0xcc0e481c5044a) (w 0x12470e80030056 0x195423a805507b2 0x26ca0d1c8d7086a 0x23361ec8371096a)) (q (w 0x19fc18d81e71671 0x1a4310825b0272 0xde4667814b0766 0x1d540608435119a) (w 0x12402a8c9f01de 0x1d3c3ac87210e86 0xd643ab86f50e3e 0x2b8c42441e787b2))) (q (q (w 0x1240f38e768637 0x217c740886883cf 0x1bae37580f28767 0xcc0e4825d0765) (w 0x12ac46b81e70056 0x68c21a865508ea 0x79e0b881c28347 0x65c64f80330389)) (q (w 0x294c0d147219ba2 0x1f7421a845508ae 0x1cac12f84208347 0x1734302472b8392) (w 0x1d541ac474384aa 0x2caa466c71d0fbb 0x328e4328b3984ba 0x1bb437f41a38346)))) (q (q (q (w 0xdc40c989448dff 0xe6e1cd8730999f 0x1626e8ce7f0e61 0x3ca02cc7890592) (w 0x315c4d9870b0006 0x387625683d90092 0x68a40fc02b103d 0x68e21a8455097a)) (q (w 0x39561e48ac11305 0x156273bc1b50b05 0x2f1623e8bc50b76 0x2b32738c0d71ce1) (w 0x12ac0248e7107ea 0x11d402a81a30176 0x191c46b84350caa 0x18546158730959b))) (q (q (w 0xff46fb86bb0626 0x35c73882230dc6 0x11440248acd135a 0x11d402a81a30176) (w 0x19545e388d7086a 0x712566c0a10fb6 0x235c013802f1c92 0xff43a1860a9857)) (q (w 0x131c738879107ea 0x2ec0248c2b0dda 0x235c21a847500aa 0x1a2c5668655178e) (w 0x9c5ef47438346 0x2f7e2648868959b 0x2ec02480d7125d 0x195423a80551857))))) (q (q (q (q (w 0x7226fbc8d7086a 0x39c2724c027005e 0x12418786c107fa 0x10d423a80550176) (w 0x39fe32a8bc711ae 0x39c4336837110c5 0x334024883f1392 0x28432387db10ca)) (q (w 0x1540d180bb0e86 0x235c21a865508ea 0x1bac607474397be 0x24bc02a80bb1c92) (w 0x2f1c5e48e7f0dd7 0x68c05d80490e86 0x10d432a847500aa 0x12ac740474391ae))) (q (q (w 0x18825efcbdf10be 0x542740c5b10b5e 0x39c4398816106e2 0x1e2474081c30c42) (w 0xc2418682a70556 0x48408c84350666 0x1b8c37684c9096a 0x15405d80d70dd2)) (q (w 0x2f7c6fb825d02a3 0x235c0d180490e86 0xcce21a865508ea 0x1d0e1fa83fd0c09) (w 0x24ba199c2870665 0x3a4632a847500aa 0x346c56c4e938092 0x281e0338a0695b3)))) (q (q (q (w 0x1bb43ab8c1b06b1 0xccc22980310176 0x10d423a80550092 0x195414381a311ae) (w 0xea46f0475790ca 0x38cc15589750eae 0x5145038ad9038e 0x11d402a8e9310be)) (q (w 0x114c01880490caa 0x33446b80bb0666 0x1d5e21a82870346 0x2f241878c0f10a1) (w 0x1ba47498757178e 0xccc22980310176 0x10d423a80550092 0x195414381a311ae))) (q (q (w 0x235c21a8e908667 0x92439847578092 0x57c17582928493 0x724196861292eb) (w 0xac01982910526 0x2b6606d8d10940f 0x281c37f4c1b8092 0x1bfe22b897507b2)) (q (w 0x2ec02a80490dd5 0xc46f046eb9792 0x1b0422983fd140f 0x1bac18781d31cfe) (w 0x68c41b88270176 0x11d402a83330092 0x74e46b84350caa 0xcce0af82050525)))))))) (q (q (q (q (q (q (q (w 0x1afc1fe86790775 0x12449746eb8d82 0x151c2cf85629a23 0x26ca73fc64306a2) (w 0x3a461b885dd1bbe 0x21847488e7f10c5 0x5740b28cc50caa 0x1243ab82730522)) (q (w 0xf6432a8bc708ea 0x39fe21a845508ae 0x2464748c165193d 0x195423a805501de) (w 0x115422b83d911ae 0x12473f8e93886a 0x1c9452d8b4c9cff 0x9c410282250e62))) (q (q (w 0xa4c0e481c50c32 0x58c01589190522 0x11d402a84571cfe 0x19545e388d7086a) (w 0x39fc06c81d29cff 0x58c7494e7f83a6 0x36c4974e939232 0x2a43784e9f80aa)) (q (w 0x32aa751c1c90153 0x57c2b34ea78626 0x21a22b3c16504de 0xb9c4a04ea9998a) (w 0x9cc1478ea90966 0x11d40b1815f0eae 0x10d422a845707b2 0xbe44a047578caa)))) (q (q (q (w 0x9c437f88690966 0x1d5c148829304e6 0x11d402a8049178e 0x115c1ec88d70caa) (w 0x333a37fc43508aa 0x1cc43928b4d096a 0x1bfa199c2250666 0x11d402a804915b2)) (q (w 0x1bfe32a88d7086a 0x3a4a3abc09300c9 0x39fc0e986ff01b2 0xff43b241d38092) (w 0x186430986bb0596 0x29fc6d046ff978e 0x114c29183d3193e 0x12437684bd0ec6))) (q (q (w 0x10d432a847500aa 0x25066fb88d70176 0x1bac33d82550e6d 0x2e2c15584b90d7e) (w 0xbc72481c508a6 0x37dc4a080270062 0x11d446b80490346 0x74c32a8bc7086a)) (q (w 0x19ec16286be804f 0x10d44ee80269283 0x1ffc460402783a6 0x3a420e9c84b115a) (w 0x2b661ec804902c6 0x12d40e18ccf1071 0x327c54a87310496 0x115422b83d90dc6))))) (q (q (q (q (w 0x10d432a847500aa 0x9c430e829311ae 0xccc0e448398522 0x9c441c802b038a) (w 0xf640248ad90522 0x11d402a845508ae 0xcce46b84350caa 0x19fc41cc14b0c41)) (q (w 0x26cc3a7875506e2 0x2b5c25a82e506b2 0x9cc148828f02ca 0xf6402483330006) (w 0x195423a845508ae 0x9c0d18ca3086a 0x19fe33482c08667 0x2b6605087db190d))) (q (q (w 0x2e2e05087db063d 0x39fe12a824b0e61 0x3a4626284b30ed1 0x712124c2530491) (w 0x1cc412482250de2 0x341a749c0490dc6 0xba434b42e785ce 0x2acc14d4d078cee)) (q (w 0x2a40e34ea984f6 0x3aae1288b4a8153 0xcca756c0bb1a21 0x12405443339bee) (w 0x3abe33e86208153 0x3ac60e1818f0e61 0x115422b83d9193d 0x124c16487849d67)))) (q (q (q (w 0x36c0b189188593 0x10d46268eb28927 0x1247514eb58926 0x114c1ed86989d47) (w 0x3a463718e911b5e 0x3bc02480d91d69 0x4e40934eb581e2 0xeb46c181050de2)) (q (w 0x5442298c9f0752 0x1b8c38684350caa 0x1c3602480f101de 0x327c1e98da50151) (w 0x39c40cb806708a6 0x11d46f08d830122 0x1bf406684350caa 0x235c07880ef0dc6))) (q (q (w 0x9d475740918092 0x1f2237ec5e10e62 0x9c1d94eaf9a36 0xabc16786209d6f) (w 0x3ae613a81bf0a9e 0x3aee26784d716b1 0x3ad40d180cd1d5e 0x217c75b833311ae)) (q (w 0xf74104870c9d6f 0x327c0e18e810e62 0xaac153830d0612 0x19540a8885108a6) (w 0x3c407786e3086a 0x78c0f341518092 0xf746f08091032e 0x11d464f83a9075e)))))) (q (q (q (q (q (w 0x1ba438e84350caa 0x235c078804901de 0x18840f287848123 0x3a8c0a582a902e2) (w 0xfd41ff83710152 0x12d408c88651ce2 0x5440488453023e 0x1bb421a865508ea)) (q (w 0x12407786e90e3a 0x974048c8d701e2 0xccc46b8eb50346 0xb34093411f804e) (w 0x92413a8d3b055e 0x360c0cb86f1014e 0x327c1d483dd1bc2 0x29e02486e308a2))) (q (q (w 0x21940538bdf08a5 0x3c40778091023e 0x195423a8eb50346 0xccc01388d7086a) (w 0x2b0c33a81128123 0x79a089c4c9086a 0xcac748819705fa 0x2ddc64f80a70752)) (q (w 0x68c04884c908a6 0x10d432a84751d6a 0x1ba438e86ed0ec6 0x235c078804901de) (w 0x58437e40918666 0x150c59d81c30b5a 0x1b8c6f081971826 0x11d402480ef01e2)))) (q (q (q (w 0xccc46b84350caa 0x3742053c09106a6 0x2144155830d0612 0x4061fa8100823f) (w 0x10d432a8475014e 0x2fec0808e70814f 0x68c04880a708a6 0x10d432a84751d6a)) (q (w 0xccc46b80ef01e2 0x3ae465d40a78092 0x9542d685fd0e62 0x1b8c6f08c13176a) (w 0x97412f8eb682a3 0x11d4048815107e6 0x3bc07884350caa 0x29c024833311ae))) (q (q (w 0x4646fe8bde814f 0x29c2298bfb0242 0x3ad40d180910dd2 0x3bc0788435004e) (w 0x9e024833311ae 0x13245bb81010775 0x3bc02480f10dda 0x11d4565811311ae)) (q (w 0x1a42053c4350caa 0x44e15781018c32 0x2ddc5c08e7f014d 0x1b8c04880270992) (w 0x68c07880ef0092 0x35c19988d71d6a 0xccc46b8eb50346 0x9a048ca33004f))))) (q (q (q (q (w 0xc475640a7897a 0x4ec37841e580aa 0xea41e98d830a4a 0x1540f28049193e) (w 0x2ec22984750062 0x9c21a865511ae 0x79605380910346 0x368437881511c65)) (q (w 0x149c291813b07ea 0xd5437687631bee 0x9c02480a708a6 0x2440d180bb03ca) (w 0x10d432a847500aa 0x9c4607402791ae 0x29e0288bf68123 0x11ec029804d0389))) (q (q (w 0x24419a40a7814e 0x1d9474e82ed198a 0x18343bd851b09e6 0x25d41ec878f0e7e) (w 0x2ce422a8457092a 0x1832048c25d0b72 0x26cc0a8c3d307b6 0x79601f82188347)) (q (w 0x36404841e78aca 0x2460138049086a 0x217a10ccb4310d1 0xa9e43582498daa) (w 0xcce3408a21107d 0x8621eecb99107d 0x866048843513ba 0x2d821ffc1450a71)))) (q (q (q (w 0x138c0248dd70832 0x115c1ec84f109de 0x217c0a2843508aa 0xbdc149452589d6) (w 0x9c431046fd82be 0x1acc2ee8de3029a 0x21943b485250bca 0x115422b83d90dfa)) (q (w 0x12427784f1086a 0x86401380910caa 0x9cc376409181b2 0x20ac14883550fa2) (w 0x8660b2845508ae 0xd5413983fb1cdd 0x10d422b82910432 0x29c06c81650092))) (q (q (w 0x10d432a809102ca 0x3bc0614091804e 0x124c08a8eb30187 0x1154137828f17ca) (w 0x1ad465e4219886a 0x124e15982b1032e 0x24402480d90431 0x8640b28b2c8433)) (q (w 0x24621a8ad70122 0x11ea10cc1970aed 0x195407984f31a5a 0x2d3439f877b0e06) (w 0x71402487650e52 0x11ec2b78dd68a4b 0x2d342928e1d0a36 0xac39d82cb038a))))))) (q (q (q (q (q (q (w 0x1d3c1ac80030066 0x19543b2873d0e52 0x115c1ec84950092 0x2d32292c43508aa) (w 0x1c1c019802b0e4e 0x15c406080f3125e 0x14941fd840108f6 0x115c30e80490caa)) (q (w 0x1c7461c4525886a 0x1c00080a70fba 0x115422b83d90a4a 0x24401384350caa) (w 0xf646cf45259946 0xfdc2008d648e0f 0x1c1e02487070e1b 0x1dda38ec74d0675))) (q (q (w 0x2ff2393c25b0272 0x944607856f1d3a 0x2d340e481c508f6 0xc019802b01e6) (w 0x177441c474d8e52 0x1d344d946b38d66 0x13c43b2873f0e06 0x149474080490e0e)) (q (w 0xf6401384950caa 0x1c1e21a845508ae 0x13402988cd1b51 0x1d3600083fb08f6) (w 0x26ca3bbc0011366 0x19540248e8107b2 0x10d422b849508aa 0x3cc395847a8fa3)))) (q (q (q (w 0x1f4400180330056 0x1ddc39f87730e06 0x19540248e8107b2 0x10d422b849508aa) (w 0xe01380910a4a 0xc2788ba51af5 0x12541ec87770e0e 0x1954740845508ae)) (q (w 0x2440138049086a 0x9743fc40038a4a 0xe51780028a4b 0x1c1e09081190679) (w 0x554564472b84ba 0x192c13d8cc11416 0x20ec45f885311a6 0x231464f47738142))) (q (q (w 0xc1c5348665109a 0x1b543ff80d110a2 0xc402486810636 0x33045a280f68fa3) (w 0x1f7642a88b7028a 0x9743ee81510fa1 0x1cac2298e2703a6 0x5460668773086a)) (q (w 0x20fc3ed8ea910d5 0x54415388270c8e 0x54605080cd0ee6 0x68e72480490345) (w 0x9740d1870708a5 0x1c1e02489b283a7 0x574053472b8062 0x22ec05e8e591982))))) (q (q (q (q (w 0x33402481e91d02 0x1f460a280fa8ee7 0x74a3eec0d11ce1 0x13c427784351672) (w 0x1f4442f415182a2 0x22d20a8c151019a 0x54401341d38fa2 0x114a0a8c0030122)) (q (w 0x359412e851b0346 0xc9c36988270bb6 0x20dc41286810cd2 0x13a42718435107a) (w 0x22ca0d1c4e509d6 0x20e639587f987a6 0x139427484350ee6 0x20e2462c03108a2))) (q (q (w 0x13a422888c5109e 0x12f4229483989ca 0x68c21a8839118b 0x2b8c43548398caa) (w 0x68c41c892f907e 0x5442758d7b09d6 0xe04880270006 0x14ec35284190fc5)) (q (w 0x20f434086d504ba 0x54641986431062 0x974670811b0675 0x138c0a28151061e) (w 0x10d422a88310956 0x17bc6774151904e 0x14ee4d681a38cca 0x1f8e3868b391b3d)))) (q (q (q (w 0x72241cc0ef165d 0x1bb4019802b04ba 0x13c432a87770776 0xc3c41c8b8d1597) (w 0x218a3f1c6550fc6 0x191c48087db0a76 0x86442f886b0142 0x21946cf83fb0802)) (q (w 0x20e229dc4e30092 0x11ea596c2771c9e 0xac0e283790552 0x2cb431086ed0066) (w 0x2cbe27884350296 0x1bb4019802b0389 0x9540e44b459b6e 0x1bb46f180330056))) (q (q (w 0x52c5978b2d0cf6 0x1d6c5a2818f032e 0x1ddc3b2873f0776 0x21942788049086a) (w 0x19540a887e30a76 0x115c1ec84ab092a 0x546024843508aa 0x367c1fb84011d11)) (q (w 0x504091453b9196 0xb40e4820504a6 0x1bb46f180330056 0x2cb433d82d11596) (w 0x63c0cb814b165e 0x1c4c3ad870f168a 0x1d9439f87410776 0x232c3bb853b09e2)))))) (q (q (q (q (q (w 0x115c24a83d902a2 0x12421a865508aa 0xb60288da88057 0xb423d4123832a) (w 0x1c5c37080f1032a 0x5062e88184805b 0x18320a8c30f1105 0x65c1bc425384ba)) (q (w 0x48c5a2875905a3 0x22f41ac871f0e9e 0x1954389c3ad0772 0x327a3acc0310092) (w 0x1d6423d80bb01e2 0x12421a8655075a 0x1d660188091004e 0x3bc6db82d108f5))) (q (q (w 0x1df4016875f000e 0x19543ac84f30ef6 0x2440138049086a 0x2ec64f42d18062) (w 0xea41fd874d08f6 0x195401882d185a2 0xc0158049086a 0x367a3acc0270122)) (q (w 0xfec2478b39098e 0x1dec06b802c8fc7 0x11ec05d848f09e6 0x195402484530fc6) (w 0x1d64386802b086a 0x1d6601380910006 0x1954187883917fd 0x220e09089568fc7)))) (q (q (q (w 0x13ca45ec1510055 0x167c2c149578e26 0xc45e87589597 0xb423acc0270122) (w 0xb460188049086a 0x20420ffc0a103fd 0x2843dc48118142 0x22f605089c88f73)) (q (w 0x257a4d5c0a11355 0x28418f495f8142 0x26b605089ac863f 0x2aca4e4c0a115cd) (w 0x2845644ab38142 0x29e60508a789593 0x7a00cc0a10031 0x284011401f8142))) (q (q (w 0x256605089588047 0x2ac2573c0a11809 0x2841d84ab18142 0x2cbe0508d988763) (w 0x36525a6c0a1190d 0x2846f24b8d8142 0x27de05089f6974b 0xde2050c0a113a5)) (q (w 0x1c6473f49d38ec2 0x2f94091832b04ea 0xb450381238eb6 0x181a503c031086a) (w 0x1cc473f87650b8e 0x1ae4189814b029a 0x36dc41c8b2d031e 0x12421a8865140e))))) (q (q (q (q (w 0xac16884f109de 0x12ac1d94b2d8caa 0xac3ac82d108a6 0xc32a80270122) (w 0x39c2168c4350d16 0x11ec05d80f110ca 0xac3ac80490caa 0x9c16884f10122)) (q (w 0x10d4345800308a6 0xd1c33d8b7a976b 0x9543ad87610e6a 0x472483791742) (w 0xb40918de097bf 0x13c4024865517be 0x2ed4239843505a2 0xc015875910ca))) (q (q (w 0x34401380910d16 0x1a2c00180910056 0x9d473f4123804e 0xf6c302860d0d66) (w 0x2ed643283bb07a6 0x2ec37486e30dda 0x11ec07880490062 0x195421a8123165a)) (q (w 0x1d6404880030056 0xb4427884ef0d16 0x10d45da4123804e 0xb4427884ef0eb2) (w 0x29cc37486e3168a 0x65c32a8db70092 0x24401580310246 0x2cb63458003004e)))) (q (q (q (w 0x2cb422988650fb9 0x13c4091819714e6 0x10d4015875905a2 0x12404880270caa) (w 0x17aa091c68b0006 0xf6c302860d0452 0x13a437683bb07a6 0x9c09184e509d6)) (q (w 0xc018802d0f26 0x10d402480910d16 0x281c23d42d18caa 0x195421a82d101e2) (w 0x1a2c00180490122 0xb46013812309d2 0x2efc3104a0790ca 0x1d8c1a3874b165b))) (q (q (w 0x11ec0c783790eb6 0x3bc05e8db71072 0x195421a8a07000e 0x13ac274868b0006) (w 0x1bc2503c0270246 0x13a41dd83d31b8e 0x1144013812309ca 0x1b7438a8da9168a)) (q (w 0x12432a8db714e6 0xc01881970122 0xebc3904bb58d16 0x65c6db8a73176a) (w 0xc0248655140e 0x48c21a88c50d16 0x281e09184350dbe 0x1bb409e8d270775))))))))) (q (q (q (q (q (q (q (q (w 0x18825dac0310092 0xde23c3c3470f0e 0x11ec18487870eb6 0x1c07780bd1072) (w 0xc32a843505a2 0x139427584e90d16 0xb4650380270246 0x1e2419d82a50c41)) (q (w 0x2312007c00f181e 0x281c59c843505a2 0x3c5a242a58246 0x1d943bb814b1bfa) (w 0x115c28e84b918ae 0x10d459c82a508aa 0xc02480910caa 0x139427584e90d16))) (q (q (w 0x3e0918a07004e 0x4f42298e4b0a55 0x52e0248acd097a 0x115422b84b90e41) (w 0x65c6db8a730296 0xc0918a07001e 0x12432a84350d16 0xf442cf89aa801f)) (q (w 0x48e2a3864b06a2 0x63c05e8b2d1071 0x1d2c0188b450dda 0x386c0a687770297) (w 0x139427584e90776 0x22fc09188c6829b 0x45c29541239076 0xf6c09182a58d32)))) (q (q (q (w 0x1144007809107a6 0xb465bb88ca8247 0x195421a81230299 0xb440248091004e) (w 0xa92091c00f08a2 0x1cac0a6c3d307b6 0x3c16881230006 0x114401384e509d2)) (q (w 0xa9610581708247 0x48e21a81231189 0x151431082c70e65 0x2b0c15287150e36) (w 0x2ddc39584971ce6 0x1c01884510006 0x9c048874d014e 0x1882163c655086a))) (q (q (w 0xd6405e874f0a8a 0x10d439584971b5e 0xc02480270caa 0x213a2a2c2c70062) (w 0x219a38dc8370ee6 0x9c16385451d5a 0x195404880310e36 0x1346d442c7886a)) (q (w 0x36e4195847b00a6 0xde423d4545814e 0x1d7c2a28ead0e43 0x13cc3bd877d0e2e) (w 0xea41d683db13ae 0x9c32a8435058e 0xc422880030122 0x19b445e42c78246))))) (q (q (q (q (w 0x17ac125860c8e67 0xb1c65f47738c0a 0x11ea163c4350006 0x10d407887770e26) (w 0x12404880270caa 0x327a389c049193e 0x10d406887130e9a 0x9c02480910caa)) (q (w 0x11445bb8031058e 0x52a389c00f10d2 0x1c5c1a3875f0a8a 0x13cc3bd877d0f06) (w 0x275c434414b8062 0xea41d683db0296 0x9c32a84350e26 0x48c00780490122))) (q (q (w 0x26fa0a5c451058e 0x22ec34b826d0c96 0x16ac2d888371d02 0x35c2a287dc858f) (w 0xeec3b4871f0eba 0x123c02480910caa 0x131c013843508a6 0xd1e21a814b08a6)) (q (w 0x14ec21a814b197d 0x1241a383a909e2 0x114c2478123001e 0x48e01384350296) (w 0x232a1a3c67716f5 0x52c22981230992 0x26ca091c00f086a 0x13942748049029a)))) (q (q (q (w 0x2fc401884bb004e 0x10d425d82c7086a 0x52e06680910caa 0x4ca0a6c00f10d2) (w 0x1c4e36785458486 0x24438bc92f104d 0x19cc4f7872a8e3f 0x114c38f84ef09e2)) (q (w 0x1c7e01384350992 0x2e0415785e10631 0x65c10c85750c3a 0x1d341fd89568e9b) (w 0xb43bd8745029a 0x114c01386ed1cb6 0x2440248acd0992 0x48c0cb8db714e6))) (q (q (w 0x48e21a86550e3e 0x10d409184c9058d 0x21a406680910caa 0x5365298123801e) (w 0xb1e418831b116d 0xaa18dc0190f51 0x10d40a680030dbe 0xe0918091004e)) (q (w 0x1a641ed8777193d 0xbd438d84531586 0x10d406880d70992 0x12404880270caa) (w 0x192c5cb402b8006 0x70a091c8ad1092 0x303c15288510556 0x1b74374847b0e2a)))))) (q (q (q (q (q (w 0x18642798be507f6 0x2b0c34a86990ef6 0x13245c082f5005a 0x195421a80d101ae) (w 0xc0248091004e 0x2dda016c02b0296 0xb6016814b8992 0xc01681510055)) (q (w 0xb618687348057 0x2ed2015c02b14a5 0x114c1e980d10eee 0x4f425e852b08aa) (w 0x1240488655086a 0x9c27284e91196 0x3c001802b0eb2 0x71c026847a8007))) (q (q (w 0x25140c8824b0656 0x1b8c72080a702c2 0x13a42728e1b0eba 0x3e32a8b810092) (w 0x2c54015ca6f0d31 0x3964310414d8b7a 0x39cc2a8854b014e 0xa5c4134151892e)) (q (w 0x5742a8869905ba 0xfec23d8ead014e 0x24400781511b3e 0x34406680270092) (w 0x114c0018bab01ae 0x3e32a8b81086a 0x396c4eb82791661 0x114c5c0800f0ce6)))) (q (q (q (w 0x2440138655086a 0x3e06880030092 0x23c20a8c0491b3d 0x3e0a584c9001e) (w 0x21440e1822b0e61 0x172c0538e930dc6 0x1a6406880d70aa2 0xbd45c08a5308a6)) (q (w 0x12432a84350992 0x3e0a5800f0006 0x1a4a0c8cd871b3d 0x3a4c75842798c32) (w 0x152c2e583470e37 0x1c6a38fc0490dc6 0x1a5a38dc0490dc6 0x155438d861505fa))) (q (q (w 0x1954053871f1a0e 0x154473987688d2f 0x12437180271756 0x297406880d70d2e) (w 0xc21a84c908a6 0x132434c471f801e 0x2a411381128e8b 0x100c3a28117023a)) (q (w 0x1cc40c7871f07ee 0x58401380490dc6 0x154432a854f068e 0x297406880d70d2e) (w 0x3c264843508a6 0x4045f240a98006 0x35c34b85510152 0x132452e845301a2))))) (q (q (q (q (w 0x52c001800f086a 0x10d40688454801f 0x44e27587168153 0x44e0898b431af5) (w 0x20fc43186470e65 0x390441387db10d2 0x13bc27887690dc6 0xd541a980a90226)) (q (w 0xc0248091004e 0x10d422a80cd001e 0x1c82054c43508a6 0x44e00380ef1676) (w 0x58419582270e69 0x390423d8275055a 0x3c45f28195014e 0x1d943ae81130dc6))) (q (q (w 0x195427484e51c36 0x51463e8b588227 0x217c15384cf09ae 0xd5408988690766) (w 0x10d422983530092 0x9c00780a90006 0x58418a8de2823b 0x6540538275055a)) (q (w 0x1da437180f117ca 0x34408e84ef09e2 0x1154229835506a6 0x9c32a84350152) (w 0x1e6a054c0030092 0x2c64280fb01be 0x209c42f8145023b 0x2a60548091097a)))) (q (q (q (w 0x38ac2a180590c41 0x2ed423d80bd04ba 0x1243b286551d5a 0x1e2417087b680b3) (w 0x1cbc1658bd6868f 0x153c09e83470c42 0x1d9402c8007014e 0x114c1aa83531c36)) (q (w 0x24432a843508aa 0x13a400780030092 0x2a401384e509d6 0xd4c0894059897a) (w 0x9c21a845306aa 0x12f402c80030092 0x3c0488d7a80b3 0x1a9421485d68227))) (q (q (w 0x1b5434089050a6a 0x2d9c42a42cb8c8e 0x6401187a2868f 0x5144c08c7d171a) (w 0xa740aa8ab28767 0x135c1d9827b0536 0xd1c36a82cb099e 0x138c0488647058e)) (q (w 0x33402c8549004e 0x44c001843508aa 0x16400780911c4e 0x29c2a882528123) (w 0x34439386e30842 0x1d943b483550caa 0xd4c278873d0ee2 0x24402484ef08a6))))))) (q (q (q (q (q (q (w 0xc21a80a908aa 0x367a048c02700b2 0x131c089c0490e1a 0x55c4bd4347891e) (w 0x9ec36a89051562 0x2441a380a88767 0x23e2201c02700b2 0x1f1c0fe46978106)) (q (w 0xc024802704ba 0x9ec44280f683fb 0x100c0fe80908e1b 0x1640a840918152) (w 0xc21a845306a6 0x1e720a8c02707f6 0x108c5c680190046 0x2e471c41fd8852))) (q (q (w 0x71c3ce832b032a 0x1f40418ad11c66 0x7f41cf806700e6 0xdbc1fd8151091a) (w 0xd440488049004e 0xc21a845306aa 0x54602c800f116a 0x3abc371825b023d)) (q (w 0x54423d80ef01e2 0x115422980cd06aa 0xc0248655086a 0x47e00780910152) (w 0x47c24784c70a75 0x1640078049004e 0x70c37481c0801f 0x1c6a08fc1971c82)))) (q (q (q (w 0x181c2a885c1014e 0x22bc33286d30bb6 0xc1c1868309023e 0x12432a825d10a2) (w 0x138c45b868101a2 0x3c0488059004e 0x2a4229835508aa 0x2d7a0a8c003086a)) (q (w 0x1e920e0c4290846 0x7f600c8023003e 0xd4c02c8113004d 0xc21a80a908a6) (w 0x100e36a85388227 0x176c2d387d91ac9 0xc1c53486cf0cca 0x1b540de825d10a2))) (q (q (w 0x399c0e3453b8d02 0xdf41cf80671c7a 0x70429b84d716be 0xc34184811f1192) (w 0x14ec0a2825d10a2 0x1242368113091a 0x2442a4802709c6 0x114c1aa8351001e)) (q (w 0x115406881510006 0x2962007c0a9086a 0x1641a3411387ca 0x3e01380a9001e) (w 0xd541a98e370fc5 0x13c427780030092 0x3c1878839004e 0xe32a80910152))))) (q (q (q (q (w 0xc229888308ad 0x2a4048800f061e 0xe72001cca3086a 0xc9c6b6400f8b46) (w 0x3441ba86e2804f 0x11543b4847b01ae 0x16632a84351756 0x11ea048c26f17c9)) (q (w 0x290c40640a981e2 0x217c06681450006 0x2446c7411f91e2 0xd0458b89b282a3) (w 0xd1e3258c9c8383 0xc6e011801f0635 0x322455182dd1085 0x28229dc17b0c96))) (q (q (w 0x18e436640a1864e 0x1c6e3348327121a 0x243469086af0265 0x1abe334814f064e) (w 0xeb61d483ad09e5 0x1c7e00c80230f15 0x32845214721971a 0x50c64c87b48e4f)) (q (w 0x20340668a43026e 0x7fa397c8f10006 0x2e2c36647338652 0x1cbc08f474d8cd2) (w 0x54621a8150823f 0xcec37180f11741 0x1cbe32a830d1072 0x1d665bf8ba90e69)))) (q (q (q (w 0x2084405875f8e5e 0x1dee28c86da8eef 0x367438c855102dd 0xf6c30c8e1b051a) (w 0x202417786990d2a 0x89c19b477d9042 0xbbc3c1c759067a 0x1e2641288530f0f)) (q (w 0x54439787591075 0x114c0188b890f12 0x20d23acc8f1086a 0xbd40c681ad18e2) (w 0x19a441d83271216 0x1d943ac83c30f13 0xf4c28f8e1b0776 0x1df427284e909c6))) (q (q (w 0x114c5c488f10062 0x214a3acc003086a 0x22ca3dbc82519a2 0x4f43bb47598eb2) (w 0x13942748e1b0eca 0xc38d87f90062 0x10d42298b8909c6 0x1dde3bd811f11e2)) (q (w 0x1d7a3bdc05108f5 0x5340e047c7827a 0x10d42298031019a 0x70609e885311e2) (w 0x1d7c20f8d210f91 0xc45c480cd0a56 0x4f4478843508a6 0x13a470d87650382)))))) (q (q (q (q (q (w 0x1ddc08f8b8909ca 0x214c29d884a8383 0x5ec2d283468ebf 0x4dc5214347917e) (w 0x7041e9852b0fb3 0x10d422988f1019a 0xa320e0cae30eee 0x7043ac47778c32)) (q (w 0x1d943e341c1823e 0xc427284e91c36 0xd4c29d88c08eb3 0xd445c480cd0eb2) (w 0x234c411843508a6 0x5445f18cd08a77 0x234c42a853b107a 0x114c47880030382))) (q (q (w 0x13a42728b89086a 0x1dbc5da453b823e 0x30c446480d100b2 0x704411887d1182) (w 0xc143827b1af6 0x10d422988f1019a 0x47c27484e51712 0x1f2a02cc53b0546)) (q (w 0x20f43c38d21027e 0x1df406681c111a6 0x2e24478803100b2 0xc08f843508a6) (w 0x1d941ed8cd08a77 0x70429d88d3107a 0x13942298b8900b2 0x16608f843509d2)))) (q (q (q (w 0xc405814d0ebd 0x114c1a888f1019a 0x1f4440b41c1886a 0x1ba43c187d90006) (w 0x11ec05d80f105ea 0x114c01880cd07f6 0x14ee47884350caa 0x1d666cf82f51585)) (q (w 0x16408f81c10a76 0x51452141c1800a 0x1d7e00188210a77 0x704410853b1169) (w 0x23c406680590006 0x114c1ed8e8a8383 0x169464e476f886a 0x3343b783468efb))) (q (q (w 0x10d4229835306a2 0xd1c3b78820868f 0x23c408f80030382 0xd1e2d08c608383) (w 0x15842b885a11099 0x367c42583fb0802 0x1854146815d0aa2 0x16ec34a8ac30c32)) (q (w 0x202c41287b705de 0xd4400280590006 0x195408f81c108a6 0x15447094787886a) (w 0x33441778d9d051a 0x1154069809104de 0x1ec23dbc43508a6 0x1ba43c181391a3e))))) (q (q (q (q (w 0x2ec078814505ea 0x195421a83fb08f6 0x1d640018809019a 0xc3c387b71062) (w 0x114c018800500b2 0x47c0e0843508aa 0xcd23acc11f0ede 0x1dbe1468e130406)) (q (w 0x1cd23c1c56d0341 0x20ea3c3c2df05d6 0x70422a875901b2 0x2b8c41141c1886a) (w 0x1ede0e080030eb3 0x1f1e47880cd0299 0x21f43e38ae31181 0x70447880cd0f6e))) (q (q (w 0x1dde3bb86948f6f 0x206a3e3c2f51321 0x5742b885610b3e 0x367c14683fb0802) (w 0x1a5456186190c2a 0x334417785bb07b6 0xd445c488091032 0x10d422987b70f8e)) (q (w 0xc08f80590caa 0x138c3c4883c80b3 0x70402c811f0f6e 0xa34466816e80b3) (w 0xf6c34a86191b3a 0x1f1c02c8cd105de 0x10d447884530062 0x342a02cc11f0006)))) (q (q (q (w 0x16400188211942 0xcf41018aec80b3 0x187413a8945152a 0x3443978bb517ca) (w 0xc4001880b027a 0x386c27284e911e2 0x10d408f845306a6 0x107c3d941c18092)) (q (w 0x33409e852b1a42 0x2bb419e478991e2 0xa6c14e82dd02ba 0x2f94136861d04ea) (w 0x4f4068872f176a 0xc406680590c8e 0x386c27284e911e2 0x10d408f845306a6))) (q (q (w 0x47c0e087890092 0x14ac1e989b28383 0x13a40248275827a 0x10d4229803109ca) (w 0x7060e0811f11e2 0x5144c08c7d0e41 0xb2c390c4cf09ae 0xc41188170daa)) (q (w 0xb2e0e0805909c6 0x34842dc82610f7d 0x1e266dd88b68e5f 0x1ede0ac81550539) (w 0x23c42a48a770595 0x18cc1948b1c8597 0x1edc644829d135a 0x32843e3c17b0c8e)))))))) (q (q (q (q (q (w 0x202c424884b0daa 0x327a3eec00310aa 0x14f2054cd0d0152 0x9843d78149085e) (w 0x2a41e983db0c1a 0x2a636a804909c6 0x7fc33283210e25 0xca466a47139392)) (q (w 0x1fe619486ce8fc7 0x208c40b80d10151 0xc40018655086a 0x2a8c35085648153) (w 0x191c0bd8c890f8e 0x1a8429d88ac8d43 0x23040bd877c8d43 0x191c27180a90d42))) (q (q (w 0x11542298351019a 0x10d40e082cb0fba 0x2a602c811f09c6 0x1d640d28323056d) (w 0x33414d87b7135a 0x9ec323800311e2 0x373a054c0590152 0x20920e0c6650652)) (q (w 0xdbc46e42cb8786 0x234420c847b106a 0x2ed4295808701e2 0x54409e80d11012) (w 0xc32a83530776 0x11542298351000a 0x139427484350152 0xf0c4194151823e)))) (q (q (q (w 0x47c05482cb02a2 0x1524018827482a3 0x1427484e502a2 0x10d408f845508a6) (w 0x202429d8830823f 0x1154066800301b2 0x47e08f84350152 0x1c4a0a8c5db0d9d)) (q (w 0x32643d842758fc6 0x20243578143026e 0xc47880cd01b2 0x2a408f8e2309c6) (w 0x16647880d900b2 0x2a402c89db1079 0x2a625e8059886a 0x205a08fcb630d49))) (q (q (w 0x34744d642cb9486 0x1ab43d381430126 0x16ec06f80e50f7e 0x16e4302872f04c2) (w 0x22d442f86810c8e 0x138c00188170fde 0x26b2350c40107ee 0x1b5435487b70fc6)) (q (w 0x9d2389c6810c8e 0x1f3c41086d5120a 0x138c389875e8e5f 0x1e7403888f88e27) (w 0xc271872f0eb3 0x100c38980e501be 0x131c6cf86a1028a 0x123c25584e30992))))) (q (q (q (q (w 0x1a8600280a900b2 0x6340d68a9b115d 0xc9c1fd84010572 0x131c43a86691b3e) (w 0x1a8413d8059091e 0x10060548003102e 0x1c4e3f781731591 0x25ea3afc4c900b1)) (q (w 0xecc410477d8356 0x1df43ce47c78006 0x9ec68580df01ca 0x10043af83b30f8e) (w 0x1a8427180590956 0x16425e88308767 0x1b541ff44018766 0x138c3af883b07ff))) (q (q (w 0xecc20080590956 0x17dc1e38cb68767 0x7c40d682830486 0x242c48686d303da) (w 0x1a043f783270142 0x138c0f8c8490cd2 0x2a445a8003102e 0x331442f44018ebe)) (q (w 0x2a420086a184de 0x1c540b744018766 0x1df666387ae8ebf 0x1abc48680cd1985) (w 0x1f1e0a284008d5f 0x1f7641087ff1015 0x12ac271840310d1 0x1f1c02c84c90802)))) (q (q (w 0x1f7600187dc8fc7 0x1f74357840310a5 0x13243e387e305da 0xecc02c84ab09c6) (w 0x1e0c31044018802 0x18842a7816e8807 0x1bb436e87850e2a 0xb9408a82f70186)) (q (w 0x246414784570066 0x9bc00280d90992 0xecc20082a30122 0x123c0018655086a) (w 0x5980b2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,57180443811881),(2,1491011),(4,10779756650938334606390874889960962898313741484036),(5,1310855),(6,117110136438931),(7,1040445876421034153),(8,1805979735667294212),(10,127008694263955),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,657604719426961424),(19,1148544910854865062),(21,6678387956154433765413),(22,122105418783589787358388268),(26,62871669684270893737582734),(36,67),(44,77073670057377926176497749),(68,127008023134406),(72,391858251249393671),(80,1148518521837527202),(81,4353900032388126728239),(82,1107986125593821247),(83,35667148993257142550298631),(84,38085074496032139364720725),(87,52292129844532700460974216),(97,26297162090371741957390355),(110,5598172856964450364400384191070212),(122,84024698282161779601981458),(128,68726725247027),(129,1613957),(134,119989023840511190087385094),(137,633901773896676371514936492241),(142,12148015168),(143,633901773896676362161167859792),(145,67706782689423851701141558),(146,125908847091925),(150,118209782284435),(154,46733271162933),(160,76473302878739515617616004),(165,8389484629),(166,6678387956154165403740),(167,92919471177863),(168,1153061707239112815),(169,1031445275242807444),(180,14295302277),(183,10773348923201055662084),(184,10773348927599370608644),(194,810742502202318980),(195,8412674664949647474820),(196,1026919682362613892),(197,1040456870329131143),(200,17614218290707897049534109230584750124),(207,10846928735012546469894),(208,10847144907794660253702),(209,9408979015306290380975),(219,609136625549358428175966994566),(220,1035923583082487942),(221,1035927981531652230),(224,1148555359436914863),(229,563006585048571945),(230,9076843046387410346119),(231,69827377856572),(232,2150158270771006118244577152696359),(233,138548398227552),(242,98967322140813),(243,604186074244249544311061151885),(245,1806001728584532012),(248,77078356061862280584495158),(249,1107989974219120679),(251,12685050031),(252,17614319690372888063741565640026431525),(254,1035947774888738918),(255,102266259734690),(268,35667370430758767548620841),(284,135252212621487),(287,8191282198221545406598),(289,16040902799),(292,1157565308946088000),(297,486445939729899561),(307,1319612968828518444),(309,572017632124346423),(314,9445881505701604638880),(316,68726724984883),(330,4538430527368699109414),(331,103366241058964),(336,135252682399925),(338,10773389486384832880644),(339,1157564200911634496),(342,34088551759894),(346,90713736257556),(347,12752183462),(351,69827377741886),(355,1008875592206434356),(356,15053110685878018875453),(357,1008894287394111528),(360,16912310364),(363,1153061705090981983),(371,68723436593188),(397,981897982156111924),(399,1148522920622260386),(405,98531291680769657035685929),(409,9408979019154378457142),(412,35738288988192),(415,80273342496835),(419,9003051565391419875492),(420,887298196832829572),(421,896305396087570564),(422,950348591616016516),(423,124804368744580),(427,1459212463857246212),(428,1459221259950268420),(431,112713230590085),(438,125359158239381),(443,1468220762757849094),(444,1468229558850871302),(454,1035945575865442438),(459,38387748699819012279484454),(461,262474118076966323544475885574),(464,436884902143926289),(469,135254830178519),(470,1576329145255452749),(472,125909182636167),(475,1108007568553730214),(477,15053020595190753755202),(479,923326993851793540),(481,53332018733109),(482,932334193106534532),(484,4686004476659773456422),(485,986377388634980484),(486,609123930057148819025361707044),(487,119860593524899),(494,9445881522747389509686),(501,108313439215748),(511,1148557008301703388),(513,48851603591245938703321339543811317766),(517,81922005327925),(523,1071978770998018193),(543,14757800630218742456338),(550,981902380739747986),(561,120960574849172),(565,9445872501804441968788),(567,2251609940426824538008949281472556),(571,51682885550102),(574,1153060608667254972),(577,14899929286),(580,15101255887),(585,67793203943234449202328811394956599318),(586,52232909922324),(588,15503909074),(593,69827377766465),(595,9408884439714383601799),(622,138553499295956),(624,959375034069352613),(634,77682818922107459954049172),(651,11342610565),(658,5132068673491827663548964063748128),(669,15100878996),(674,1076486769678467232),(678,309520677154868823049275588645),(684,743153319124181060),(685,5192923329947630627136762545610900),(688,1062977070777794724),(691,172881056005563541084963187352185109266436),(700,6161744005855072501830),(704,1071984270166769830),(706,125906229469331),(724,35665710034617308832768041),(729,119989097627488584571437060),(730,2393537278867217863065048172249092),(731,792726454290939941),(732,57180980633648),(742,13429788191944442740780),(747,130307430383788),(748,138554371571884),(757,13503584176538181550126),(762,139654017630414),(763,131407076245678),(764,139654017433774),(772,1139531666433941652),(777,69825297104947),(807,454899300049502253),(831,1148522370866495654),(838,4612172464368527114300),(843,1843345),(848,1008859098793828405),(853,1148536116574019782),(857,1000293939491291582530839003186),(864,69826371108926),(865,81917978779698),(871,1153061708313116862),(872,113260906021007),(878,1751936540138848260),(879,53332018872340),(880,1769950938648330244),(881,1787965337157812228),(882,414377898519330836),(883,1751958533056086060),(884,1823994134176776196),(885,8275537590727082831315641160974398),(886,1842008532686258180),(887,117110136324243),(888,2435051291319650533380),(889,3318025),(890,3350793),(892,3350797),(894,29140078370836),(895,172883050415543921871058327633687635976210),(896,3350805),(898,17114521813),(899,32040223973969267557703684),(900,139104663273524),(901,3350807),(902,73752887536048240099328148),(904,3350811),(905,77077285966035880720506976),(907,69273527959604),(908,3252517),(909,140754602934455),(910,122106193731489567594643488),(911,8043708269822064246824),(912,77380661434348274667814952),(914,3252519),(915,761196304130564181),(917,32040223973969267557703701),(918,1769972931565568044),(919,5172571589052354750478507351965736),(920,1783483730447679532),(921,1148522920823586978),(922,1819512527466643500),(923,1842030525603495980),(925,14905230450026009223186),(926,14352044320389790793794),(927,14499618272979467206722),(928,14794766178158820032578),(929,59380607868999),(930,68726725189692),(933,3350847),(934,77380661420835823968157760),(936,4353900032387388465159),(937,3252549),(938,3318085),(939,891803995416363143),(940,9298172415984303898748),(942,3252551),(943,14315123785353289572356),(944,3318087),(946,14942340130748496445506),(947,99515802632276),(948,14610298737421724516418),(949,269902968825080357342314709038),(950,60480052568102),(951,16616688747296235092697038377055305734),(953,906210193905181372408134221865),(954,3318097),(955,563000534983155748),(956,3187039),(957,4353823459644488622087),(958,68010268698575905854128144),(959,3318111),(960,563007134804705316),(963,14905446628856040955950),(964,139649319157856),(965,756685010740740136),(966,1026900988382969956),(967,307042076661112988414421516332),(970,954843394345042004),(972,1652879341253935148),(973,80273342496832),(974,1134987379439861884),(975,1143994578694602878),(976,963850593599782998),(977,819735405523927094),(978,1035908187637710950),(979,1008886589873487968),(980,810728206269186100),(981,77078097870495646521802942),(982,1153060604975915181),(987,134152566628500),(988,127006345191596),(998,125908847075538),(1000,1843348),(1002,73753035317191154398240964),(1004,11342610465),(1007,4612176960270029594628),(1010,35737685082148),(1012,1153060607592603709),(1014,120960573808661),(1016,122604070322279),(1018,140204712927452),(1020,1153061708313116847),(1021,572010485164728352),(1023,140204712927415),(1024,38387748641262869798314016),(1026,8781695141208258961583),(1032,539804728798110070748749037703),(1039,468412297619251205),(1045,3984965149811403989012),(1052,531472588946726931),(1056,1031427681311695017),(1064,35738289045525),(1068,8449568142649491169340),(1079,3984965149812410720297),(1081,3837377668281373466665),(1083,9335065928322052685958),(1085,2150098844208105591415719610859524),(1087,2150098844208105591415721020260358),(1092,35737685065760),(1094,8560329705973257527462),(1100,123615875086332472095555588),(1107,9408979023552627589310),(1113,53332488618049),(1118,9076897063191639769236),(1128,463926292795531271),(1130,126456051867702),(1131,51682885672982),(1132,563009333223923780),(1133,69825297276990),(1135,1071984270166614182),(1136,69827176489022),(1137,8560329705973257527465),(1138,1153061708313116883),(1139,4686004479955556556822),(1140,1013432525396541492),(1141,51682885394454),(1142,531458844581601302),(1143,9445881522748330311893),(1144,50583374045204),(1145,140202632470738),(1146,69827377725500),(1147,114905475432480),(1148,1843336),(1149,4353927054535982620742),(1150,120960574963893),(1151,311992929939422362203222278210),(1152,9408979022453115945148),(1153,15100706952),(1154,9408979012007419617453),(1155,60480052396080),(1156,9127592000),(1157,17114259622),(1158,17114259634),(1159,128099816046632),(1160,9003074083391570215081),(1161,1040457422433869993),(1162,9076843046387410722982),(1163,572025880072536158),(1164,30240126828564),(1165,135255031472338),(1166,572017632124526614),(1167,53332018757652),(1168,1099002018432434381),(1169,9445881522748867313852),(1170,807172572689305748030863581190),(1171,14899929223),(1172,572024229194113079),(1173,1026943867390058592),(1174,69827377872958),(1175,99514258554934),(1176,3173137230899041058820),(1177,120960574922900),(1178,105007722922016),(1179,5132068673494926748087891515539488),(1180,756686656652083240),(1181,17114521798),(1182,819737051435286580),(1183,1143996227424780340),(1184,572022030170824763),(1185,69825901232176),(1186,262470492037476332793191841836),(1187,1098995419684708499),(1188,968383332164452484),(1189,135252212596799),(1190,73753035317174660314341540),(1191,140200484724914),(1192,105007722962992),(1193,104465886945415),(1194,47834460618772),(1196,1148541615004549255),(1197,17114521810),(1198,127557107761288),(1199,105015844151461),(1200,118211594346631),(1201,572010483352526896),(1202,8523292078996316242052),(1203,135254360244403),(1204,468430992873914404),(1205,127554691555464),(1206,56631627399206),(1207,8560329682331811217544),(1208,1148541612789596302),(1209,15101255878),(1210,292763115857453076),(1211,14161469606),(1212,1139534415481462938),(1213,140200014921894),(1214,382843355748802580),(1215,1148557008301629628),(1216,140754602959056),(1217,69825901346878),(1218,32989040254996),(1219,77077581113934462802067592),(1220,69825901404230),(1221,118209782366374),(1222,8486470663837037428870),(1223,69827377766453),(1224,68726255484988),(1225,10738630801),(1226,88515048603696),(1227,1310865),(1228,571992890495352870),(1229,35738154696721),(1230,53330676531217),(1231,1044961022799683748),(1232,45633759518740),(1233,743151116342337574),(1234,9445881522749001547998),(1235,1134987379641188476),(1236,463926290647785513),(1237,76171329691790631067287748),(1238,1139514621721690274),(1239,35738289045521),(1240,32989040255012),(1241,262473514794756239832709087236),(1242,4612172464368527048740),(1243,572010484829143110),(1244,436899746759057425),(1245,76473561146694288360972484),(1246,76473634987712128721838227),(1248,531458844581601318),(1249,571992890495377446),(1250,262463237818372264576912883718),(1251,3984965149814021595204),(1252,77380661402821424854696098),(1253,75566866777478066511241399),(1254,604186074354943536038968729682),(1255,3837377660034230853670),(1256,454892702644117542),(1257,1824013929413140486),(1258,572010484829167686),(1259,69827377856604),(1260,42041825443638678169279933591151755396),(1261,50583239802933),(1262,53332018872373),(1263,15369674899),(1264,423386199433461815),(1265,1148555905367113890),(1266,562985691106377760),(1267,68727664549933),(1268,38388007008286933571305521),(1269,53332622442513),(1270,563000535318700052),(1271,563017029469773901),(1272,68726725238869),(1273,55313042251845944516321374),(1274,1098981675453816996),(1275,1040433780048076967),(1276,860257356004376686),(1277,67623992074260),(1278,35667370430758767011749926),(1279,563009333223923732),(1280,1004420926618452022),(1281,68725651431484),(1282,563000536661000252),(1284,454899300049428518),(1285,1098977826827509908),(1286,9335097462319832473764),(1287,108307600261140),(1288,468429891953074224),(1289,53332622876704),(1290,9408965512754617868478),(1291,75566940623001157109170323),(1292,122602056810528),(1293,9445881522749001547966),(1294,8560320698775009263749),(1295,68727664844892),(1296,1148555359906676919),(1297,68725651243059),(1298,563000534983155732),(1299,135252682399795),(1300,9371909852130196578344),(1301,75566940623001156706558099),(1302,1040423327438913576),(1303,53332153114644),(1304,7674566190327676371077),(1305,53332153114677),(1306,81917978796085),(1307,1187976),(1308,16510574807),(1309,68725181423666),(1310,135254830145749),(1311,121510061416513),(1312,139654017376430),(1313,11342708884),(1314,292766963879641105),(1315,9298257996474201030804),(1316,1013430876867526816),(1317,14295670944),(1318,130299510718512),(1319,486445941139071012),(1320,77380587633871627382128813),(1321,68725315903508),(1322,68725315903541),(1323,4353927054535982473286),(1324,77380587633871626778149068),(1325,69827176489054),(1326,68725181661204),(1327,9408915964908889538722),(1328,127008694296791),(1329,135254360244371),(1330,118210789040275),(1331,1098981675319574549),(1333,4353927054535982620710),(1334,1107994922022486151),(1336,117112082825397),(1338,1040455223880638626),(1340,1148518522240204962),(1341,35737685065745),(1342,11208491143),(1343,572013784303329321),(1344,4538430527368699109446),(1345,1153045214430601376),(1346,1153060607928934560),(1347,1153045214095081632),(1348,68727664844860),(1349,9076838540034976899143),(1350,1310853),(1351,117111142907997),(1352,121504558719036),(1353,114362497957957),(1355,1035944471051493460),(1356,9076843046387410083975),(1358,69827377815646),(1359,124807187701924),(1360,15101255815),(1361,124806717800596),(1362,8781690634858913120422),(1363,118211795779765),(1364,123709756727494),(1365,140202833797318),(1366,138551150108844),(1367,125906229543045),(1370,127006345191605),(1371,896281203341713490),(1372,117107921231941),(1373,1044962121102721159),(1374,140202833797330),(1375,12282282047),(1376,12281438247),(1377,68725584339004),(1378,572016533284118576),(1379,9408965512753543241791),(1380,1148518522441531554),(1381,9076838541688271585446),(1382,468396903785209861),(1383,50583642480708),(1385,14429905059),(1386,1099003665552130196),(1387,68725181661237),(1388,77380661434355418943291456),(1389,1040455772025577641),(1390,1135007166018068534),(1391,1135033556780195901),(1392,1098995416999551045),(1393,17114259637),(1394,9261364533069014925476),(1395,8043748802220791185540),(1396,46734747664437),(1397,959359089606967336),(1398,17282012711237326575327518455906025508),(1399,1035926878865449012),(1400,35738288914449),(1401,125356406022196),(1402,139653278580841),(1403,125356540239926),(1404,138553766936681),(1405,125358553505876),(1406,7785350250756844961924),(1407,8117526758669507674244),(1408,5192923331761572835450359744471250),(1409,9408979013657022865618),(1410,31435797989182994966487072),(1411,454896551270432809),(1412,9003002017000365129797),(1413,563005482785480745),(1414,103908211294240),(1415,7047444454062500708488),(1416,1098981675319574661),(1417,1747442840008957956),(1418,4612172464368527310884),(1419,53332018831392),(1420,130307430383781),(1421,2150190453584585897409895756611588),(1422,9445881522749001416894),(1423,69822679752751),(1424,572022030372397118),(1425,15053020599039849799746),(1426,138005219827910),(1427,463926292258414633),(1428,35738154770464),(1429,7181500464),(1431,633901773896676362166604251298),(1433,53332421550148),(1434,69825498669088),(1435,572010485097603104),(1436,58830851940393),(1438,10293760628022785482818),(1439,125908377288852),(1440,633901773675243358091503009859),(1442,67959174866354879753200827082698178566),(1443,9445872510600199241915),(1444,7674777876553801015436),(1445,35737349496864),(1446,77380661434355418943291554),(1447,35667149065325183895003177),(1448,9076870068535266394319),(1449,936862535100989575),(1450,140202162667727),(1451,139102516822221),(1452,119860593524800),(1453,77380661434351023514378446),(1454,4353679326865501896711),(1455,1144034165945630846),(1456,68010268644528307246350356),(1457,130299510718544),(1458,7181500496),(1459,1099003665686372500),(1460,9003074083391570214949),(1461,16913301571),(1462,69827377799228),(1463,4612154448320481894436),(1464,38085074315869460290191404),(1465,495453140528439366),(1466,1098999269653364757),(1467,8389484636),(1468,4021827107814434635808),(1470,14430101702),(1471,68725651284027),(1472,8389361723),(1473,9408965508355497582782),(1474,4353900032388126597161),(1475,572024230804594735),(1477,1148522920622260288),(1478,123709689569415),(1479,3984965149810598518789),(1480,810742502202318997),(1481,127008492937426),(1482,3099395315889445421062),(1483,1098981675453816980),(1484,1153061709319749815),(1485,58830852235300),(1486,38387232159441056772317225),(1487,657605269786755136),(1489,4353679326866038972454),(1490,1013429776952729733),(1491,1157564206750924981),(1492,563000535318634528),(1494,4612172464368527310916),(1495,563007134804615245),(1496,122609975935040),(1497,4353900032388126400519),(1499,486445941273698340),(1500,35667149065323536439697440),(1501,1459212464192790532),(1502,860252403705200678),(1504,486445941273698372),(1505,968378385771675814),(1506,5192923322692562900758818080989252),(1507,69826908086366),(1508,69825297129531),(1509,3431436709216217350150),(1510,134702322122836),(1511,572025879535558743),(1512,4353900032388327727111),(1513,47834460635158),(1514,105016044560416),(1516,9445872513900345000045),(1517,4686022498754461556768),(1518,108312969494662),(1520,1026940575633997924),(1522,391858251249369095),(1523,15503909077),(1524,138553499295951),(1525,860257356004376670),(1526,14430027871),(1527,5435913577717680563731221784428548),(1529,3837386693623241170985),(1530,135254830145715),(1532,14429184071),(1533,58830852235332),(1534,572022031244574779),(1536,698225990771489792647470661644),(1537,906210193905181372408134221870),(1539,68725181653069),(1540,1393962650317358500624415881583126218140696582),(1541,69826371084375),(1542,3837377684774584655877),(1543,14905446628855839596585),(1544,571992890025566240),(1546,981902380337037398),(1547,9408843900169905340502),(1548,38085074311363111413989420),(1549,3136189716049103593478),(1550,14899929159),(1551,1044962121573073032),(1552,68723839180832),(1553,68725987065888),(1554,122408425186410819356295234),(1555,119688342092277903713206338),(1556,572024230267830327),(1557,382835656684118022),(1558,1004420928631717972),(1559,70126220825214540153864254),(1560,127005875388585),(1561,122609976574016),(1562,3837386691973973729321),(1563,563007134804607024),(1565,134153036538019),(1566,1130537659036631188),(1567,1108007568553951303),(1568,74357498236003469619675302),(1569,68726725247067),(1570,5132053815797784654234915712122974),(1571,15503966423),(1572,135254360342735),(1573,1044949476047986823),(1574,454893802491289620),(1575,127557309087877),(1576,8560316187478465282246),(1577,3837386668332997222436),(1578,131407076245695),(1579,123314344747336099095494722),(1580,1040453574143000708),(1581,604181540181999570305777287332),(1582,76473782561597640269111313),(1583,292185285143143903719556767776),(1584,9003056070092773687460),(1585,1468220762757849127),(1586,463926291520200745),(1587,463906499438460975),(1588,4353895502396998729735),(1589,4353900032388126875727),(1590,3837386691974577709063),(1591,140202431144134),(1592,42374132388109497791028127430919815206),(1593,563017030878896181),(1594,230282539526695494737429979142),(1595,53332622876737),(1596,571992890830938144),(1597,1153045214564835488),(1598,140752589545632),(1599,1013430876397756576),(1600,633902378359595182179011248302),(1601,66800826099900788803485832),(1602,12148015237),(1604,1031427680908943508),(1605,1139534415078654100),(1606,4612154448318535573557),(1607,1107986125593673863),(1608,125355600715816),(1609,87970863521925),(1610,68726724984891),(1611,950348591616041092),(1612,53332488224785),(1613,1187975),(1615,30225949706249592599789572),(1618,4362584081),(1619,69826236964912),(1620,67102983902949884982067334),(1621,572022030170832955),(1622,959370086871089300),(1623,572025878663045180),(1624,135254360367302),(1625,572024230804963407),(1626,70126147096801536703266948),(1628,1099004217925476562),(1629,59380540940324),(1631,68725181661252),(1632,1031424932129833108),(1634,46733606690866),(1635,1013431976714305681),(1636,563005483121025065),(1637,68725986992195),(1638,454892702778163205),(1639,144296839210555928168030771995941166981159),(1640,563009333223759925),(1641,572010484829167681),(1643,35738289086496),(1644,1843335),(1645,114362498449541),(1646,5704802357),(1647,35738289086505),(1648,571992890830938160),(1649,562985691710398496),(1650,47834460618805),(1651,1148545463832297679),(1652,4686004455216075153430),(1653,69825498636355),(1654,105007723020336),(1655,9408979023553500029150),(1656,4353895502396998885398),(1657,35737685082132),(1658,35737819324436),(1659,46733606707253),(1660,6161744002556537618502),(1661,1384608),(1662,123709958094993),(1663,53330676531260),(1664,981901280825409620),(1665,68723839320096),(1666,3689691126247949647876),(1668,90720447922309),(1669,1384596),(1671,6161744005855139651654),(1672,243207025469734916),(1673,1139534415078768836),(1674,1153061708312993982),(1675,1139534415078768788),(1676,1148557009039925461),(1677,1212561),(1680,11342610577),(1681,1098995421161300116),(1682,292768063391268881),(1684,35738289143825),(1685,69827377815614),(1687,1013427027905642644),(1688,130307430326444),(1689,77380661420849021262217422),(1690,9003074084491283415253),(1691,4686035998007800373303),(1692,81917643235378),(1693,531458295094239270),(1694,1044962120297414791),(1695,139102651064525),(1696,8389140497),(1697,562985691240636436),(1698,9003042531802678108308),(1699,2251609936497372893390938420232236),(1700,125908847075476),(1701,125908847075509),(1702,140752589652176),(1703,117110136520868),(1704,122060220833975),(1705,127557309071529),(1706,35738154827793),(1707,15100608533),(1708,69521499588933697965695072),(1709,127557309087889),(1710,139654017433777),(1711,9408852908469007302810),(1712,1153061706366836926),(1713,77078356151936474907336882),(1714,495453138984640553),(1715,562985691106394148),(1716,122056529363007),(1717,15503909011),(1718,1040435979809603750),(1719,1062977070777794597),(1720,53330676457520),(1721,1044962121103302792),(1722,8154397717272777048200),(1723,8154397743112306958472),(1724,121509995208849),(1726,968387732627292295),(1727,140202632470741),(1728,1044935730206638215),(1730,1144006672785416293),(1731,2576128490155799620174094440783916),(1732,531458844850053158),(1733,5963320608758734235036160794886150),(1734,1040457421293019305),(1735,15089819494550180372486),(1736,563003285440069692),(1737,119859586490514),(1739,116560313360519),(1741,252559716987521837668862312452),(1742,563000534513369133),(1743,311992929976338370547801489474),(1744,1468229559052197894),(1745,572017632325853246),(1746,9933226017),(1747,468429893161033796),(1749,1107986125593845895),(1750,8301971678658546483336),(1752,1098994319703179412),(1753,68725987065921),(1754,9408663734184577466400),(1755,531472588476825619),(1757,1843369),(1758,14315123789751604518916),(1759,9335097462319832539309),(1760,125908511531156),(1761,99516540919941),(1762,12148015251),(1764,17047142519),(1765,14362787959),(1766,68726389776420),(1769,57179973738535),(1770,4686004471161141469263),(1771,2515291169097210980392989583048770),(1772,122060220457095),(1773,122060220211335),(1774,17614380564842425028692158333682303012),(1775,572022031244812375),(1776,30830486412040401280090116),(1777,2576128491667288936085707345477676),(1779,824256599484776550),(1780,53332622811168),(1781,262463237744553761983627837444),(1782,122106193731489567393259552),(1783,9076870067985376010409),(1784,792726454291169425),(1785,247607956756593339174915981316),(1786,262460819745340580137078677510),(1788,1008926177124515936),(1789,262470492037476332790507159556),(1790,122105418783588137889505312),(1791,35667370430758766541848598),(1792,122060220809399),(1793,122060220588179),(1794,454892702778335252),(1795,122407539720160235898421252),(1796,17047535735),(1797,1071983716921057446),(1798,14161494171),(1799,999917325514866823),(1800,14161526967),(1801,2028404386586195586886435954900998),(1802,4686022498755199959119),(1803,123709488275639),(1804,8560329705974398263431),(1805,119687567288493311217205314),(1807,68725181481013),(1808,14765695109),(1810,563003285440184340),(1812,35737684967444),(1813,262474119257666047147430658054),(1814,454899300049428500),(1815,1315888263718934519309604655732203339942871044),(1816,463904850171043881),(1817,3837386668332997222408),(1818,50583374045237),(1821,53330676514864),(1823,67103315620048850452799526),(1824,463926292795170823),(1825,2535571103424878000936832075251758),(1826,1384481),(1827,11342708757),(1830,1153061709319823535),(1832,81917643251765),(1833,4353854987594686193683),(1834,6752080353008538148958),(1835,572022031244599355),(1838,6510190624),(1839,32947065962167475334619174),(1840,14295392392),(1841,130857387729111),(1842,68723839320112),(1843,17613609726801645310645872814238875652),(1844,7342691439533838475398),(1845,35738289143849),(1846,454899300049461268),(1850,68725181521973),(1851,74357498236005667501957255),(1852,382843356084346900),(1853,4686004471159463534630),(1854,105009870544944),(1855,1783483730447704105),(1856,64878367359026),(1857,68726724976693),(1858,77380661434358720498507996),(1859,138550613115004),(1862,68723839320109),(1863,495453138984509485),(1866,9445746397716004733073),(1867,262474118076930293647676858374),(1868,105007723020320),(1869,563017031013433421),(1870,14905541226988472623148),(1871,210471267547026247648842784786),(1872,4686004476659773259838),(1874,14647012052442963582982),(1875,572022030170808375),(1877,35737148137504),(1881,247613700556306142509884555268),(1885,1139534415615606848)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xece325817b13e9 0xc76191831d03fd 0x16400187891045 0x103c36440598152) (w 0x149a054c38d081a 0x100647880cd0fb2 0x1882206c0031019 0xb26376854f0592)) (q (w 0x153e286851516b1 0x12f420680590801 0xa3c66682c88d5f 0x192164c4570522) (w 0x3202364c1a70136 0x18e40d687158a2a 0xc9c486890b0e36 0x4fc4f5471b8cd2))) (q (q (w 0x11d402a8c1a8f07 0x16463b86ae8f0b 0x1f1e0ae85548d5f 0x1f762068dbb10bd) (w 0x132439347e38d5e 0x10d461584548e4f 0x214411282ae9087 0x172c3988843061a)) (q (w 0x1a541ed8619193e 0x35c17a86e30d32 0x11542298b7f0176 0x195423a80550092) (w 0x24d22e5c8d7086a 0x13242e54843848a 0x1c4c18082988b97 0x191c3f7827b1592)))) (q (q (q (w 0x143428a8df88e27 0xc245a5873090cf 0x1efc1308af1061a 0xb2c69086e3026e) (w 0x115422980cd0062 0x1c4c42480ef01e2 0x10d440b88b511ae 0x1cba43ec0490006)) (q (w 0x1b5428381450e42 0x11540668d0b1042 0x172c001843510fa 0x1c8602c86af0fc6) (w 0x20c422a81451c8d 0xc21a87211012 0xd5437147218d5e 0x322422b8731115a))) (q (q (w 0xcf416e812105e2 0x2bc4130830d0612 0xb2c69081370f7e 0x1c4c4248049086a) (w 0x2532165c003102e 0xd54456817b0b4a 0x16ec3a187690dc6 0x1c436489ad0d5a)) (q (w 0x39422b87a706a2 0x12d416580cd01be 0x3c423a836f098e 0x1c4c42488d701de) (w 0x1fbc45a86810c8e 0xc32a8435102e 0x9d2165c4ab0092 0x1b544828507028a))))) (q (q (q (q (w 0x342c263c7cf1042 0x1d62364c0030956 0x131c36480df01ca 0xb2c3fa80030956) (w 0x16435787e30b96 0x20ea165c7210956 0x12ac16588310fea 0x1643f185cb0e42)) (q (w 0x175435642cb8d5e 0x145416e862b1bf2 0x7c463a890d0a1a 0x1fbc050868110ea) (w 0x115422b84ab1092 0x15452a88b51836 0x205c21a865508ea 0xb2c35788d70006))) (q (q (w 0x1abc42f8cf700b2 0x295416541f18596 0x14361418c30898f 0x26922e5c0d90595) (w 0x168c211852f0bee 0x19a450783a3073e 0x21c3ed80a103da 0x28b42d189868a5f)) (q (w 0x342c6cb852f0152 0x10d4236844f010e 0x20fc33481490006 0x203443482490d02) (w 0xc4068cfb0006 0x8241648df28153 0xa3c22a84570066 0x24446b80ef1232)))) (q (q (q (w 0x172c26380a904de 0x1640018655086a 0x7c416582870d5e 0xbb463a40a98092) (w 0x92602a81f18092 0xb2621a845708aa 0x2a14263c01f0e3d 0x195416484748a5f)) (q (w 0x10d42e5805911ae 0x182a054c2cb0152 0x31dc3c442c98bc2 0x1643f180031046) (w 0x93c19d40598152 0x18f447140a9861a 0x2222165c5a31862 0x2b6c3d245cb84c2))) (q (q (w 0x1abe0d68d6c8bab 0xacc35a83150805 0xb6c0ff44038562 0x16427587dc8d93) (w 0x217c25e84008e27 0x33ec389840d028a 0x274c3944401881a 0x8b402b840d8342)) (q (w 0x11ec47382ad0ade 0x16418784f1086a 0x1002389c6550006 0x103238fc05919a6) (w 0x39ec1fe856f045a 0x154001830f0d82 0x235c32a843508ea 0x33643c5440d80b2)))))) (q (q (q (q (q (w 0x205c3e880df01ca 0x1cea38fc0030e3e 0x275c2a58621017a 0xc422889b316fe) (w 0x175205ec7650ce6 0x80c19e454b869e 0x1c862f286bc8bab 0x27bc32a84350179)) (q (w 0x13bc21a8cbf0ce6 0x164200804909e2 0x14ec42440bd94a6 0x69418e82b68a77) (w 0x9ec5cb8a0b135a 0x74c29d86470f6e 0x1c7c02c84eb017a 0x27d40b9831c817b))) (q (q (w 0x7720e9c9ad12a6 0x22d229dc1af0b42 0x740e9472f9b76 0x36ec3d341d38c8e) (w 0x254c19181d28e77 0x21220e9c72f0e76 0x294c0e9c1d31b76 0x2f406680df01ca)) (q (w 0x2f638f805909d6 0x33e2191cd0b0e3d 0x158c0ee88af0a82 0x192c0bd85a50a76) (w 0x1cec03888f9115a 0xeec376835506a2 0x394478845707b2 0x3c419180cd01be)))) (q (q (q (w 0xc3c389883908e6 0x13bc2788049017a 0x164200843509d6 0x74a05ec71f0caa) (w 0x3944788cd30992 0x1c7c19180cd01be 0x30220e9c0590802 0x1bfa05dc0bb08a2)) (q (w 0x38ac2b586210182 0xff405d88f10966 0xafc48b89ef0622 0x1541a18bc90ce6) (w 0x235c32a843508ea 0x318205dc0590802 0x10340e940c182f6 0x37ba05ec401017a))) (q (q (w 0x74e3368d8d1482 0x20c40018dbb1011 0xc8e05e805909d6 0x3340018d0b1011) (w 0x2f421a84570a83 0x377c20c8dd68ad7 0x1954577839f13e6 0xb2c41a80871052)) (q (w 0xdc42a088f107b2 0xd441b782cb106a 0x16421a84750176 0xc40488250caa) (w 0x2ee191856b017a 0x2d842178ca50f61 0x20c40a28a43019a 0xc3c20684e309d6))))) (q (q (q (q (w 0x100405e88090176 0x2ee02c8003086a 0x82c14640bd99ca 0xc8e5c383348417) (w 0x10067368e9d1bc6 0x1bb44d988d1115d 0x9b413980331862 0xeec1768cc50526)) (q (w 0xf6405d885f0682 0x13ac27884ef08a2 0x2ec6dd8e3500b2 0x4e42e5440d817a) (w 0x2ec66387b30a83 0x1034424814509c6 0x38d402c84eb0956 0x103605d840d107e))) (q (q (w 0xd622b5c5e50c0d 0x186413880330802 0x19541768cc50526 0x1d3c3b284510176) (w 0x13bc27883d90e7a 0x20344ed834100b2 0xc21a80bd081a 0x30c43fb40bd8176)) (q (w 0x34c74f440182b2 0x337446b845708ea 0x2f405d8655086a 0x19541248474881b) (w 0x27cc4874249886a 0x21c16583a310c6 0x235c23a836f0492 0x1640018655086a)))) (q (q (q (w 0x10341a880bd0176 0x1bfe4b282ca8493 0x28c0cf87250ed1 0x260c1e48543096a) (w 0x1694426884b06e2 0xdbc02a83a30b46 0x195421a88d708ea 0xd4405e80590006)) (q (w 0x21c20683d90682 0x1e1446b419f8492 0x10d422a8655017a 0x115a0cfc0bb033e) (w 0x15405d81f11836 0x235c21a865508ea 0xc0cf880d017a 0x67c60d8454833f))) (q (q (w 0x195423a80550176 0x2f605e88d7086a 0x1d84310856d06f1 0xacc15887290d6a) (w 0x67e27884730806 0xa441ec80331bf5 0x11ec07780d908ae 0x195427784f1033e)) (q (w 0x10d4048826f0006 0x2ec02c82a3000a 0xc54375419f817a 0x82437686e30e62) (w 0x31d414889410066 0x3bc574845107b2 0x19540cf89e111ae 0x1421a809104de))))))) (q (q (q (q (q (q (w 0x2f405d80590546 0x16605d843513b6 0x1aec2758dbb1161 0x20742d685b10caa) (w 0x230a05dc0590006 0x16b40c681ad0ae6 0xc9c15c40bd8b5e 0xc40e8655017a)) (q (w 0x2ec0cfc8cf0cd2 0x16441b884f04f6 0x9260a5805883e3 0x115c45d80cd1a89) (w 0x1f1c64f437997f6 0x100e0668031053a 0x108427987790ee1 0x2cac30282610a36))) (q (q (w 0xee41d783b50b56 0x100c478840d8b5a 0x924465864706f2 0x207444083af0b56) (w 0x9b405d88370006 0x16bc2d8862104ee 0x10d432a81f100b2 0xde432588ba8493)) (q (w 0xcb4595437997f6 0x1642d885ab0d26 0x11544d68a66875f 0x1a04323840d0382) (w 0x230c15683af1196 0x3c423d837500ae 0x2ec46787fd0492 0x188413684e303e2)))) (q (q (q (w 0x195421a85af0b62 0x1644328059106e 0x22ec32380c08177 0x168c0a583551196) (w 0x15cc1a888c31bc2 0x9b4154847506f2 0x235c07780f10c42 0xed42d88655086a)) (q (w 0x2ec44085af0b5a 0x16440e883703e2 0x36ec40e40bb8006 0x13ac4bd88ce8183) (w 0x52c06088b08297 0x213c001881d017a 0x16c4310826d04de 0x10d432a80bb0b5e))) (q (q (w 0x1aec0cf400380b2 0x213c13685ad0006 0x16c432a862104de 0x16405d85af086a) (w 0x1661378e808007 0x290205dca410afd 0x30c470582b70482 0x20ca05ec1ad0596)) (q (w 0x5dc50640c18b7a 0x67e2ee8a808297 0x210454f8a0d03fd 0x7740f08233135a) (w 0x5ec04385a503e3 0xaa6038879e8493 0x296435283e51a99 0xb2e09c87be855b))))) (q (q (q (q (w 0x7c60bd896b03e1 0x7fa1aacb870ad5 0xa6c14b827d02e6 0x17840cd857286f3) (w 0xed62e18e42875f 0x181a201c1490f61 0x33ba206c60d07f2 0x7a23dc5ed0cca)) (q (w 0x135c18d44b586fe 0xc4419144ef899e 0x15ae127856a8647 0xe8c1d384050719) (w 0x1ad62ed85808adb 0x1bae09982430da5 0x158a389c03312f9 0xd2a38fc6230c5e))) (q (q (w 0x8cc0dd472594da 0x1ca60c682b28467 0x12ce26284b31289 0x1316159822b16e1) (w 0x1c6e05081ed0e35 0x37ea397c9250a45 0x37aa39dc37506e2 0xdbc35a419d833a)) (q (w 0x1d0e20f860a8d6b 0xa44759803308ad 0xa0452f88de88af 0x1694253474f9ada) (w 0x5be133816e894f 0x248a016c3090059 0x17ec47d47598ba2 0x159e0b185668ef3)))) (q (q (q (w 0x2c723c2c65b1ca9 0x1e2634086cb0826 0x1f1e14987e91055 0xca44d687591391) (w 0x85c0c24759963a 0x15740a085628fbb 0x60c2b141418c86 0x363c3b147e386ca)) (q (w 0x195421a84550e5e 0x1fd62ce8c908fd3 0x25541a882b50ac5 0x21062ce881a856b) (w 0x208a43ecd851181 0x16743e748818b3a 0x22162cb88ac9107 0x15fa462c08712d5))) (q (q (w 0x166c40448cd8bde 0x167440448d19066 0xd940be834691af 0xa3c08a80c2868f) (w 0x10d406c845508ae 0x10d41378be504de 0x115e2ce881c822b 0x160a46ec5910005)) (q (w 0x185452d40bb8176 0x24962c888b891e3 0x4524a6c5970005 0x2f441f411590ae) (w 0x209c2c88863022a 0x1ac4001859d101a 0x27dc4664115929a 0x26ea466c66503fe)))))) (q (q (q (q (q (w 0x112c5ac894d86ba 0x339c46682850c82 0x151c1a3879b0296 0x218c32184a70cca) (w 0x1a042cb859110c2 0x1674406811510d6 0x45600185890fb6 0x218440687db0491)) (q (w 0xc08a859d0b2e 0x112e2c78bb6822b 0x1a24abc0cd1a35 0x63435a4965827e) (w 0x1cce19087328d6b 0x286a4b5c1371d31 0xc743dc497b8bee 0x219e4338b9892fb))) (q (q (w 0x1e3a4c3c5670519 0x1e244bd49b387ae 0x26ee169830292f7 0x11ba089c1130d49) (w 0x1514510446f8bbe 0x57c1464545864e 0x3e40218562937f 0x11324e4c07d06ca)) (q (w 0xb6c064c0c9094a 0x2da216dc2811396 0x190c18e82930ba2 0x10602083ea894b) (w 0x2f2a1f5c27b155d 0x198c6db43d987b2 0x274e32889169397 0x2ce241cc6631071)))) (q (q (q (w 0x197467449db8b3a 0x1f8e32587e293c3 0x31024f7c5951c65 0x19bc1db49f38cd6) (w 0x1bc602486f0876f 0x862503c3431bc1 0x9dc06142198cc2 0x9de33083ae8187)) (q (w 0x219a1bccc3b06f1 0x1edc45e43af8ffe 0x283632e8e7a90cf 0x29d23a8c6630ea1) (w 0xd0c7154a0f8a02 0x16632b805894ab 0x1daa1dac5ab0769 0xd0c39d476b8b56))) (q (q (w 0xf2632c83c88e77 0x239a237c5ad08dd 0x1adc35948e78ca2 0x1ade1a18cce8d67) (w 0x377252fc3f71ba9 0x198c0044a679736 0x30e21e80c28013 0x297a534c2fb1c3d)) (q (w 0x165c0a64a5f8cb6 0x2c740d18b2e829b 0xd441b7839c8347 0x1d66283875894db) (w 0x15f2537c14518f9 0xc1c7184a73880a 0x14be63e852e94eb 0xab634184cf0559))))) (q (q (q (q (w 0x1a92297c1450a5d 0x18e41604a7787ce 0x1cc1d24a818c5a 0x7fc34282da952b) (w 0x181a16dc9ad063a 0x108c00c4a9b841a 0x17b420b4aaf8852 0x164c0e14ab18a2a)) (q (w 0x1e663cc85ea9567 0xde2564c2350d9d 0x167440b4379935a 0x306c19789fa95a3) (w 0xff429486bb0d82 0x11e44db805507ea 0xfd632a843509d6 0x1fa425c84ad14a9))) (q (q (w 0x195421a847900aa 0x10d427589b707ea 0x283435a86c087eb 0xfd235ac4eb136e) (w 0xfd632a84eb178e 0x162406c82ed0569 0x139438342b58006 0x284c01883f707a6)) (q (w 0x4f422984550a56 0x152408a8435097a 0x115e00184570fea 0x1d623f4c59d1015) (w 0x199422b8ad10daa 0x164442088831102 0x14e23acc7f50c86 0x14ba52ac4cf09f6)))) (q (q (q (w 0x14be0a28a550b3a 0x190c255869f1399 0x2b6e2118c7e939b 0x131c27d8ca50ef9) (w 0x14bc4e6859d15b6 0xc3c35a452f828a 0x18bc31e82ba8efb 0x190c15a8114939b)) (q (w 0x164442087f50a8e 0x2ba600188d70006 0x162440282410f71 0xe141a547b98006) (w 0x2ba43ac8002965b 0x11b43dc82da8eb3 0x36fc3218883089e 0x1644420854715d2))) (q (q (w 0xb6e00185890fea 0xb6c3f4830f0a5d 0x25343ac845715a2 0x164432188410a8e) (w 0x162408a84350fea 0x163446442db8006 0x24ac45744579182 0xb0418386c08a5f)) (q (w 0x160c2c0863d0bb6 0x13ac33689b706de 0x20943be88308eb3 0x24ae6dd82da8efb) (w 0x7fa1bcc64706f1 0x2ba632389ad168e 0x2cc63f9858d0fed 0x1aa2492c5971249)))))))) (q (q (q (q (q (q (q (w 0x2212313c6350c4e 0xb6c0018a2f1b76 0x18f414088cc9673 0x2cee0d6831f1ada) (w 0x2bca5a1c5970fe5 0x2d1e59c800301b2 0xa6c16e87d90679 0x77c12282371c16)) (q (w 0x2d1c32383790352 0x21c59c80cd1686 0xc2c48115124a 0xfd446447d985b6) (w 0xb021fac0030b22 0x164441a4b39863a 0x74c2008b3a968f 0x15a400185890f72))) (q (q (w 0xc2c485470296 0x782200c2db0fb2 0x5dc09b89cd1086 0x21c0508a430296) (w 0x162446281150fb2 0x3341fa82db0006 0x2d1c02482a3145e 0x28608a80030802)) (q (w 0x2841fac591115d 0x8a050c0030802 0x129c3d48285142e 0x23341a3894d19ce) (w 0x1df441e86810cca 0x28432184350fa6 0xb6c2a3814b022a 0xad400185890fb2)))) (q (q (q (w 0x4543ec86430a8e 0x2d1c51983f48143 0x28649580030142 0xc2c488c50491) (w 0x28605087d905b6 0x21ea08ac1650f8d 0x926736829302da 0x1d946d0849108e9)) (q (w 0x10c64542858ec2 0x167c1b0899f0282 0x136426342b58a8e 0xd6c5ac42db89a2) (w 0x1be037875687eb 0x23ba200c04308c5 0x129e322868114a2 0x1df60ac81570579))) (q (q (w 0xcdc1478307144d 0x1cbc21d8b228f73 0xe14037472f8a46 0x974444406f836a) (w 0x236c1fe8d468f8f 0x11e423b891d0876 0x19542758bc91bd2 0x16ec2fd8c4487fb)) (q (w 0x210e0538d108fb3 0x20aa43dc2471821 0x24762dd88cd8b36 0x25f2495c3110e41) (w 0x4ca3bec66d0efa 0x34024bec5050132 0x155a50bc4cf09ae 0x267a1abc61d06ae))))) (q (q (q (q (w 0x1592513c5470b3e 0x28ce32285cf06ce 0x3a72528c23503fd 0x5f450e4b4b84b2) (w 0x237c160417d8a8e 0x236c35d83070bb6 0x19b427587590c2e 0x15541ed8de28eb3)) (q (w 0xa2430987210aae 0x238a144c6190c3a 0xa2246fc34f0696 0xa26149829104e2) (w 0x238e17082f10e69 0x2d2e19b8b4b0679 0x2d8617282f70e69 0x199436a85070345))) (q (q (w 0x1b43ab41a38d02 0x1d5e138828e80db 0xc1c2c3863d1ad9 0xd8421783a696f7) (w 0xbac2ea82929713 0x13ac46d86b48bab 0xacc02b84768d6b 0x35b223bc66301e2)) (q (w 0x19c432d8beb0c72 0x7c01183489743 0xdae1b58367079e 0x1d6632d81ad0eb1) (w 0x225d0c1b11741 0x1c72004c16502be 0xdaa38ecb4b04ba 0x9bc0044bab8886)))) (q (q (q (w 0x2932004c2a3000a 0x136418d4a4d845e 0xb541814bb589a2 0x9741278d9a85ab) (w 0x278467089c301e2 0x2c7c0df81a0976f 0x1c8c1768851051a 0xc3c13780490dc2)) (q (w 0x10f472948519386 0x24d609b8934963f 0x2efe18a818f1381 0x25125e5c25d1ae1) (w 0xc1c67f4bd78982 0x10641294bdf85da 0x2f8e352853f0b76 0x2fae147826d1861))) (q (q (w 0x24aa545ca8b08e9 0xa3c4e2892b8c32 0xbb40258beb102e 0x12445888b70f4e) (w 0x2941444bf18caa 0xad43c6428984da 0x1eba5fbc78b02ca 0xcd412e826100de)) (q (w 0x2fdc0da82c1060e 0x19b4149828f04da 0x2fc41768beb05da 0x2fae06680e101ce) (w 0x2fc612e82610f5d 0x2fde09b81491112 0x1ba25ffcaf10f7d 0x10540324c05819e)))))) (q (q (q (q (q (w 0x30465f587d09813 0x304e09c8d1b0f7d 0x205c60dc25d1112 0x2fae5f58c11017a) (w 0x30261c48c090b0d 0x594702859d0511 0x203415a86fd10c2 0x19b4024886b10ca)) (q (w 0x3343cd81b5017a 0x2fac32a80e101ce 0xd6c604801e8513 0x302633681b500e6) (w 0x13546048e210f35 0x110c222863b1916 0xa265f582891a2e 0x2a2e46d8a8b0d81))) (q (q (w 0x302607080e70f4d 0xa265f5828910bd 0x17e409c8b7b15e1 0x1bc56d809b0f62) (w 0xe140398065028a 0x38407387a9036a 0x240a04dc4d50cda 0x345c22287a90076)) (q (w 0x345c31f8c8f1916 0x20c4413866d0136 0x33d43d1409b8512 0x33d453d87b28513) (w 0x326c47c807117e2 0x33407080e70512 0x1e6a481c09b0fa2 0x39c070890319b2)))) (q (q (q (w 0x3e401d879a94f7 0x1cc68b84451916 0x240c53d814501f2 0x1ec45f889ae8077) (w 0x1ea407f8c9b00e2 0x209418780e101ce 0xec4138145107a 0x7a01dc7d10136)) (q (w 0x2eda1f0c3e10812 0x3bc176898501aa 0x22dc024856913c2 0x124c11587369207) (w 0x3bc4e58839163e 0x9bc6268567087a 0x10f648c89850412 0x10f4249c0f116b9))) (q (q (w 0x1ba4359443d84de 0xac441c819508e2 0xc4c69d8bfd1282 0x24646268163087a) (w 0x240c42f443d84de 0x26c01d88311092 0x26e5278b068077 0x334584447182ca)) (q (w 0x191408a88730d67 0x21cc3f682929207 0x6b415b47ed82ca 0xa340178850949f) (w 0x3c4176826f130a 0x214618789e11072 0x29ee06780d50dd1 0x53c07b807b0f29))))) (q (q (q (q (w 0x30c4136828f019a 0x7cc4e8414f8a1a 0x1343bd41f3960e 0x187c160818d038e) (w 0x13614789c504da 0x1e540c682830581 0x19c03b806b038e 0x1eec02680cd01f2)) (q (w 0xc442ce833d0272 0x204c12e8335060e 0x225c02482ed029e 0x227432d882d0cda) (w 0x2112026c0a10076 0x20b42b4804d10a2 0x136050803b113a 0x124c0a7ca7b16c1))) (q (q (w 0xec026885a8ef7 0xec44881450142 0x9bc583404d8142 0x2d76070846490a3) (w 0x2e525bdc0d51999 0x11825dbc29304e6 0x304632284d10886 0x33c2615c2f716e1)) (q (w 0x23143e74c3984de 0x1ace359886e9883 0x1902622cc5b0ac9 0x5640ad83cf0886) (w 0x3186176883e98b7 0x23bc52c83e908c5 0x21ba63ac6810c8a 0x1dec48c4c7f86a2)))) (q (q (q (w 0x1dee32d826f177e 0xa6a640c63708c1 0x2c245e24c8781d2 0x322c0238d4e9613) (w 0x2f16074827b030e 0x322626884d91bf1 0x31d2648c5db1a29 0xb5264ec4d501d2)) (q (w 0x24042218d5f11fa 0x26ea16ac64509aa 0x10246b088e511fa 0x161a64fc5030a6a) (w 0x6ce2f881b30712 0x3a121c4c0cf1729 0xd322f8c4d50c8a 0x7dc4bd4b95879e))) (q (q (w 0x191448084a71376 0x140c23d4ca189aa 0x303c05386e888f7 0x187c13882730062) (w 0x2e6c58388730526 0x328e32a859b02ca 0x22223bdc0490ef5 0x328e09e82ed1946)) (q (w 0x37f2652c22311c5 0x91c19d4cb791c6 0x37b265eccb7061a 0x26da661cb350eca) (w 0x50c3864cc78c36 0x238c19e470d81d2 0x3e42228c96999f 0x16ec04d4cd388ca))))))) (q (q (q (q (q (q (w 0x191435488ef05ba 0x334a04dc68102ca 0x38840c34cd39c42 0x33660748cd299ab) (w 0x6fe22581bf0ed9 0x330c400c6551001 0x333a661c5291bd2 0x3a45b34ccf981e)) (q (w 0x2c7c189898696cf 0x159a4c3c26f0926 0x261c14684931956 0x159e5e3826f163e) (w 0x2d605a821d0069 0x21824c3c0830165 0x16ec3fa82dd08e2 0x131a655c80d104e))) (q (q (w 0x2d5c18d4ce596ae 0xb74481886099d3 0x1a0c6728ce919e3 0x191465586a50c6e) (w 0x3a42314cab8fea 0x33a627187f899cb 0x6fa67cc3e919c9 0x175a0dfcca70bba)) (q (w 0x339267cc30119f2 0x1a943418b5906b6 0x32ae3228cab19f2 0x1fd44068cf1104d) (w 0x19141de8a590c6e 0xcac663855299e3 0x1da4672875d06a2 0x14a459a85fb0bfe)))) (q (q (q (w 0x13ac43288571bd2 0xcac09b8cd88657 0x21ac27586bb14b6 0x33c443087db101a) (w 0xfcc52c86710d02 0x19543228cab077a 0x9bc1ee432b8fea 0x2184413886b160e)) (q (w 0x17ee16e84e309d6 0x9cc47580d51085 0x2c1c149861f04de 0x17ec430882702ca) (w 0x1fe22fdc2dd0caa 0x346a421c5f30a9e 0x4ec655c7b501d2 0x21ac2758527198f))) (q (q (w 0x1f6c5ac89ad1086 0x134426c880d0bf6 0xcae3fa832b0956 0x17ee32286b30229) (w 0xeec05380cf0dd9 0x15545c783d30c36 0x594466886f1736 0x1ace27284e90caa)) (q (w 0x233408b85270a56 0x2d243da4b8f88e2 0x148c09b813b0832 0x2644c34cd98a4e) (w 0x14ac20c841f0f6a 0xa7c31989a4930f 0x147c30280e90bb6 0x209c66c84e3130e))))) (q (q (q (q (w 0x134410a8b59171e 0x175c10d82210956 0x248c35485bb07da 0x218442b886b0d02) (w 0x215e40687f50c8a 0x17ec41380e91611 0x11f435485bb0c6e 0x1a9a4c3c8610c8a)) (q (w 0x1042eb84670c6e 0x2c405b8c830426 0x10643da80830132 0x148c5ac81370276) (w 0x12ac26884d90a4e 0x203442b84eb130e 0x1063fa86450656 0x20c2198ab7073d))) (q (q (w 0x29641f4832b96ae 0x208c5f8868111de 0x106419e86550c8a 0xb440548578a52) (w 0x1b341e886690eca 0x138c27484e514b2 0x208c42b82590d02 0x191412e880f103a)) (q (w 0xb7419b8307067a 0x215e020813d0082 0x2e644a283091015 0x20744118259083a) (w 0x9744c3c227101e 0x14ac27184e909ca 0xb7419e83370a4e 0x10442b84ab027a)))) (q (q (q (w 0x17fc605876490af 0x37a4400833d1696 0x19545e38ceb0a52 0xb7442b813d09d6) (w 0x93c47148578082 0x1d94016833b066e 0x2e64272841d1016 0x4f428a85270a56)) (q (w 0xb6c2eb83f30402 0x248c35483ed0956 0x207440786450d02 0x10ec02a89b6956f) (w 0xff474e8945050a 0x35b40d881ff0402 0x24a4183881b1016 0x19c434286bf14b6))) (q (q (w 0x2004354856b0c72 0x14a46f484ab0fb2 0x1f3c40786550a4e 0x28a409e8bc9103a) (w 0x19142368ab71046 0x1d9447142858fea 0x181c445822f0962 0x11f435485bb0d02)) (q (w 0x14a46f484ab0836 0xcf44ed86450a4e 0x333a1fec25d0676 0x222c20e822f0eca) (w 0x16ec34082530c0e 0x276c322847d0d52 0xb441247d984ba 0x20f44148b990eca)))))) (q (q (q (q (q (w 0x1f2c38688549117 0x8bc30385bb1246 0x2d043b28945005a 0x222c20f825d0c8a) (w 0x13a4272841d1796 0x181a445c9db09c6 0x1e3c4a28a29845e 0xb14178888a956f)) (q (w 0x13943ec84ab0a56 0xcec16283fd09d2 0xa143fa825d067a 0x2cd43b243fd827a) (w 0xa1238ecde90e3a 0x19545e38ceb1986 0x4f41fe84eb1792 0x1bb2020c04110ae))) (q (q (w 0x9bc4c2849301aa 0x20fc142c655163e 0x176c56c80051646 0x14a416e86071656) (w 0x12c447785bb094e 0x54a1fec59d0a4e 0x33459180590866 0x54e0248985050a)) (q (w 0x219418182c31289 0x11d23ecc4a7050b 0x1f621a1c343068a 0x37a41fe824b04aa) (w 0x19541a185290836 0xd1641385270962 0xff641f854f0e99 0xd164358d4b0689)))) (q (q (q (w 0x130411482550509 0x167429586050c1a 0xa16340874d000a 0x2c8c04581e91801) (w 0x4437686f70e1e 0x354067815f0dba 0x9bc4c2828d0926 0x7a620f841d0caa)) (q (w 0xb74142851b107e 0x1d3400284e509d2 0x37fa142c4e30d02 0x209a36ec21908e6) (w 0x65c36e4285850a 0x393467488630bb6 0xbfc3ed83dd03fe 0x129c47785bb050a))) (q (q (w 0x21ac271859d0caa 0xa16020880d068a 0x14ac16e804903d1 0x26b20f4c52709ca) (w 0x1f6c4138b591086 0x138c1ee81e9068b 0x134426c886b0a4e 0x7a640682850956)) (q (w 0x19f471880a30e69 0x10ec24d872f0c2a 0x46429181530772 0x1ba40af8985021e) (w 0x2c7c370875b0dda 0x124c14681630092 0x43e32a859d04de 0x8a42f58a750d9d))))) (q (q (q (q (w 0x1e5c302860d0bb6 0x1ba427184e90a3e 0x261402480cf021e 0xa340b186550926) (w 0x16ec16e859d04de 0x15423a410f91de 0x8a430f88eb10fe 0x183414786fd0b5a)) (q (w 0xd0c29081190c0a 0x1a0408783fc82a7 0x43e47785cf094e 0x21ac0878d4b104d) (w 0x8a61088268821f 0x2694718866510c5 0x2d46b08409060e 0x153c04c83dd0452))) (q (q (w 0x7dc5ac813b0f6a 0x13642688137050e 0x21ac26c84d1068a 0x20340f48041021e) (w 0x7a60a18034821f 0x1ed4421809904d2 0x14ac20c841f16b2 0xd16041839e850b)) (q (w 0x26401a83211ac1 0x210c3da826903fe 0x4dc3ed8b590276 0x248c2e785d1050a) (w 0x1aa426884ab0082 0x21ac08786450d02 0x43e02786f0806b 0x260c52d82cf062d)))) (q (q (q (w 0x1e3c30c8cb2850b 0x54c25886fd051e 0x33ac27584c10232 0xb3e3388bd882a7) (w 0xe7c3cd837f16b1 0x277c1958e211822 0x10643da83610106 0x149c29489eb0956)) (q (w 0xee627583218caa 0xe7c05b841116b1 0xd840418c110656 0x54c3da85230832) (w 0xa1c0fb82290276 0x13ac2a486550d16 0x16741dc813705ba 0x54e0208035101a))) (q (q (w 0xee40a98cc7104d 0x1aa20a9c041006a 0x149c25583b99902 0xf7627583610c8a) (w 0x159c21e828b0ef5 0x19542758bc719d6 0x107c12f860c8517 0xee632283b887fb)) (q (w 0xf2221dc1b3003d 0x30ec3e9443d832e 0x176c2cf8b508a43 0x296c35d8b5910c6) (w 0x173c31686710d06 0x12ac23e86a90c4e 0x3a459f454f8a4e 0x2e8441f828b104e))))))))) (q (q (q (q (q (q (q (q (w 0x1a1452d81ff10c6 0x1aa42e886370ce2 0x1f6c275864508fa 0x1ed40418d768517) (w 0x148c5ac8419083e 0xa2c25584d109b2 0x1954275854f026e 0xd40a9880d0c8a)) (q (w 0x17cc3fc40358082 0xdfc2634153935a 0xcac608878b073e 0xd844ef8e210106) (w 0x149c29484ab0832 0x2d8c477428b8caa 0x14ac40d84ab0b22 0x1b3c4c386650bb6))) (q (q (w 0x138c27484e50d9a 0x2fc419b83070516 0x1044118681067a 0x2fc2195c2dd006a) (w 0x13ac594833d0516 0x104594832b05ba 0xd409e82dd006a 0x9a411b8ac88517)) (q (w 0x264295841903d2 0xb6c3d7813d0a2a 0x31742e885cf0956 0x208c34089230d52) (w 0xb5c29341e98c8a 0x1aa42dd84ab0c0e 0x156a134c6811246 0x107455b42d78c8a)))) (q (q (q (w 0x149c29584e909ca 0x20f449f82d70956 0x2843458bcb05e2 0x9a416289db0a92) (w 0x124322825d060e 0x7ae0f5874684d3 0x97419d82691651 0xd402081e9027a)) (q (w 0x339c16d41e98516 0x1a0442086a90a8e 0x16242ce88810b22 0xa2c020864503d2) (w 0x7a409e83dc83d3 0xd602080350516 0x286c31880e908d1 0xfa42dd86070bb6))) (q (q (w 0x26c52c88ef1062 0x97445686810c8a 0x19946488d588083 0x10464487890cd2) (w 0x217c12e8335060e 0xd45688817115a 0xc34004404185ba 0x33c06a8335051a)) (q (w 0xc0c13789850586 0x352c16e88b11062 0x205c12e83af1092 0x23bc2e784a710be) (w 0x10601a88b70082 0x8a405a8ced1ac1 0x205c12e82dd03ee 0x1efc04c851502a6))))) (q (q (q (q (w 0x10426c8c890272 0x217c12e8b0d026e 0xd440b87ef116e 0x296c1678ca68083) (w 0x3540cc86ec8137 0x57c37e81c3019e 0x182c1eb83bb0f1e 0x54e2ee8ca71816)) (q (w 0x20c4481863103e5 0xcd442483070e1a 0xcf409c87bf19c2 0x205c12e8645115a) (w 0x26c278815282bf 0x2fac45741e98d16 0x20c4670884903d2 0x1ac445888750c8a))) (q (q (w 0x57c2a4881704ba 0x2b4416e804110be 0x2b440af8d4b006a 0xd442f804105ba) (w 0x101c11480b482bf 0xc1c386813303ee 0x26467083351092 0xcf409b81390f7e)) (q (w 0x205c42f825d05ba 0x8a601d88ae816b 0x21d4345883102a6 0x9743588ad11162) (w 0x15241f9881710be 0x57c26c8c89016a 0x10632280350082 0x10419e81371495)))) (q (q (q (w 0x205c16e885f04ba 0xc1c68a4041806a 0x181c19a85db016b 0x205c42f825d05da) (w 0x322449185bb15a2 0x191445b86810d52 0x1efa0afc0350082 0x9a609b81391692)) (q (w 0x1e2431980e9053d 0x1064134833b060e 0x88442f825d04a6 0x205c2eb82150436) (w 0x248c1f685bb15a2 0x191434086a91912 0xa2e01a88310082 0x5c205ac0b50669))) (q (q (w 0x1cc40e187190052 0x5c62f0819713de 0x22bc33285151349 0x2d417882e102e2) (w 0x181c2ed8b4d1092 0x174412e87ef1162 0x57c145854910be 0x248c2dd8ad1102e)) (q (w 0x22dc34086a91912 0x2d601a80410c8a 0x18e42fd8c871061 0x11f435485bb0c6e) (w 0x22b402088170c8a 0x8a20afc03515a2 0x9c413980311636 0x2c1c43982930b82)))))) (q (q (q (q (q (w 0xa1c458887508e2 0x161a0b8c16513a2 0xa2e31a862d06fa 0x2d435880350075) (w 0x6cc65388ae8587 0x3ac5748df90f4e 0x173c316868301c6 0x189c16b85bb0ba2)) (q (w 0x1fbc322847d0d52 0x3ae01a885e81c7 0x2d435882ed02e1 0x2b4440b80eb04ba) (w 0x10641344171806a 0x175c12982150442 0x63414542218b76 0x1af40ae85db0386))) (q (q (w 0x1a9c31c8671053e 0xcec45780e90442 0x974322830f14fe 0x27d2110c8ad102e) (w 0x22f2134c5d70436 0x1a9c316828b81d2 0x3224110884904d2 0x5c4418815f09b2)) (q (w 0x1fbc32a8645115a 0x3ac05a804115a2 0x329c114415f806a 0x97405a86b10b76) (w 0xd4143881701d6 0xb0c0a988ae82e3 0x5c423e8c8907e6 0x22c443a868b050e)))) (q (q (q (w 0x97405a804115a2 0x152401a881701d6 0xdf41a2417182be 0xcec09c87bf06c2) (w 0x94c65388af0832 0x8862dd830f04ba 0x884091c0e90245 0x27c09942218a92)) (q (w 0x19c27187bf161e 0x72449481370272 0xf3204fc30f0676 0x23404f8849063a) (w 0x5740bf818303fe 0x18e43388685188a 0x884353862d0c6a 0x20c407184d91912))) (q (q (w 0x2b443f7864502e2 0x3ac12e80b50082 0xd60af8035102e 0xa3a020c14319a5) (w 0x106c4a2827112ae 0x37a429385290962 0xbb409e881d101e 0x24c5758cd2813f)) (q (w 0x27c27181430266 0xcdc1278259060e 0x1f3c40482ed1112 0x191462e87af027a) (w 0x964016409f8d02 0x10205ac33d066e 0x191462e87af0f9e 0x1a043fa809f01d2))))) (q (q (q (q (w 0x1b6204fc80d1046 0xd404f80e38d62 0x35e43d7409f8a32 0x14ac20c87f518ba) (w 0x27c255869b05b6 0x4f428c80350c8a 0x3545dd409f901a 0x3ae0b288730526)) (q (w 0xb74090891d0d59 0x102090c4ab01d6 0x1d4c090882701d2 0x107c34087690f6a) (w 0x1f6c43286d90836 0x14a425584b110c2 0x19140508de90a4e 0x1fd404f8519006a))) (q (q (w 0x46414940418092 0x2edc439411b8236 0x2cf2090c165160e 0x9cc47580f30936) (w 0x381462686190c3e 0x13c09081170222 0x107430189cf0392 0x2e6c08d8523171e)) (q (w 0x3e2079c04902ca 0x1ed4413808301d2 0x1fd404f80a101e6 0x2184020813b026e) (w 0x35424986e28083 0x1954626826f019e 0x1dac1388b0681e7 0x182c302824b16c2)))) (q (q (q (w 0x3845cf8c828237 0x346c0a186ad01ce 0x3ac3da82dd0106 0x1064359841f0b76) (w 0x1a0419985db0236 0x1d943a980f30db2 0x2840b28b9b0ed2 0x138c02485190c8a)) (q (w 0x300a075c4e509d2 0x24dc356824b0b76 0x1f6c43181c1135a 0x3ce29584ab0d02) (w 0x2d144e58c0d0e75 0x150c72081970aea 0x346c3da411b8caa 0x1e5c08d80f3083e))) (q (q (w 0xeec3b280e9125e 0x3ac43286d9104e 0x12428c86451cba 0x13ac27284e909c6) (w 0x3ac2df8b8e81e7 0xd4079851d0092 0x1ac07b40eb8a32 0x3ac65588268237)) (q (w 0x1fd404f80f30276 0x218428c80350082 0xd0c58f88988083 0x3ac475847681d7) (w 0x195458f83430dda 0x177c1b888fa81d7 0x57e400852881e7 0x1a043568a4d1289))))))) (q (q (q (q (q (q (w 0xb7417882e10676 0x9744ed841b0db2 0x14a425584b11652 0x191409e8de90a4e) (w 0x166c0208519006a 0x233a0b8c049013e 0x166c2924221978e 0x372114c681027a)) (q (w 0x1a40458007020a 0x8ac0e181c702ce 0x1be417882e111c6 0x1d9438886f50e02) (w 0x10745918b290676 0x8a428d825d083e 0x4f465186d913b6 0x146401a86450142))) (q (q (w 0x12404f859b0082 0x1e0b884e509d2 0x212a06ec4eb02bd 0x3354082c765005a) (w 0x21e445d84ab0962 0x1394571810482bf 0x21e445d815f0a4e 0xbc449b841b027a)) (q (w 0x2ca419d883305ba 0x1a04322813d1796 0x97428c80350db2 0x1fd404f8041000e) (w 0x94c1ef88b2800f 0x1043fa8007083a 0x8ac1424007813e 0x502020c3c91306)))) (q (q (q (w 0x27e1b08d4b1c42 0x4162a3855d0d3e 0x5067108cb508c1 0x1e3a0afc4b5073d) (w 0x5c63b985eb03c6 0x209c0668b611309 0xccc1b08d4b08c6 0x12ac2ed85e10db2)) (q (w 0x138c28c852b1bae 0x13943b2868b0a92 0x8a619084e90092 0x272c4f78ea50385) (w 0x8643a881970bfe 0xe7c2a2836f107e 0x1a041b080830286 0x106420f86d90f6a))) (q (q (w 0x138c28c85690452 0xc8427484e50ed2 0x5c46eb42298092 0x20c2cf83a682e3) (w 0x107c3da886306c2 0x1e4c11481710832 0x13ac27484e50e7e 0x1a2c2a480490642)) (q (w 0x1c28c803510ca 0x4120b8ce5d101a 0x1624322884106c2 0x20340b88595020b) (w 0x5c60038519006a 0x8a62158425098d 0x346c0738c9b0f35 0x1c09d87b513be))))) (q (q (q (q (w 0x1644082417182e2 0x9a62ce880c820b 0x9ce27284b10a4d 0x92142c78f1451) (w 0xe7c0418073083e 0x32e4219847506de 0x14a425584191c42 0x277c1b086550a4e)) (q (w 0x1754123887e8587 0x66c11842cf9112 0x238c016846f049e 0x2d404782f105c2) (w 0x151440d880b0ea2 0x8a437d83a70b3e 0x1d9439f80830286 0x23e024881d0f5e))) (q (q (w 0xcec178828511c5 0x276c12e8b290eca 0x1a0472e8c5d011e 0xb0c27184e90db2) (w 0x1a2c13983611822 0x152428c80350c8a 0x23e0248171000e 0x23a032c1b500c9)) (q (w 0x1c0828171027a 0x1812003c519006a 0x12c4591408f8832 0xd5a082c5290a4e) (w 0x5ac149828d01aa 0x384c5fd873482e3 0x89c10183090dd2 0xcf419b83d9005e)))) (q (q (q (w 0xbb41378985051a 0x8c60748d208337 0x1e6a142c8270f6a 0x3ac08242c381ce) (w 0x9bc66980cd199a 0x107c3da82850286 0x19143ed886510c2 0x12ac2948049000e)) (q (w 0x11dc0cd40eb8a4e 0x12400381bd04de 0x3ac32a8b1f0a4e 0xde465280b4820b) (w 0x2d405488e28337 0x3a441b82858eca 0xb5e024841b1486 0x3a43b287b70335))) (q (q (w 0x106c20f87b10f8a 0x191413982d70286 0x37a42948049000e 0x155a075c0eb020a) (w 0x2e2c1a882650b6e 0x6ac4a9846110d6 0x1e6c57e87850a86 0x3f437f80e110c6)) (q (w 0x21c710841f0f6a 0x4163ed8861107e 0x2514467890d109d 0x9b430c82710d76) (w 0x17fc68580cd051e 0x222419b822704b2 0x66e024865505da 0x3a43d88087146d)))))) (q (q (q (q (q (w 0x106c20f819b1a16 0x12ac075810504e6 0x191429485271bd2 0x391400340eb800e) (w 0x2612075c0eb020b 0xe9a0cdc2ed01aa 0x99604383610b4a 0x3ac00385290832)) (q (w 0x254a075c0071c8a 0x37c401242d79d32 0x5c00e815502ae 0x3a407e42f18042) (w 0xcae4138321810e 0x2d2199c0ef0b65 0xc9c527434391c6 0x1114025834c868b))) (q (q (w 0x33406784650dda 0xac41158c2b130a 0xeec5bd83330566 0x13ac32a84c11c36) (w 0x12ac13784e509d2 0x2d9443087db1c42 0x124322852b0956 0xb345f7435781d6)) (q (w 0x8ac615831902e2 0x2dec19982b30562 0x386c3a586f90ea6 0x107443088651646) (w 0x2841ab851b083e 0x9bc27280490caa 0x1ba20b8c0eb09d6 0x26140888b610186)))) (q (q (q (w 0xeec1318a108187 0x1b84376816b0e72 0x30c08b80cf051a 0x2d943a8854304ee) (w 0x1b2061c26f16f6 0x3843cd81af070a 0x1b63ed8e2119a6 0x2d64088c4251ae5)) (q (w 0x168c03684d109b2 0x4ec3da80c310c6 0x4dc28f8861010e 0x1240de864502e2) (w 0x1c07584e509d2 0x30e31d894c80db 0x10142558b591972 0x106460883a30a56))) (q (q (w 0x243c043826506c2 0x152400381bd0c8a 0x10ac2128b58822f 0x9941b087b51822) (w 0x1c03681170276 0x1cda036c0070656 0xeec18683090406 0xbb42608337051a)) (q (w 0x1245b2826f1112 0x1b407584e509d2 0x2b845fd41178a56 0x10744a288bb00b2) (w 0x33418683090406 0xbb44c28337051a 0x16613780491112 0x5c63b287870169))))) (q (q (q (q (w 0x45c20c826500b1 0x139427480070c8a 0x1b409e806d01d6 0x20dc11887c480b3) (w 0x8c672e8284822f 0x1c3228c5d022e 0x3ac27284e90092 0x4f402c806d0d02)) (q (w 0x4f4118405980da 0x164467886b00db 0x139427484eb0092 0xb0c07e405981d6) (w 0x19a44a989cd1456 0x191441f8087064e 0x3343dc41178d02 0xb0e33480fd04c7))) (q (q (w 0x334c04584ab024d 0xa3c14680cd005e 0x50c37c8271059a 0x9643d983bb128a) (w 0x213c3eb8c5d1cba 0xbb419b82270586 0x1a0402486451112 0x45c27284e9010e)) (q (w 0x22e00380eb00b2 0x1ea4093c32712a5 0x3a407380e1127a 0x4f4045808701fa) (w 0x16400380a1022e 0xbb416b879e8117 0x3f407380e1127e 0x2154043886b1c8a)))) (q (q (q (w 0x3ac27580590116 0x8c202cc0070142 0x22e151800504e6 0x267a075c5a503e1) (w 0x164402c41178b4a 0xd8459683a283e3 0x5f60be808713be 0x1f6c2c4859710c2)) (q (w 0x16400381f110c6 0x13941e881708463 0x101429481fd09d2 0x2a420c83a31822) (w 0x2494043826506c2 0x1c42688351186 0x8c400280590b12 0xd242228b5c82e3))) (q (q (w 0x38841d283a7070a 0x9942c48b43010e 0x14a429384190956 0xb0e02c80070c8a) (w 0x2bdc2cb88bb0115 0x5f2045c23100b2 0x22c0beca2702aa 0x162400382c309d2)) (q (w 0x22e0f8817100b2 0x1a0b8c26f0fc9 0x2d5a045c08b0642 0x10141c6801f0186) (w 0x21c1328c110746 0x2494061c3610c8a 0x1642c4800708da 0x22e082808a83e3)))))))) (q (q (q (q (q (q (w 0x218a082c0190699 0x165c43042318b22 0x2cec3ac8af48587 0x62c4b788df02ea) (w 0x1c2868321010e 0x2d0c0f8808b0b12 0x16240f8817d00b2 0x482003c00700b2)) (q (w 0x16622583db05da 0x353c5d38a0b09c1 0x22e13d864501d2 0x64c33d825503d5) (w 0xf2452d809b0082 0x327c16a8b588083 0x346448084a70b9e 0x11aa04dc4d50c8a))) (q (q (w 0xb744ca417581d2 0x974340890117c6 0x20644c488228317 0x7c672b86b683d7) (w 0x2c0c64e86311941 0x24ac14742cd8daa 0x33449c82ed0492 0x7ac1ba814519a6)) (q (w 0x28440c82cd1046 0x1f3c40786550c8a 0x205c40684d5103a 0xc1c4c141eb800e) (w 0x138c36a82c11046 0x14dc29f80631016 0xbb45fb839f130a 0xd340668b8d00e6)))) (q (q (q (w 0x304440486310c7e 0x352c3e68d4913be 0x388440681eb06c2 0x1c40b84d50f9e) (w 0x9260a38ada83d7 0x319216ac00710bd 0x32da02cc16500b2 0xa437886e90272)) (q (w 0x27bc13b89cb0386 0x20c40458849032e 0x390416a825d00b2 0x164405088ad0a86) (w 0x7ac01a88b110ea 0x23c46354059800e 0x19540a9860b09e2 0x1064408408b8bba))) (q (q (w 0x16ec2e785d10c0a 0x1efc4e282dd0d5a 0x22c122825f0496 0x22c443a868b0bba) (w 0x28a0a9c04b0a92 0xcd44e282d78c3a 0xa9c12e82ed051e 0x18dc025807302a6)) (q (w 0x32e43d38831019a 0x19147108d4b1a92 0x1c45888750caa 0x54e1b08c1113be) (w 0x26404184251ae9 0x222409b81390f7e 0x268c62243199062 0x29c40cb863f0c76))))) (q (q (q (q (w 0xb5412e83190246 0x54c644869f0d46 0x191402c854906c2 0x1c01a81eb0b22) (w 0x4540ba882680b3 0x164423580cd10c2 0x484413412389aa 0x1adc5e28bfd058a)) (q (w 0x29fc5358c0b107e 0x17042df8e411312 0x219443085dd037e 0x19540508123054e) (w 0x2a52091c591000e 0x1ea41b78153971a 0x24fc07082ad1312 0x19140508e2102ea))) (q (q (w 0x4540c5846b09aa 0x135423580cd0c8a 0x20cc0f488c0822b 0x45445d8175059a) (w 0x13542c8864504ba 0x16409180490b4e 0x2e341c6411583d6 0x30441d383a30846)) (q (w 0x31940e4835100ce 0x16fc0f8417582ca 0x26245358c0b0b82 0x195441e8aef194e) (w 0x334a0c5c9db04ba 0x302c35b41bf900e 0x17744c4830b14d6 0xcf419a8137037e)))) (q (q (q (w 0x17042df86ad05ba 0x18dc1a88bc10b76 0x191407488fd1916 0x62c12e86d509aa) (w 0x195423689db02ea 0x97402c86d50b22 0x974045417583d6 0xdfc5f0418b9176)) (q (w 0x110c5c6835b152a 0x3a447e8aff1916 0x2304710818b1066 0x45436a81750fe6) (w 0x164434580490246 0x169c02c84d503d6 0xe9c02e839c822b 0x88421e80408247))) (q (q (w 0x181420c853509c6 0x26c43585dd0caa 0x164432286a50b76 0x10626a87cd0c6e) (w 0x97c0308dad0f69 0x2e34045839f048a 0x352c3cd882700e6 0x10415388651c42)) (q (w 0x1644003868b0092 0x11141b08c110a92 0x2f8a020c4d50f9a 0xee416e825d132a) (w 0x18dc1b085910c8a 0x45402084d50f9a 0x21fa045c1eb00b2 0x12c19a828f05ae)))))) (q (q (w 0x124710879f05da 0x85c5c8409b92ea 0x329c2dd85650d5a 0x191414389db0136) (w 0x97406683610b22 0x28cc3ee86ac8137 0xe7c1bf801f0b9e 0x352c3d48073171a)) (q (w 0xd8460886451c42 0x1f34222863b0c6e 0x195404d817589aa 0x111431d86371a92) (w 0x1b5402084d50f9a 0x7ac02c81150116 0x83 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,6980034645),(2,1491011),(3,139102515896407),(4,17614035657403322253988199937570127876),(5,1310855),(6,117110136438931),(7,1040445876421034153),(8,1805979735667294212),(10,127008694263955),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,657604719426961424),(19,1148544910854865062),(21,6678387956154433765413),(22,14905446628856175190060),(26,9445872499604613038167),(29,76776124638478873618284631),(32,9335088446320591822935),(36,67),(38,9372085527155850346583),(50,8523287575394876719239),(54,32040113293504824629272631),(55,127005875118215),(68,127008023134406),(71,114906347962472),(72,391858251249393671),(79,76473118411324070779592872),(80,16979255381),(81,4353900032388126728239),(82,1107986125593821247),(83,35667148993257142550298631),(84,35737819275296),(87,52292129844532700460974216),(90,14905446628855973863456),(93,76775866388575340004229286),(94,139653480374441),(96,1026919679476473908),(97,76473118415829319271751849),(100,117661972979867),(110,572010484829118496),(113,17248813183),(117,1139536611954204808),(121,4353900032388328251471),(122,84024698282161779601981458),(128,68726725247027),(129,1613957),(130,65894242622850079749456006),(134,119989023840511190087385094),(135,175650282145914884),(136,1044962121035686024),(137,77380587633871626778149073),(139,1031448573777354916),(141,87970863521927),(142,12148015168),(143,633901773896676362161167859792),(144,257522056647699677509469937670),(145,127557309071495),(146,125908847091925),(147,140200014848135),(150,118209782284435),(154,46733271162933),(160,604184865318402917431044898984),(165,9335097462319832473769),(166,815232904803950684),(167,32038969464754120205443078),(168,1153061707239112815),(169,1044958823239434375),(175,8043717277023198052487),(180,14295302277),(183,262473513614020486333089488900),(184,35737819324452),(186,9335083949321054650420),(190,1044962122512638121),(194,810742502202318980),(195,8412674664949647474820),(196,1026919682362613892),(200,17614218290707897049534109230584750124),(205,35737819324421),(206,17614360195764928077432756408097587204),(207,4686027002354558885958),(208,10847144907794660253702),(209,77078356151939224693342370),(217,9076838540037728886919),(219,609136625549358428175966994566),(220,1035923583082487942),(221,1035927981531652230),(224,1148555359436914863),(229,563006585048571945),(230,9076843046387410346119),(231,69827377856572),(232,2150158270771006118244577152696359),(233,9371986446864738533545),(242,98967322140813),(243,604186074244249544311061151885),(249,609123930056802017665133969449),(251,12685050031),(252,17614319690372888063741565640026431525),(254,1035947774888738918),(255,102266259734690),(261,490925348289396781),(268,4058752127206894788649),(272,139645896450142),(276,981899629007347752),(280,15435898944),(281,1035927981732978822),(284,135252212621487),(287,8191282198221545406598),(289,16040902799),(292,123709823770769),(297,486445939729899561),(305,74355690085702754573393952),(306,125908377272489),(307,1319612968828518444),(308,11275149376),(309,572017632124346423),(313,53332421566496),(314,9445881505701604638880),(315,468430992672481327),(316,68726724984883),(322,262470492037476332793661677600),(324,55011511845290072835792916),(325,9076897079684448559266),(330,4538430527368699109414),(331,103366241058964),(336,135252682399925),(338,10773389486384832880644),(340,9371707178055021658238),(346,76473081517835373134643368),(347,12752183462),(351,69827377741886),(353,15301681216),(355,1008875592206434356),(356,468430991464464431),(357,1008885487811174433),(359,2150098845719521151874586942537734),(360,16912310364),(362,1139533865321947200),(365,9335047913926496157736),(371,68723436593188),(376,96768365977616),(397,981897982156111924),(398,105015642783906),(399,1148522920622260386),(400,14295670953),(401,4686022498752313917487),(409,14647106643980540108804),(412,35738288988192),(415,80273342496835),(417,14905446628855638245408),(418,140203236188329),(419,1099005318040723589),(420,887298196832829572),(421,896305396087570564),(422,950348591616016516),(423,124804368744580),(426,4686022498755199959087),(428,1459221259950268420),(431,112713230590085),(437,1031444175731146949),(438,125359158239381),(443,1468220762757849094),(444,9334867748498441519252),(452,3099395315891592929286),(454,1035945575865442438),(459,38387748699819012279484454),(461,262474118076966323544475885574),(464,436884902143926289),(469,135254830178519),(470,1576329145255452749),(472,125909182636167),(473,1031427681043259561),(474,37782953658532082238308398),(475,122060220588198),(477,15053020595190753755202),(479,923326993851793540),(481,53332018733109),(482,932334193106534532),(484,572014334193680422),(485,986377388634980484),(487,119860593524899),(496,1076480171736342663),(501,125906363785349),(506,981901830581166144),(510,486445940870553617),(511,1148557008301703388),(512,990909029164556421),(513,1013408883009814544),(517,81922005327925),(518,59380607868976),(523,1071978770998018193),(541,74357461319995124302078087),(542,4685941425714630156329),(543,14757800630218742456338),(549,486445391383175204),(550,981902380739747986),(555,1144040764491153513),(561,120960574849172),(565,9445872501804441968788),(567,33551491928950896100589612),(573,1148557008704381135),(574,1153060608667254972),(577,14899929286),(580,15101255887),(585,4353823444802960957447),(586,52232909922324),(588,15503909074),(593,69827377766465),(594,42041480598105342882743467239201480724),(601,2535563671855448907461402672087084),(610,20937734520408289361523942425075482646),(611,981897982156013608),(622,138553499295956),(631,9335065932723052249140),(634,77682818922107459954049172),(646,127005875314835),(651,11342610565),(656,134153036390452),(663,1035953273654026336),(669,8523427179288220205191),(672,4362510353),(674,9408965503957450809504),(677,59848580340443732211957862),(678,309520677154868823049275588645),(684,743153319124181060),(688,1062977070777794724),(693,572016533283807279),(694,8560325195776425787526),(700,6161744005855072501830),(704,1071984270166769830),(706,125906229469331),(724,35665710034617308832768041),(730,2393537278867217863065048172249092),(732,57180980633648),(741,35737684934673),(742,13429788191944442740780),(746,292763115857379348),(748,138554371571884),(760,9445881522747793481941),(762,139654017630414),(763,131407076245678),(764,139654017433774),(772,1139531666433941652),(777,69825297104947),(807,454899300049502253),(831,1148522370866495654),(838,4612172464368527114300),(843,1843345),(848,1008859098793828405),(853,1148536116574019782),(855,1040435979809603753),(858,70126220505421030774784055),(864,69826371108926),(865,81917978779698),(868,619027450555899340452879679642),(871,1153061708313116862),(872,113260906021007),(879,53332018872340),(880,1769950938648330244),(881,1787965337157812228),(882,414377898519330836),(883,1751958533056086060),(884,1823994134176776196),(885,77078245480481431733387424),(887,117110136324243),(889,3318025),(890,3350793),(894,29140078370836),(898,17114521813),(899,32040223973969267557703684),(900,139104663273524),(901,3350807),(905,3136216737647807332357),(906,633902378359595182180152098990),(907,69273527959604),(909,1153061704621695138),(910,2576128492272010109317253591015456),(911,1112516666678870180),(912,572024230804701231),(914,74356280534697629862477956),(915,761196306345156693),(916,752166012648308758),(917,32040223973969267557703701),(918,1769972931565568044),(920,1783483730447679532),(921,140200551743650),(922,1819512527466643500),(923,1842030525603495980),(926,14352044320389790793794),(927,14499618272979467206722),(928,14794766178158820032578),(929,495453140125351953),(930,68726725189692),(935,631419546256333135290557579426),(936,468430991934283783),(937,3252549),(938,3318085),(939,32989308690452),(942,3252551),(943,14315123785353289572356),(944,3318087),(946,14942340130748496445506),(947,99515802632276),(948,14610298737421724516418),(949,32946955232168386186657838),(950,60480052568102),(951,16616688747296235092697038377055305734),(954,3318097),(955,563000534983155748),(956,35667333537270622210105414),(958,15503646892),(959,3318111),(960,563007134804705316),(961,53332622712849),(962,6752080345311889571927),(965,756685010740740136),(966,1026900988382969956),(967,307042076661112988414421516332),(970,954843394345042004),(972,311994441502579288907440308268),(973,80273342496832),(974,1134987379439861884),(975,1143994578694602878),(976,963850593599782998),(977,819735405523927094),(978,1035908187637710950),(979,1008886589873487968),(980,810728206269186100),(981,77078097870495646521802942),(982,1153060604975915181),(987,134152566628500),(988,74355689707397636625268756),(995,35737685008416),(998,125908847075538),(1000,1843348),(1002,73753035317191154398240964),(1006,851279296895164548),(1007,4612176960270029594628),(1009,1044961022799421573),(1012,100066833276982),(1014,66498778860209895488528425),(1016,122604070322279),(1018,15302197353),(1020,1153061708313116847),(1021,572010485164728352),(1023,140204712927415),(1026,8781695141208258961583),(1039,468412297619251205),(1045,3984965149811403989012),(1052,47832917008403),(1056,126455112343654),(1064,454896551404675113),(1068,8449568142649491169340),(1075,1108019661034135700),(1079,3984965149812410720297),(1081,3837377668281373466665),(1083,9335065928322052685958),(1085,571992889958408224),(1086,1144039660952993897),(1087,2150098844208105591415721020260358),(1089,11275624553),(1090,125359358812256),(1092,35737685065760),(1094,8560329705973257527462),(1107,9408979023552627589310),(1113,53332488618049),(1122,15570641059),(1126,486444288650321940),(1128,1026919682362122292),(1130,126456051867702),(1131,98967321649204),(1132,563009333223923780),(1133,69825297276990),(1134,6912925781),(1135,574474000446768720772995268740),(1136,69827176489022),(1137,1819512527936528430),(1138,1153061708313116883),(1139,572017629976780822),(1140,1013432525396541492),(1142,531458844581601302),(1145,140202632470738),(1146,69827377725500),(1147,114905475432480),(1148,1843336),(1149,4353927054535982620742),(1150,120960574963893),(1151,311992929939422362203222278210),(1152,9408979022453115945148),(1154,9408979012007419617453),(1155,60480052396080),(1156,9127592000),(1157,17114259622),(1158,17114259634),(1160,9003074083391570215081),(1161,1040457422433869993),(1162,9076843046387410722982),(1163,572025880072536158),(1164,30240126828564),(1165,135255031472338),(1167,53332018757652),(1168,1099002018432434381),(1170,15436906601),(1171,14899929223),(1172,572024229194113079),(1174,69827377872958),(1176,3173137230899041058820),(1177,120960574922900),(1178,105014165512240),(1181,17114521798),(1183,1143996227424780340),(1184,572022030170824763),(1185,69825901232176),(1186,262470492037476332793191841836),(1187,1098995419684708499),(1188,968383332164452484),(1189,135252212596799),(1190,9335151507164830122189),(1191,140200484724914),(1192,105007722962992),(1193,104465886945415),(1194,47834460618772),(1195,1187861),(1196,1148541615004549255),(1197,17114521810),(1198,127557107761288),(1199,105015844151461),(1200,118211594346631),(1201,572010483352526896),(1202,79792683055667943508590596),(1203,135254360244403),(1204,468430992873914404),(1205,105014165512252),(1206,56631627399206),(1208,1148541612789596302),(1209,15101255878),(1210,292763115857453076),(1211,14161469606),(1212,1139534415481462938),(1213,77380661434359820144066734),(1214,1013423728363831441),(1215,1148557008301629628),(1216,140754602959056),(1217,69825901346878),(1218,32989040254996),(1220,69825901404230),(1221,118209782366374),(1222,8486470663837037428870),(1223,69827377766453),(1224,68726255484988),(1225,10738630801),(1226,88515048603696),(1227,1310865),(1228,571992890495352870),(1229,35738154696721),(1230,53330676531217),(1231,1044961022799683748),(1232,45633759518740),(1234,9445881522749001547998),(1235,1134987379641188476),(1236,463926290647785513),(1237,76171329691790631067287748),(1238,1139514621721690274),(1239,35738289045521),(1240,32989040255012),(1241,307042076661112990063823175724),(1242,4612172464368527048740),(1243,572010484829143110),(1244,436899746759057425),(1245,105016045502636),(1246,76473634987712128721838227),(1247,270245118056177705),(1248,531458844581601318),(1249,571992890495377446),(1250,262463237818372264576912883718),(1251,3984965149814021595204),(1252,9003056068993060438149),(1255,3837377660034230853670),(1256,454892702644117542),(1257,69827377872990),(1258,572010484829167686),(1259,69827377856604),(1260,42041825443638678169279933591151755396),(1261,7181180969),(1262,53332018872373),(1263,15369674899),(1264,571992890495377430),(1265,1148555905367113890),(1266,562985691106377760),(1267,68727664549933),(1268,38388007008286933571305521),(1270,563000535318700052),(1271,463901001410486280),(1272,68726725238869),(1273,8560329703775375245478),(1274,1098981675453816996),(1275,1040433780048076967),(1276,860257356004376686),(1277,67623992074260),(1278,35667370430758767011749926),(1279,563009333223923732),(1280,1004420926618452022),(1281,68725651431484),(1282,563000536661000252),(1283,3763487110841554223108),(1284,454899300049428518),(1285,1098977826827509908),(1286,572008833883758630),(1287,127008694263970),(1289,53332622876704),(1290,9408965512754617868478),(1291,9335065932723455115348),(1292,122602056810528),(1294,8560320698775009263749),(1295,68727664844892),(1296,1148555359906676919),(1297,68725651243059),(1298,563000534983155732),(1299,127008962683044),(1302,1040423327438913576),(1303,53332153114644),(1304,7674566190327676371077),(1306,81917978796085),(1308,16510574807),(1309,68725181423666),(1310,135254830145749),(1311,121510061416513),(1312,139654017376430),(1314,292766963879641105),(1315,9298257996474201030804),(1316,1013430876867526816),(1320,860289795288826018),(1321,68725315903508),(1322,1153060607929049248),(1323,4353927054535982473286),(1325,69827176489054),(1326,68725181661204),(1327,69824827498575),(1328,127008694296791),(1329,135254360244371),(1330,118210789040275),(1331,2109620692289712716714784967737380),(1332,8389304373),(1333,4353927054535982620710),(1334,127557308047429),(1335,17181712591),(1336,117112082825397),(1337,74357719601440902302277839),(1339,77380587633871627314897093),(1340,1148518522240204962),(1341,1823994136525709318),(1342,11208491143),(1344,138001461469350),(1345,1153045214430601376),(1346,1153060607928934560),(1347,1153045214095081632),(1348,68727664844860),(1349,4990044759106894469259077324824638),(1350,1310853),(1351,117111142907997),(1352,121504558719036),(1353,114362497957957),(1354,127557309087879),(1355,1035944471051493460),(1356,9076843046387410083975),(1357,495453137709432877),(1358,69827377815646),(1359,124807187701924),(1360,15101255815),(1361,124806717800596),(1362,8781690634858913120422),(1363,118211795779765),(1364,123709756727494),(1365,140202833797318),(1366,138551150108844),(1367,123709689569413),(1368,1148544912465641617),(1369,463897152650002468),(1370,127006345191605),(1372,117107921231941),(1373,1044962121102721159),(1374,140202833797330),(1375,12282282047),(1376,12281438247),(1377,68725584339004),(1378,572016533284118576),(1379,9408965512753543241791),(1381,9076838541688271585446),(1382,468396903785209861),(1383,50583642480708),(1385,14429905059),(1386,1099003665552130196),(1387,68725181661237),(1389,123709823770784),(1390,1135007166018068534),(1391,1135033556780195901),(1393,17114259637),(1394,9261364533069014925476),(1395,8043748802220791185540),(1397,959359089606967336),(1398,17282012711237326575327518455906025508),(1399,1035926878865449012),(1400,35738288914449),(1401,125356406022196),(1402,139653278580841),(1403,125356540239926),(1404,138553766936681),(1405,125358553505876),(1406,7785350250756844961924),(1407,8117526758669507674244),(1408,5192923331761572835450359744471250),(1409,9408979013657022865618),(1410,31435797989182994966487072),(1411,454896551270432809),(1413,563005482785480745),(1414,103908211294240),(1416,1098981675319574661),(1417,1747442840008957956),(1418,4612172464368527310884),(1419,53332018831392),(1420,130307430383781),(1421,2150190453584585897409895756611588),(1422,9445881522749001416894),(1423,531476438915145747),(1424,572022030372397118),(1425,15053020599039849799746),(1426,138005219827910),(1427,463926292258414633),(1428,35738154770464),(1431,633901773896676362166604251298),(1432,126459139350633),(1433,53332421550148),(1434,69825498669088),(1435,572010485097603104),(1436,9076622340864987152546),(1439,125908377288852),(1443,126455917649972),(1447,35667149065325183895003177),(1449,936862535100989575),(1450,140202162667727),(1451,139102516822221),(1452,119860593524800),(1453,77380661434351023514378446),(1455,1144034165945630846),(1458,7181500496),(1459,1099003667699654837),(1460,9003074083391570214949),(1461,16913301571),(1462,69827377799228),(1463,4612154448320481894436),(1464,38085074315869460290191404),(1465,495453140528439366),(1466,1098999269653364757),(1467,8389484636),(1468,4021827107814434635808),(1469,55528894382085),(1470,14430101702),(1471,68725651284027),(1472,8389361723),(1473,9408965508355497582782),(1474,4353900032388126597161),(1475,572024230804594735),(1476,8560320698225253294216),(1478,123709689569415),(1481,127008492937426),(1482,65894242622850078675615876),(1483,1098981675453816980),(1486,38387232159441056772317225),(1489,4353679326866038972454),(1490,1013429776952729733),(1491,1157564206750924981),(1492,563000535318634528),(1493,1031441426817859781),(1494,4612172464368527310916),(1495,563007134804615245),(1496,122609975935040),(1497,4353900032388126400519),(1498,9335047913926496256052),(1500,35667149065323536439697440),(1502,860252403705200678),(1503,4686004449718382747689),(1504,486445941273698372),(1505,968378385771675814),(1506,76472970819349933284827304),(1507,69826908086366),(1508,69825297129531),(1509,53330676457513),(1510,134702322122836),(1511,572025879535558743),(1512,4353900032388327727111),(1513,47834460635158),(1514,105016044560416),(1515,2150175606465544500002193808932908),(1517,4686022498754461556768),(1518,108312969494662),(1519,105009870544949),(1520,1026940575633997924),(1522,391858251249369095),(1523,15503909077),(1524,138553499295951),(1526,14430027871),(1528,92368640942129),(1529,3837386693623241170985),(1530,135254830145715),(1532,14429184071),(1533,58830852235332),(1534,572022031244574779),(1535,8264789916149141192736),(1538,14942159966418610733060),(1539,68725181653069),(1540,1008923424519667808),(1541,69826371084375),(1543,14905446628855839596585),(1544,139102919499972),(1545,1008887686834429985),(1546,981902380337037398),(1547,9408843900169905340502),(1548,38085074311363111413989420),(1549,8264807930547650601001),(1550,14899929159),(1551,1044962121573073032),(1552,68723839180832),(1553,68725987065888),(1554,122408425186410819356295234),(1555,119688342092277903713206338),(1556,572024230267830327),(1558,1004420928631717972),(1559,70126220825214540153864254),(1560,127005875388585),(1561,122609976574016),(1562,3837386691973973729321),(1563,563007134804607024),(1564,4353895502397200211990),(1566,1130537659036631188),(1567,1108007568553951303),(1568,15570591784),(1569,68726725247067),(1571,15503966423),(1572,135254360342735),(1573,1044949476047986823),(1574,454893802491289620),(1575,127557309087877),(1576,8560316187478465282246),(1577,3837386668332997222436),(1578,131407076245695),(1579,123314344747336099095494722),(1580,1040453574143000708),(1581,75566940622994009411387555),(1582,76473782561597640269111313),(1583,292185285143143903719556767776),(1584,100059652210741),(1585,1468220762757849127),(1587,463906499438460975),(1588,4353895502396998729735),(1590,3837386691974577709063),(1591,140202431144134),(1592,42374132388109497791028127430919815206),(1593,563017030878896181),(1594,77380661434349923868516500),(1595,53332622876737),(1596,571992890830938144),(1597,1153045214564835488),(1598,140752589545632),(1599,7268503610982702424105),(1601,66800826099900788803485832),(1602,12148015237),(1604,9335061429123894853728),(1605,1139534415078654100),(1606,4612154448318535573557),(1607,1107986125593673863),(1609,87970863521925),(1610,68726724984891),(1611,950348591616041092),(1612,53332488224785),(1613,1187975),(1619,69826236964912),(1620,67102983902949884982067334),(1622,959370086871089300),(1623,572025878663045180),(1624,135254360367302),(1628,1099004217925476562),(1629,59380540940324),(1630,14905446628855638204448),(1631,68725181661252),(1632,1031424932129833108),(1634,46733606690866),(1636,563005483121025065),(1637,68725986992195),(1640,563009333223759925),(1641,9003002016997144002708),(1643,35738289086496),(1645,114362498449541),(1646,5704802357),(1647,35738289086505),(1648,571992890830938160),(1649,562985691710398496),(1655,9408979023553500029150),(1657,35737685082132),(1658,35737819324436),(1659,46733606707253),(1661,1384608),(1662,123709958094993),(1663,53330676531260),(1664,981901280825409620),(1665,68723839320096),(1666,3689691126247949647876),(1668,90720447922309),(1669,1384596),(1671,6161744005855139651654),(1673,1139534415078768836),(1675,1139534415078768788),(1676,1148557009039925461),(1677,1212561),(1680,11342610577),(1681,1098995421161300116),(1682,292768063391268881),(1684,35738289143825),(1685,69827377815614),(1687,1013427027905642644),(1688,130307430326444),(1689,77380661420849021262217422),(1690,9003074084491283415253),(1691,4686035998007800373303),(1692,81917643235378),(1694,1044962120297414791),(1695,139102651064525),(1696,8389140497),(1697,562985691240636436),(1700,125908847075476),(1701,125908847075509),(1703,117110136520868),(1704,122060220833975),(1705,127557309071529),(1706,35738154827793),(1707,15100608533),(1709,127557309087889),(1710,139654017433777),(1713,77078356151936474907336882),(1714,495453138984640553),(1715,562985691106394148),(1716,122056529363007),(1717,15503909011),(1718,1040435979809603750),(1719,1062977070777794597),(1726,968387732627292295),(1727,140202632470741),(1728,1044935730206638215),(1731,2576128490155799620174094440783916),(1732,531458844850053158),(1733,5963320608758734235036160794886150),(1736,563003285440069692),(1737,119859586490514),(1739,116560313360519),(1741,252559716987521837668862312452),(1742,563000534513369133),(1743,311992929976338370547801489474),(1745,572017632325853246),(1746,9933226017),(1747,468429893161033796),(1749,1107986125593845895),(1752,1098994319703179412),(1753,68725987065921),(1754,9408663734184577466400),(1757,1843369),(1758,14315123789751604518916),(1759,9335097462319832539309),(1760,125908511531156),(1761,99516540919941),(1762,12148015251),(1764,17047142519),(1765,14362787959),(1766,68726389776420),(1769,57179973738535),(1771,2515291169097210980392989583048770),(1772,122060220457095),(1773,122060220211335),(1777,2576128491667288936085707345477676),(1779,824256599484776550),(1781,262463237744553761983627837444),(1786,262460819745340580137078677510),(1791,35667370430758766541848598),(1792,122060220809399),(1793,122060220588179),(1794,454892702778335252),(1795,122407539720160235898421252),(1796,17047535735),(1798,14161494171),(1799,999917325514866823),(1800,14161526967),(1801,2028404386586195586886435954900998),(1802,4686022498755199959119),(1803,123709488275639),(1804,8560329705974398263431),(1807,68725181481013),(1808,14765695109),(1810,563003285440184340),(1812,35737684967444),(1814,454899300049428500),(1815,1315888263718934519309604655732203339942871044),(1816,463904850171043881),(1821,53330676514864),(1823,67103315620048850452799526),(1832,81917643251765),(1835,572022031244599355),(1838,6510190624),(1839,32947065962167475334619174),(1840,14295392392),(1841,130857387729111),(1842,68723839320112),(1843,17613609726801645310645872814238875652),(1844,7342691439533838475398),(1845,35738289143849),(1850,68725181521973),(1851,74357498236005667501957255),(1852,382843356084346900),(1854,105009870544944),(1855,1783483730447704105),(1857,68726724976693),(1859,138550613115004),(1862,68723839320109),(1863,495453138984509485),(1866,9445746397716004733073),(1867,262474118076930293647676858374),(1869,563017031013433421),(1870,14905541226988472623148),(1872,4686004476659773259838),(1875,572022030170808375),(1877,35737148137504),(1885,1139534415615606848)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e3454a837f03f9 0x322c43b844306b6 0x20d202cc7f71a2e 0x1640668e2d01d2) (w 0x206c2d388b910c6 0x1660038041115e 0x18c42684a50581 0x2e34176839f130a)) (q (w 0x38840ba834d00e6 0x18c41b08c110fee 0x1f34222863b0c7e 0x16426a8d49019a) (w 0x10400388af10c6 0x21c00389088083 0x36ec02040598082 0x26e09b8cd68117))) (q (q (w 0x33c3748da50169 0x456176819b130a 0x1fe20c5c8b1146a 0x31d464485f30a2a) (w 0x62c41880e906f2 0x16402487ef010e 0x1c29787510082 0x1b0423988e68317)) (q (w 0x22dc2ee8989061e 0x1c45680590316 0x21243f7871a8317 0xbb44b541bf800e) (w 0xadc07f883103d3 0x29ac0c6808716ce 0x21240df88b70bba 0x10402c86450316)))) (q (q (q (w 0x1954003852f115a 0x28d404381148317 0x1c3a880491162 0x57427a8d4e822b) (w 0x3a45d383510aae 0x22b42a181151062 0x302407e4115800e 0x21240938087000e)) (q (w 0x14bc0c586d9022a 0x1660208059000e 0x1cc4374833318d1 0xaa208ac309005a) (w 0x964653412781c2 0x16604580588317 0x10423685a50185 0x82c653405980b2))) (q (q (w 0x17c2045c25905d6 0x1c43d241bf8daa 0x1f4407f8a8d01c2 0x1c4578041028a) (w 0x5940b8404180b2 0x5c600388ad00b3 0x1a8c19e813719a5 0xa7a0f5c64505ba)) (q (w 0x16ec31f83510ab2 0x191435688fd08c6 0x26bc3df41f181d2 0x14543698417060e) (w 0x7c464485ed06fa 0x10433287ef03d6 0x5c441880e904ba 0x22b401a88b70d02))))) (q (q (q (q (w 0x5c600382d5102e 0x22b419382ed03e5 0x5c4163884904ba 0xb5445b80410cca) (w 0xd20b8c007102e 0x132071c17101c6 0x44464441718d62 0x4dc09c8cd30f7e)) (q (w 0x1ca2088c7ef0c8a 0x91437481db01e2 0x21c0888889016a 0x38c45888750b46) (w 0x33c0cd8041146a 0x9bc146815d130a 0x20c416a82ed0caa 0xd1442440b5800e))) (q (q (w 0x22dc02080e3016a 0x1c0208171000e 0x2d419080e2816b 0xcd205ac007110a) (w 0x6fc01d40e38622 0x1e05a8041000e 0x18ec31885a30399 0x21dc0d98b588077)) (q (w 0x21840f889ad06b6 0x3a464580410fb6 0x18dc221863b0c62 0x2d400384d511fa) (w 0x54e1c281528223 0x2bfc0db837d18b5 0x18ec31b863102a6 0x54e71088fd0886)))) (q (q (q (w 0x5c63568b19053d 0x66e43b843b1359 0x104c19e81370a6d 0x1f3c62d858704ba) (w 0x5c416e819b02ae 0xd6c0a983910732 0x18fc31d84430222 0x2f1464586310c6e)) (q (w 0x10432280e911fa 0x44605a800709aa 0x21da0a9c1b50581 0x191468b803b0f6e) (w 0x1c088803b81d2 0x1fd2088c0b50082 0x2d408880070076 0x1a7c01a40078082))) (q (q (w 0x157415a8035813e 0x5f42a3864506c2 0xee00380410b3e 0xd842ae81750069) (w 0x167c0be85470c8a 0xec14380070082 0x38140a78b06800f 0x208c187880a806b)) (q (w 0x1cb416f828c8077 0x6846cd872302da 0x20e415880f10c9e 0x17da020c26f1382) (w 0x122c11e857b081e 0x1b3436786371502 0x276c432409f8cd2 0xe042d18582816b)))))) (q (q (q (q (q (w 0x2d4489881c8223 0x213c45288c31176 0x10641c0800e82e3 0x2fec1a888c316ca) (w 0x5c445280b5103a 0x3c2cb8170801f 0x2d603e8168801f 0x120c1db836f0af1)) (q (w 0x144c32985af0b5a 0x229442788cf001e 0x20dc6398864801f 0x5c6271848482d3) (w 0x88433782bb0c7e 0x16c44fc86510d62 0x29120bac6510b5a 0x5d4427419b827e))) (q (q (w 0xc1c27186c082eb 0x12020d0c2b7076e 0x9b466241b38c52 0x22940ba800e839b) (w 0x5d64d08454801f 0x38ea0f5c25d1015 0xa40e141f184ba 0x7f61c0883483e7)) (q (w 0x181a105c18f1ccd 0x2d6a10bc5bd0b32 0x2c3435442218daa 0xa9c4448708854f) (w 0x1c42d87bb04c2 0xa9e26786830142 0x1c7c0aa81830795 0x120c1c783950756)))) (q (q (q (w 0x266c3de42a99542 0x44c15482ad90ba 0x14d40a38137054e 0x42c181810905ba) (w 0x1aa4352821f0a72 0xab2085c683099e 0x1aa416e810b12f2 0x51c09b82a70d06)) (q (w 0x20ba085c4cf0a72 0x121442e87bd0b96 0x42c31186290c8e 0x14e409b8147054e) (w 0x36473c410b899e 0x216c003885c854f 0xab63148b2e8553 0x190215ac1471d29))) (q (q (w 0xb02162c15902b6 0x28441742cd80c6 0x2843ca42d5905a 0xdec24042d7800e) (w 0xc6614a86bc8607 0xc0a190c6511155 0x13f463d430389fa 0xd1656987ea8657)) (q (w 0x34021abc66f090d 0x33ba1bacc150142 0x13dc08543798cce 0x6ce31181b28733) (w 0x2c921d7c4050905 0x178c36043b98c5a 0x127457343cd89da 0x1cc21ecca63147a))))) (q (q (q (q (w 0x20ea1eecba916fe 0xf7e19e82f505da 0x10ee33384ff114d 0x11f435686810db1) (w 0x11c604187b088d3 0x11ce1b584d308c1 0x1a6217cc2f9137d 0x41c18244778b76)) (q (w 0x291401241078dde 0x211c0508844804b 0x126e001885c88fb 0x129639b87910b99) (w 0x129e33b86750769 0x7746c0807b11bd 0x224225ac50d035a 0xa4a260c0a1000e))) (q (q (w 0x32e4066863b16d2 0x1a4c25585bb1a92 0x13861b086490d2a 0x13c60ab815b0b05) (w 0x13d63f5866b0702 0x143628785090635 0xb56417800705a9 0x58422582070385)) (q (w 0x56c0ab8aa48897 0x14be1ae85d88a4b 0xb1229fc2ef0669 0x1e7a2a7c4410c8a) (w 0x13fc1bc45578e0a 0x14e41f183ce86f3 0x1b540a483990a7a 0x1e2c12e82168733)))) (q (q (q (w 0x842cf85a30f1a 0x1f3a2acc01d002e 0xd4412e84191aa6 0x16f434686070c0a) (w 0x1e5417a8a270f1a 0x842ac84f50006 0x13d60aa801d002e 0x13d42c488c51105)) (q (w 0x5c010879b0fee 0x24ec3d044f5803a 0xb5c00e8021002e 0x156600e80170042) (w 0x17e42adc4130905 0xb5c3d083810ab2 0x7d42ed84f51006 0x1fdc00e80170042))) (q (q (w 0x13d61c0852483eb 0x167c3c682f516d9 0x8400e82d71006 0x2a243c64525802e) (w 0x1e5417a8a270ab3 0x19cc3fb81550006 0x8400e82d71006 0x355c3f74567802e)) (q (w 0xd441c989d512aa 0x1fcc513871f0fce 0x159c462878b0b36 0x55c0aa85250afe) (w 0x7427a87eb02b6 0xdbc3fb80170042 0x14962c485668727 0x55c29283930b01))))))) (q (q (q (q (q (q (w 0xe4e3fb84f50fd6 0x149623184ab0d31 0x33242de87d30ece 0x1e343c5879505ea) (w 0x167c2d183910006 0x19942bf85870b12 0xb5c40183930f3e 0x1fdc0fa84f50fd6)) (q (w 0x843cd815b02ae 0x15620fac01d002e 0x1ea4147861909c2 0x5c01080cd01d2) (w 0xc1414f4391803a 0x5540ac81ef0c9a 0x8400e82d703f6 0x2ae434c4393802e))) (q (q (w 0x21643c685bd191a 0xbd41c883930f52 0x5542c480030f2a 0x843cd82d71006) (w 0x1ea21c8c01d002e 0x1a5430c8393160e 0x118c04384ab0f16 0x1e3417a846d0ada)) (q (w 0x15a40ad8155133e 0xb5c40181f50f36 0xe4e00b8021003a 0x2f0227ac1651881) (w 0x2cc41c983510b7a 0x56c0aa899f0f1a 0xb5c40181f50ad2 0xe4400e80170042)))) (q (q (q (w 0xc2ca8c408727 0x7d41c987e70ab3 0x13d414943938722 0x1d9c4cf87a90f1a) (w 0x3342ac879505ea 0x56c0aa83910726 0x1e6c16b880303ea 0xe4600e80170042)) (q (w 0xe4e0aa81591a9d 0x13d61a885510a49 0x10fc0088c6d0e81 0x1f842a68491017e) (w 0x155a008c5430ffa 0x1a342e4801111ea 0x9bc4d8816d09ea 0x194c2c682f50f2a))) (q (q (w 0x7401080170f42 0x2fe56987a28023 0x8400b87a10022 0x261405f4011803a) (w 0x2fe00e80170042 0xbd405f80cd0021 0x7401080170f42 0x2fe1bd8b7c8023)) (q (w 0x34fc30484d1079e 0x5c010801d0f42 0x19bc4c287a282db 0x10fe00e80170042) (w 0x5c010837b13b1 0x14441e74491803a 0x153c34184910902 0xbb40b680cd087e))))) (q (q (q (q (w 0x444018d3f0c8a 0x1e54220879b03ea 0x7401080170f42 0x1a745ba82888023) (w 0x843388c731006 0x16ec220801d002e 0xbb4067876e82db 0x1e8c13787e10512)) (q (w 0x65c010801d002e 0x27844cc830f00a6 0x5b41628667100e 0x9bc3f986490882) (w 0x8400e80170f46 0xa2609e8c7882db 0x97433789510581 0xd843c5856502da))) (q (q (w 0x443f98649022e 0x56c0ab815502b2 0x1e6c3d0879503ea 0x4600e80170042) (w 0x1e5400883930fa5 0x4600e80170042 0x8fa0aac5951739 0x256c2078e0d0732)) (q (w 0xdbc0aa879f06f2 0x7ec28081450906 0x740fa87a30f36 0x1fba0aac0170042) (w 0x7bc182815503e2 0x7400b879b03f6 0x1f4a0aac2dd0042 0x55429041598f6e)))) (q (q (q (w 0x8400e80170f42 0x1b7c6dd87ee82ab 0x199c34082c50866 0x843d08011019a) (w 0xbc20adc01d002e 0x338419b82450272 0xc140ad8807061e 0x5543e7852105ba)) (q (w 0x1e8c3cd81fb03de 0x55600b8021003a 0x23d40adc95b0f3d 0x191c40184c905ea) (w 0x1e6c3d081550c52 0x7400b87d30022 0xc3c69541558042 0x7400b802102b6))) (q (q (w 0x843cd81f51006 0x18a4323801d002e 0x1e843d1815502b2 0xe4400e80170042) (w 0xe443d08ad30fa6 0x55600e8021002e 0x32ba0acc5cf0ac9 0xd44153415b85de)) (q (w 0x5c176879a82db 0x4409a8021003a 0x7400b83450f46 0x36c2da40118042) (w 0x55200bc26f01a6 0x1eaa008c3910022 0x4cc3338411082a 0x436069810c803b)))))) (q (q (q (q (q (w 0x4ba0aac43908a9 0x7be241823f0822 0x2ff20fac4d31505 0x318c2b841fb8626) (w 0x12f4372423f8ae6 0xbc62618698858b 0x27fa182c4af1885 0x133429c43138976)) (q (w 0x13245018a5c868b 0xc3c4f48ce08723 0x10bc52443938ce6 0x1e8c187879e8733) (w 0x122a1e7c66f0cce 0x199c1a6834b0a26 0xd2c24344158022 0x1e9221fc011069a))) (q (q (w 0x138c21f866b1306 0x120a20ac4150f3e 0x105620a80110696 0xd2c20a83cf090d) (w 0x2d641e7c011069a 0x441df83cb078a 0x15f411e85f8882b 0x19cc50f443f8b06)) (q (w 0x12be3ae823e8923 0x164c21e45218ed2 0x165c4d58be08a4b 0x192c5f0454d8b12) (w 0x13822a6c5970a9a 0x2cfc06682fb13f6 0x33454744e18f2a 0x16f40b288cd162a)))) (q (q (q (w 0xc3ca84e10f1a 0x30541a683490b3a 0xf2c1df83c5082a 0x305416b879d0022) (w 0xf2c1df83c5082a 0xb5c4d544e18022 0x153e1a786490b4a 0x5ac33a84cb08dd)) (q (w 0x3a0c54486990c0a 0x154617d85bd1976 0xe8c20c85a30f4a 0x1e742cb8087073e) (w 0x153c3c684610c8a 0xd341a58349067e 0xf141e58415182a 0x13843c58011077e))) (q (q (w 0x305416b84de8a9f 0xefc1e283cb082a 0x1e322a7c54f0022 0x10642c485a50aa2) (w 0x1e74043839f0746 0xd2419f854f1a26 0x13843c5834d0696 0x21c1d1433f8022)) (q (w 0xd2419f87a50b46 0x13843c580110696 0x1e8c1378a3a867f 0xd2c00185910a96) (w 0x30543ca84e10f16 0x105419f83750f3a 0x441e283bf0796 0xc5388794867f))))) (q (q (q (q (w 0xd241a782d70a9a 0xf2c20a8c15069a 0x1ea400883bf078a 0xd544a242d7867e) (w 0x132c25b82e905fa 0x188c6d5433f9512 0x1b54085434f8c56 0xe743ea89aa8217)) (q (w 0x16e42f189d286ab 0x1386016833a8997 0xcfa2a5c0e708cd 0x16f433989d71c2a) (w 0x37c07287a0867f 0x153e0748cac8a9b 0x1546038807b0f41 0x28e2a180a318bd))) (q (q (w 0x2d7a2abca23160d 0x234a2acc427085a 0x10022b3c0a10976 0x9745594401808e) (w 0x16be12e853e8af3 0x49e07f812701f5 0x51409380e71a11 0x16ce30c8a88824f)) (q (w 0x21522dbc26f1acd 0x277c48c879f12c2 0x334220815d127e 0x172e44e8dc10086) (w 0xf6426c82fb11a5 0x215433789610f3e 0x110440382931232 0x103c2ad43d9819a)))) (q (q (q (w 0x12ac17d87768ab7 0x234c32284668b9b 0x11040ae883d0b9a 0x2a9c2008043008e) (w 0x25a44644047808e 0x62455383510932 0x21f4460844102ba 0x2274023889d0b96)) (q (w 0x232422b8968808f 0x2304220815d0932 0x62644e85cb06a2 0x12ac322878111a5) (w 0x10c20085cd88ce 0x1e7a021c44102ba 0x168c1d1807514c6 0x118a03ac66b0702))) (q (q (w 0x373446945cd8b9a 0x11841ec893e8ba3 0x23242e685d10c8a 0x11040ae804300ea) (w 0x11c0c48af51182 0xcf2021c89d0b96 0x2232023c20d040e 0x171434c40758a8e)) (q (w 0x41c3cf418985fa 0x24fc0b98179172e 0x10c4558007107a 0x11c3494107913a) (w 0x359c13886191832 0x89c0ae88cf020e 0xc1c42a8953067a 0x22ac00388d3066e)))))))) (q (q (q (q (q (q (q (w 0x234c17a889d0086 0x10c455889d000e 0x16dc49f8d0a820f 0x22ac00388d302ba) (w 0xaea106c89d0086 0x215408386230c56 0xbd419b8307041a 0x10c455800711a6)) (q (w 0x2ca44114107913a 0x41c00388d305ea 0x10e44e80431156 0x2c4107803f0119) (w 0x2d7c2ac8099016e 0x2ba01fc4d3099a 0x1e7c0f281850126 0x100407c80e101d2))) (q (q (w 0x1f2c45b8083007e 0x4dc44e8139027a 0x49c45b403f8086 0x2274021803f027a) (w 0x10e26282b0807f 0x355201fc03f10d5 0x41e12d80af85ea 0x152a093c4f70755)) (q (w 0xbd463c418586c6 0x12ec603852a83cb 0xf662038430841b 0x1006573837b0031) (w 0x4443d489bd13ed 0xd1c70c866b0296 0x235c5a386430a8e 0xc6a088c58915e6)))) (q (q (q (w 0x52e24e840707c6 0xc6a1a3c3671a5d 0x246a1b3c42d084e 0x178c25944078c7e) (w 0x309c33c8a5a8967 0x13163ad875d0e7e 0x6341b789670581 0x14822a5c5730ae2)) (q (w 0x1cc2290cb171772 0x100424344af895e 0x110469f8a3d0a16 0x1b0428e833a8b97) (w 0x17361b788fa8a3b 0x174610c836f12e5 0x170465382031975 0x17ae6ed834c8baf))) (q (q (w 0xdbc1c089891069 0x1316262823e8be3 0xc6a2f9c5131079 0x23ca239c64908e6) (w 0xc41645fb8a1a 0x52c1d74603905e 0x25cc41843af85aa 0x4bc05580fe8c4f)) (q (w 0x14ac09b813b0f62 0x12840a584ab0832 0x13bc41883e30636 0x44416a40ab875e) (w 0xebe05584dc8223 0xebc2988cfb11ad 0x137e1f184de875f 0xd8432485471355))))) (q (q (q (q (w 0x2ac1f1858915e6 0x3021d7cb47075e 0x18bc4eb85bb0aba 0x17ec1d5883d0c46) (w 0x10041c78395093e 0xf8c0a584ab0fa6 0x52c24180ab1076 0x4be049812e8183)) (q (w 0x1aaa0a5cd971c1d 0x1064459438f91ca 0x14c651f8826893f 0x13341b38d410f61) (w 0x2ac41d85311062 0x3044178003105a 0xe3a055c827075e 0x30a2060c409080a))) (q (q (w 0x11c41cf4367861e 0xd442958419083e 0xbd409e8a0308a6 0x2a341a6438f8992) (w 0x1f4c0a2895b0892 0xebe001882f0706 0xbd41d788f51079 0xc41789730992)) (q (w 0x1a543388d32875f 0x20f41c7866706f6 0x4f429388f509c6 0x1a2c1d788310db6) (w 0xbd42648003105e 0xebc1c0838e875f 0xe043138003105e 0xe3e001882f075e)))) (q (q (q (w 0x130c17a8b790d31 0x126441a43af827a 0x2ecc63445318ca6 0x142c288831a8c4f) (w 0x19ee09e88308c6b 0x19f62ed8e6315dd 0x1a16229872b08a9 0x1854183866f0a95)) (q (w 0x10f452d86c1104a 0x10f6329811105aa 0x1a4e16a8bb50249 0x375c30d851b0d09) (w 0x1aec342cb170a42 0x2cdc290861517b6 0x2534637831a8a43 0x398c2a3859f0bda))) (q (q (w 0x1a6e16a86430702 0x14ac58b84ad11fd 0x4942ff882d0a52 0x2694183869f0676) (w 0x20a42e7850d0da6 0x177c333846d106e 0x20f434083791062 0x176c73188350cfa)) (q (w 0x1ab2256c82705aa 0x138c25586d317aa 0x1a7634085290a56 0x11a436984ab1431) (w 0xcf419d82dd060e 0x190c256869d0bfe 0xde441886810cce 0xb542ed867d107a)))))) (q (q (q (q (q (w 0xde4418813d104e 0xb542ed867d107a 0x2d545da4469904e 0x49616a8441024a) (w 0x284c295841b0d09 0x20dc414848d027a 0x11a42a482d508da 0x194c4138125105a)) (q (w 0x444345869b106a 0x5c450944ad8956 0x4944168667027a 0x1b4a0b8c2d5104e) (w 0x284c10e84e31376 0x10ac35683f1027a 0x199c32185cf06ba 0x494416868105aa))) (q (q (w 0x100420b421d904e 0x1ec43e9850d0636 0x209c340864318ba 0xb540b884470222) (w 0xc4068810e8cfb 0x114c12e81c90386 0x12ac404815d0dbe 0xd7410e89110aca)) (q (w 0x10cc31d867d0b9e 0x31743d8882d02e2 0x209c09286810c86 0x11c4059410f8222) (w 0xef41f785f7046e 0x2ac34d82430f62 0xe7c03c85ea8167 0xd44059850d0802)))) (q (q (q (w 0x5c4219844908a6 0x1f4c25580ab095a 0x31743d8882d05aa 0x209c09286810c86) (w 0x11c203cc10f0222 0x209c340864318ba 0x11c3c740b38222 0x181c20e841b026e)) (q (w 0x8dc12e8d65016e 0x16942fb848d1012 0xe7c1d3837b0802 0x11a42a487d31052) (w 0x1a043218c5d0f62 0x43c1218111104e 0x1a2c16a80b30d36 0x20b42298351093e))) (q (q (w 0x15c2023c827024a 0x10cc30d848106de 0x2cc25e80468167 0xb5433384690a1a) (w 0x20d43298125105a 0x1ab2023c1110d36 0xef42e785f703ee 0x190c0878079008e)) (q (w 0x100a023c69b0d02 0x3154195813715e2 0xde421d86d5060e 0x209c16a80471062) (w 0x8f42c140478d36 0x19ac1c085470b3e 0x202203cc5f50bf2 0x167c2d28835087a))))) (q (q (q (q (w 0x2fb43c187b11ab6 0x20f4234882705aa 0x147c52d40b3808e 0x1484198860b0c2a) (w 0x20d44168ea10ae2 0xdbc1bd83810d26 0xb5423688371052 0x11a441385490222)) (q (w 0x1a2c023883d0ca2 0xc6c341811e821f 0x2ac3d884250856 0x2fb405987830832) (w 0x11a4321811105aa 0x43c02388270db2 0x7f424140b39062 0x2094280866f0a96))) (q (q (w 0x1aec183830f0c2a 0x2fd4160410f8d82 0xc3c0c688250cde 0x20d47508577060e) (w 0x138c241836f0702 0x20f432880b3021e 0xb544138469008e 0x120c16a40478222)) (q (w 0xb542f884e30167 0xb52087c0471066 0x47e02388330be2 0x6d43d8835f05ad) (w 0x20d431f82c10f06 0x152c24388310c6a 0x19bc4b980b314ca 0x1b0435d8615060e)))) (q (q (q (w 0x43c0888651023e 0x9ac41240b385aa 0x7e2059c10f0166 0x20b42a9880906a6) (w 0x2f9c533876b0b46 0x63430a86790b02 0x20a45068bc91252 0x17942ed8833106e)) (q (w 0x2cc57783810bc6 0x444412830f05aa 0x311c577410f808e 0x47e27182d50166) (w 0xe045f6410f821e 0x5c64b982d4824b 0x1e0c22a89570f61 0x1cdc0b8883118ae))) (q (q (w 0x9740c681c302c2 0x10cc31d88090b0e 0x2f9c4168499017a 0x176c41988371052) (w 0x2f2433585e30bca 0x2bbc1c0810f023e 0x44435882d50166 0x34fc2fd40b3808e)) (q (w 0x88205ec2d50882 0x2dcc41a410f89fe 0xe7c1f48a76823f 0x20d20b0c62908fe) (w 0x126429884870b9a 0x199c02388330222 0x5c6059883d05aa 0x325a0fec0ab0225))))))) (q (q (q (q (q (q (w 0x7f40b0421d80fa 0x1a0402382d50d8a 0xe0408f41618c52 0x8740b0848306de) (w 0x5c422484470636 0x4443e985db0ab6 0x20f416a80471066 0x17fc19d411f8166)) (q (w 0x194c47d84bd0a56 0xc1c1b78381106a 0x20cc08886d30906 0xb543408667008e) (w 0x2cc41e80bd105a 0x2cc2f94047823e 0xab2023c2d5008e 0x122455e84ef0482))) (q (q (w 0x20c41bc843b0daa 0x1a0416a87d3008e 0x19ea023c0b3107a 0x120c1bd83810442) (w 0x2cc41e80470a26 0x31da023c82705aa 0x2ac29c40b389c6 0xe2c04440bd8a7a)) (q (w 0x19bc14182bc8113 0x47e023883a8223 0x20c428081450179 0x1a2c38286d7075e) (w 0xc6a0b0c11f104e 0xbcc18b417189a6 0x245c1178941128a 0x1d943a486730d7e)))) (q (q (q (w 0x118473484a883fb 0x260c56083c88443 0x9ae3438d328487 0x1b3459782411349) (w 0x13340b842ad8d02 0xc5e18783a082e3 0xc3c2ee82951851 0x9042fc432b8cc2)) (q (w 0x1cc1c280648663 0xb4c1088a5080cb 0x79e0f383f086bf 0xb02190c6550641) (w 0x120c31f836f1a1e 0x1c43643e9890a 0xe1473b43ef910e 0x87c4fa43f18cda))) (q (q (w 0x192c2a3817f0abe 0x90416044038b3e 0x90633681b1100a 0x31c55a82d3172d) (w 0xb6455a42d38c96 0x151c33682d30c82 0x216a169c64b04f6 0x100c0ff42d985ea)) (q (w 0x100e16980210362 0xb0432086c70661 0x103c325827b018e 0x151c201857f111a) (w 0x87c14f40c78cda 0xcc6325817f0abe 0x31c198824103fd 0x9ec2a3802105a6))))) (q (q (q (q (w 0x10fc0da83c48043 0x19b43f187250b06 0x31e010827b0a8e 0xd2a169c54707e1) (w 0x15f40ab81b50fc6 0x842a3866d0afe 0x3244d686c882af 0x358c34085ef063e)) (q (w 0x9ec2a38dbf018e 0x2f72063c1570c96 0x17644d5855f07e2 0x278c320844d0782) (w 0x192c13d85470cda 0xd22063c0c70042 0xcc42b1804507e2 0x192c13d854702fe))) (q (q (w 0x138c15a40c98042 0xf1421f41578956 0x151c33682d30696 0x1f8c06480c70042) (w 0x4413d82410a8e 0x158c50e8348818f 0x6d41a58183056b 0x192c2a3857f0afa)) (q (w 0x19b406380110042 0xad40c182d685a7 0x11742b142b58c96 0xc7c320817f0662) (w 0x9041608a410d8e 0x151c15a81b5111a 0x44010864b04f6 0x31e169866d018e)))) (q (q (q (w 0x906336838b1ced 0xa7c2af82ff0bb1 0xd240228bdd06d2 0x1052022c64b0a8e) (w 0x7fc02285630306 0x160c27881b10192 0x84325827b0cda 0xe042a380c70482)) (q (w 0xda40ac4021818e 0x11632581830032 0x192c0c183690ac9 0x862cf8020818f) (w 0x54a064c4d90d59 0x28440a41538cda 0x29a443441599026 0x151c3368aca8363))) (q (q (w 0x1af215ac2d7036a 0x31cc32883350bfa 0x32a169c2ef0ce6 0x131c22280e10212) (w 0x4261b1835b0692 0xbfe07080e70789 0xcc626684d3098d 0x1fec34a86771831)) (q (w 0x93412b8331102e 0x1ebc09c80af066e 0xa8c2318d1b0956 0x1c41082f5103a) (w 0xd241418108849b 0x426575824d06c6 0xbd43d78bf11aa9 0x20845758d1b049b)))))) (q (q (q (q (q (w 0xd6e5f38815000e 0x2761ad809d00c9 0x16f440482ef0d19 0xd8440c87f5030e) (w 0x30dc40c418786a2 0xe8c20c85890b3e 0x1cc5f88187073e 0x2084009838500de)) (q (w 0x4245f38815000e 0x204c5f38815013a 0xa044af406f8022 0x30c415b81df013b) (w 0x4262d184b5010e 0xada0c3c64d0515 0x6d4032800b0256 0x2a3407082d680cb))) (q (q (w 0xaea095c06501f6 0x38414180cb0252 0xbbc01240cb888a 0x4ac18d81370286) (w 0xf141e583bf030e 0x3ea012c0b50cda 0x92065c0e10196 0x9633680cb00ca)) (q (w 0x19607080e705ad 0x26aa012c0110049 0xd840a0855d07da 0x4260d681088197) (w 0x44227802500de 0x89c1eb8944804b 0x2dfc19e83370d32 0x18644cc406f9752)))) (q (q (q (w 0x4ae0938ba48253 0x285a145c5911081 0x19344a3431b89aa 0x42e27c810a86b7) (w 0x25f21b4c6431299 0x198c58f438b828e 0x5f62d2817c8783 0xe621f8c65d1d4d)) (q (w 0x19740fd4147828e 0x30628780c083f7 0x124a064c6450191 0x197c07943998cc6) (w 0x7628a801c81e7 0x9d2201c5ab0949 0x5f406142758022 0x5f62c7844a8187))) (q (q (w 0x37fa20ac6591d41 0x19240a0442b8cc2 0x10f633086268283 0xe4a19fc597067d) (w 0x2ddc1ee43938ca2 0x5e024801687bb 0x7f2020c6630081 0x197c08a41fd978e)) (q (w 0x1be5bb806e822b 0x2172225c13d0e39 0x1136455884719c2 0x208222ec35d074d) (w 0x164446344698b3a 0xd541a88cbe88e3 0x10d40508bd306de 0x341223fc0030b12))))) (q (q (q (q (w 0x1324229869907b6 0x3bc07882f501ae 0x284234843508fe 0x151c32582690a92) (w 0x1fd446b80210fd2 0x10d452e80030516 0x3be00180a108d2 0x33443bb85bb1add)) (q (w 0x3c6177835108a2 0x10d42348ad701dd 0x11c2077c0a10006 0x3bc05080030e4e) (w 0x11fe39380ee84d3 0x16143f1853b05ad 0x28423f883b02f6 0x3bc04380030b12))) (q (q (w 0x12d2249c2690a8e 0x2614149885302ba 0x29a443482ed01b2 0x4400185890926) (w 0x3be13480ef0142 0xc077847f15f1 0x38a2077c1450142 0x16ac0b4426982ba)) (q (w 0x11fe12d89ae82d3 0xb5a249c011063d 0x7b4556449f8032 0xd341ab87a2894b) (w 0x123c34a434b8696 0x28444943578cea 0x216c077885c891f 0x12b65d181c28953)))) (q (q (q (w 0x12d62cf83650ac5 0x19ac2a3859f1229 0x284003889489df 0x1436337884c89e3) (w 0x204a278c4f11145 0x15da28ac821000e 0xd1228fc22b045e 0x30429e434589f6)) (q (w 0xcae0cb832a8183 0x14861ce83e718a1 0x2b12298c6391219 0x13343e6453b8b26) (w 0x144c623454b8886 0x3bc51788b48aa7 0x2be4001457d819a 0x3bc63b88b48b03))) (q (q (w 0xf4c383458390d2 0x1b7c22989b901ae 0x232c69087c9097a 0x1524272857d086a) (w 0x22d42c184e90b02 0xc234886901de 0x456633811481af 0x122a272c07d134d)) (q (w 0x15f6223866b0a16 0x160622184cd11f9 0x13922c1cc1d1739 0x3a407e8d0b001a) (w 0x39406f8724801b 0x50c08d44e584f6 0x161e3128c3c8237 0x262a2c7c6291b61))))))))) (q (q (q (q (q (q (q (q (w 0x112455e45cd84f6 0x1f2425e8c988bb3 0x4dc0a28143116a 0x36006889b1d0e) (w 0x12ba2f5c37f0749 0x16345e044af9cae 0x361c38580f48be3 0x187c21b84390776)) (q (w 0x51428380bc8777 0x182c11783348be7 0x93c3b880af0842 0x19d42e184a70e7a) (w 0x20a441b86950d32 0x12ac0b883f3015f 0x129e418838f105a 0x10bc3d8826107bd))) (q (q (w 0xf7e05e8535026e 0x17de6a08cfd0f61 0x15522fcc73d1625 0x185433a822f03f2) (w 0xfe464a8a89066a 0x94c5d7825d042e 0x20dc17a85990b7a 0x194419f41f99052)) (q (w 0x16661c28c4a8aab 0x7e608f81f9104d 0x1fe1b2807f074d 0x209a2fdc3e50ac1) (w 0x58441688d7071e 0x189e023883b037a 0x11c0a286d70179 0x18fc0a987a8817b)))) (q (q (q (w 0x11cc18380e701c2 0x141427d82bf068e 0x20f405e84e311d2 0x3bc41680471076) (w 0x2f64188627105e 0x11c41d8025104d 0xd1e2808c4682a7 0x2f446881530c06)) (q (w 0x384205ec1bd1062 0x180c15f8499060e 0x494023883b107a 0x4960de88d70c06) (w 0xa0c0da80b50f51 0xafc18382bb056e 0x2f441784eb0cda 0x4940b082d51076))) (q (q (w 0x1f4c08440bd907a 0x2f605e88090213 0x49608481f91011 0x235c30186490195) (w 0x151c084859f05aa 0xd52065c1251066 0x151c1c084990c52 0x7e441983650b3e)) (q (w 0x4960848809008e 0x32a0a9c6810db5 0x11c36d4125824a 0x122c22482b4857f) (w 0x7e441985130702 0x42440480bd0cda 0xfa205ec0cb024a 0x20f45778415060e))))) (q (q (q (q (w 0x25cc31b836f0a8a 0x194c48d8501028a 0x19bc05e88350b22 0x4262718e008197) (w 0x18541608a5b0c7e 0x194c2bb8571031a 0x2bbc33788350b22 0x2cc4184125817a)) (q (w 0x20d42c886030196 0x180a15ac44f017a 0x20d422785910906 0x49215ac2b5017a) (w 0xad41b78415060e 0x2f441a85910c06 0xafc04f4125889e 0x49441e83270a26))) (q (q (w 0x20d42c886030196 0xf7a065c44f017a 0xb5441d82f51522 0x20d43f8882d02c2) (w 0xb5436b883b0ce6 0x496358882d02c2 0x20c215acaef179d 0x20ec41782b5024a)) (q (w 0x496416816105aa 0x49215ac4eb1b65 0x20ea092c0cb017a 0x20b40b082d5075e) (w 0x14aa15fc8310196 0x1be26182f500de 0x5c41f982f5015d 0x5c628c80af8956)))) (q (q (q (w 0x17dc4ac834f1241 0x202468580e10f52 0x38843e6883303f2 0x20ec15f8125107a) (w 0x32c416816105aa 0x146405e8b47015e 0x58416a883b057e 0x145a057c0cb105a)) (q (w 0x1f4c4048afd01ce 0x32c41680af088a 0x138c0b885f6824b 0x10cc41a865308ea) (w 0x110416a883b105e 0x2d1c065882d015e 0x2ac1cf4171817a 0x169a055ce2106c6))) (q (q (w 0x2a540de839f06c2 0x2ac3d48125171a 0x1f4c0b8836f043a 0x2bc2218445017a) (w 0x2ae15f80cb105a 0x12fc29183d70d21 0x2f67088e00815f 0x15d2055c0ab104d)) (q (w 0x32e219861b187e 0xd62092c30d0dcd 0x2b3c24a81718062 0xf7439b87531646) (w 0x2c5c293852b1842 0xebc41341f98152 0x11e023883b1062 0xafe20d84e90a45)))))) (q (q (q (q (q (w 0xd62160c13d00dd 0x16542c1434f8ea6 0x1ec46a0882686ab 0xf7e283804687bb) (w 0x235c57980851711 0x17da042c0470b12 0xf7c17a8085094e 0x3bc4168519104e)) (q (w 0xb5441d8047105e 0xb546a0883a810b 0x20f441380850f62 0xf742178046810b) (w 0x9ae1e3826a85ab 0x162446b807f15e5 0x13fc0a5838f0f52 0x20b4023883d0bb2))) (q (q (w 0x11c0a2808502c2 0x17ca03fc82705aa 0x11c03f883b0daa 0xbd41c94047907a) (w 0x209408f882700ff 0x1002023c0470156 0xfe46c34085824e 0x261446d86bb05ee)) (q (w 0x116430b843707a6 0x148c32880d913ba 0x31dc42e40ab897a 0x63c256411f913e) (w 0x2a1452a8c148297 0x133c26b8c1482c3 0x13e42818c1485ab 0x65c0948c28871f)))) (q (q (q (w 0xc0c00f4393861e 0x65c21543c7824e 0x18a4318886687bb 0xfe6003848e87bf) (w 0x353a0cfc19f14b5 0x110c1fa442b84f6 0x226a1fac46508c6 0xb5a222c8a901ae)) (q (w 0x12ac2ab44739542 0x1a3c63f84628917 0x8ac0ce448f8956 0x9bc32b88ed0566) (w 0x199c28483aa833b 0x129e26989328757 0x2c16b44ad81d2 0x14aa25fcc851b8a))) (q (q (w 0x4b416b44f987ee 0x4b60058cfb151a 0x1426031805b073d 0x228a28bc2fb039d) (w 0x22722abc6550ca6 0xada2bbc8ab01de 0x214532405b80b6 0x3bc44a40858cde)) (q (w 0x61c02345839146 0xf1601b83c4830f 0x172a260c4c1113d 0xfe445045cb8cde) (w 0x17de30c8c728be7 0x123a301c0a1113d 0x59458a882b019a 0x189e2fb828e891f))))) (q (q (q (q (w 0x4ae280812b0a6d 0x2c1a245c48b0fd9 0x26d231ac27105be 0x301c4a246798b7a) (w 0x1be1ab806e8cf7 0x10233ec5bd1759 0x14c00b4041844a 0x27844e18291002f)) (q (w 0x1a16137830f0cba 0x9bc1588017055d 0x270c0c689f2802f 0x180e30188908563) (w 0x1a1e187830d0f31 0x7c01183cf06e9 0xf3e26b84d50032 0x140a583990069))) (q (q (w 0x198c0b2826f0546 0x52e1be8ab0806b 0x16f434684f50cf1 0x198e54c8aba89eb) (w 0x12ec2de802b16dd 0x19e65578c4e8057 0x10a42118b8d0209 0xe1454c83a2820b)) (q (w 0x6600c8b94870b 0x2034347c2f51041 0x1a6e17a885c8d27 0x2dc05882130119) (w 0x8c00f849e811b 0x216c050885c8163 0x6600f8018816f 0x84e26884d90161)))) (q (q (q (w 0x1832214c4290161 0xa3a24fc86f07a6 0x9bc0f288f50232 0x114434c41e585ea) (w 0x11ba228c68d051e 0x11be303860d07aa 0x11462de85b308a1 0x13660588b8d0bd5)) (q (w 0x5ae2e0816b1975 0x4922bcc1970af1 0x10bc12641258612 0x15b61b1856c8b67) (w 0x1192135c66704d5 0x1a0c26886450442 0xdae1b584608443 0x208c6bf85131045))) (q (q (w 0x384c2e487688b83 0x33c06a8be50dc6 0x261434c86170cea 0x9bc17d8d9d0d2a) (w 0x2c4402345c9857e 0x1a0e07788128bd7 0x311a346c37b1af9 0x104e73180790826)) (q (w 0x502279c35709e5 0x151c69a414186c2 0x16ec2de88190c92 0x1a7e34586928d3b) (w 0x2632351c0ef1029 0x38041db848300c6 0x1aae0a18c92876f 0x11a288c511098d))))))) (q (q (q (q (q (q (w 0x1894572427f84fe 0x17945c3860a8d67 0x232c00388968d6f 0x236c2b789b68d7f) (w 0x16443c2456f9b46 0x5ce0b980468d8b 0x11a14cc299008d 0xa84023429d853a)) (q (w 0xa6e14d80468543 0x11a074c0e9008d 0xa5c023429f853e 0x3b614380ec852f) (w 0x11a06fc0df008d 0x191c02340e581ca 0x193632680468c8f 0x11a325c64b008d))) (q (q (w 0x9ec023417982f2 0x9f613e804684f7 0x11a0bdc17b008d 0x60c023417f82fe) (w 0xc0618080468307 0x11a363c905008d 0x219c02346c993ea 0x1b8e57180468dbb)) (q (w 0x11a373ca71008d 0x282c02346ed8f5a 0x1bc652380468ddf 0x11a37bc9ad008d) (w 0x2a8c02346f9953e 0x1bfe57f80468df7 0x11a380cbcd008d 0x1d9c02347099a96)))) (q (q (q (w 0x1c3656a80468e17 0x11a387ccc1008d 0x371402345858b0a 0x1c666e180468e23) (w 0x11a38dc2871b2d 0xfac02342398472 0x7de14381f687d7 0x11a0a6c14d008d)) (q (w 0xecc023471d956a 0x47608e80468767 0x13238fc2871375 0x3ac023404d850e) (w 0x153e2a7804681d7 0x11a392c2870fb9 0xa1c0b4435b86b6 0x31e063804682d3))) (q (q (w 0x79a022c045008d 0x8402341e7850e 0x16062c080468043 0x11a2e6c5cd008d) (w 0x161c023400d801a 0x163e2c780468b0f 0x11a272c4e5008d 0x12fc023442b8856)) (q (w 0x15362a68046897f 0x11a1efc3df008d 0xac02344ad895a 0x11e14381408057) (w 0xa4a0a0c5470969 0x1f42143c0db0e26 0x54c3674293819a 0x17220a9c6650da6))))) (q (q (q (q (w 0x1426186950b62 0x2ea25ac2fb0546 0x190205dc5a3035a 0x10a22e4c68904fa) (w 0x298413544298846 0x9ae27f853d0852 0xdae220864906d5 0xa9214ac60f0529)) (q (w 0x99e2de85c504ce 0x18ec07387250ac9 0x3a72152c46108c6 0x4f43b28cff1d56) (w 0xd2e008834a8c1f 0xefa320c3831961 0x190471080e10022 0x129c22089210c46))) (q (q (w 0x1224554801e894f 0xf1c16b401f8706 0x38471084a70882 0x118400f83488c83) (w 0x38400886410c46 0x7e25384411c42 0x118c1b180110691 0x7c2328623078e)) (q (w 0x8a1a4c4a70882 0x188c1818349024e 0x1104253801f08ca 0x13342448022803f) (w 0xf12011c01f09a6 0xc0e22f839f1bb6 0xc0c233836308e5 0x10a420084fd0366)))) (q (q (q (w 0x133422080110162 0x7e011801f09a6 0x8e26784d70801 0x2f244c18c0b03a1) (w 0x162c0b583c901e6 0x138c447885b01e7 0x10a41e885371492 0x2b6c43688970162)) (q (w 0x5ae2b48a97028a 0x1eec42d8261120d 0x51429b8cfd0832 0x18120d9c569152e) (w 0x3cc2df85f107a6 0x225c05f888f10b6 0x162c2b48a9710da 0x5ac27d81b281e7))) (q (q (w 0x2a7444d80f30636 0x14846dd85a681e7 0xc6c21188fb06de 0x15a454b86590366) (w 0x224c07984e30b16 0x12ac047853682d7 0x5ac44d85bd0922 0x224c2c580f309c6)) (q (w 0x23e2b48a97028a 0x3ce157861d1869 0x214a0b5c46d0551 0x226c45a88a91c2e) (w 0x216c70b82a88367 0x211400f884683a3 0x21220e8c1d10607 0x1fbc44f88910b96)))))) (q (q (q (q (q (w 0x26ca0e8c1b303a2 0x302c303860b14be 0xfbc28a800d139e 0x2ea18dc1d102d6) (w 0x231c33686af0c7a 0x297c1eb878f0eda 0xc6c60586070c16 0x5ac42983ef0d62)) (q (w 0x74c57c40bb83a2 0x214c05d846908e2 0x2ee35881d102d6 0x111206bc0a101ad) (w 0x214c3378e111236 0x5ae2278445116a 0x2dc42f85010179 0x2ec227816b107e))) (q (q (w 0xc54113822b045e 0xc1c11181e30622 0x134c2668b588177 0x7461ef8e0082d7) (w 0xa720e9c1490e31 0x3020f1c6230c66 0x10f449840c189fe 0x88e30f84390566)) (q (w 0x3ce0cb866101e5 0x3cc18381510431 0x11641ed83ba82a3 0x65c4e1422788aa) (w 0xa6c31f8b3e8637 0x1d7a1a4c0e90c92 0x3c46c84363824a 0x3c625d89ed05de)))) (q (q (q (w 0x2702111c61b0445 0xf1632b822d045e 0x1a6433b85bd02dd 0x1ef21e3c6951b3a) (w 0x5140a1889f0336 0xb7442e80e901f6 0x1bec08b43498692 0x3a41a4881502f6)) (q (w 0xd2613f829a822f 0x1544075869b1151 0x317444f40eb8b0a 0x138c08f43d391f2) (w 0x50c04986970266 0x1a042ce83d30f7a 0x1cc08b888f0c96 0xf4e34d88a90a9a))) (q (q (w 0x228c0ae818d1565 0x211c38e86c9056e 0xc1c1e988ab061e 0x2a1e9c2dd0c96) (w 0xf4c19d83db826e 0x1cc07e43d38a9a 0xa6c0c1827f0f42 0xb7432583d3052e)) (q (w 0x3ac40a418384ba 0x25c422640eb8306 0x1ef444f89530126 0x4dc09c813d060e) (w 0x7820c1c33d066a 0x15340c182450b4a 0x16142a8817b01d6 0x98469087bc8307))))) (q (q (q (q (w 0x265407b43d38306 0x1544075818307a6 0x3ac59441838b0a 0x264a075c183102a) (w 0x326c2a64183826e 0x1ef20c1c0eb0306 0x3ae07581830272 0x21720c1c13b1931)) (q (w 0xbb442e40eb81d6 0xdfc17f80fc87a7 0x277c10e8361073e 0x13a403743df8022) (w 0x205440b86930a4e 0x87407480fc80df 0x3f21f7c9df0022 0x277c008821d08b6))) (q (q (w 0x26140f5833c8847 0xbb459c80ff026e 0x9e442941eb819a 0x21a213cc985051e) (w 0x33415e827905f6 0x173c0f5863f0c62 0x35240f385bb0ba6 0xe3428483ef0846)) (q (w 0xe7c2cf83df0032 0xd843248265074e 0x110c31d863f0c62 0x277c008821d0882) (w 0x7ac08284de83d7 0x9e64ef84430022 0xa3c43f861d1709 0x22c417d838d8dfa)))) (q (q (q (w 0xb221efc817115e 0x130c51242c98496 0x155c1ef83ef85f6 0x10e62588bd68847) (w 0x231c1c682ed10d1 0x155c21188cb1042 0x3342c4859f0096 0x38846a48047069a)) (q (w 0x414220804904f2 0x277c221801103d6 0xf942028018808f 0x19242d289110746) (w 0x874221863b06c2 0x9e60f589df0022 0x84c1f282a50191 0x110c31b86490032))) (q (q (w 0x97c444885c8033 0x130440a87bd0276 0x642128441000e 0x7ac0828361008e) (w 0x9e44ef84430022 0x45c00384de8033 0x7ac08280190e12 0x277c00884430882)) (q (w 0x20541e9838c8033 0x10c45f4800709e2 0x155c20c83e316ca 0xfbc0c187c8808f) (w 0x4141ef88b4820b 0x11c1cf837f0426 0x11e2ab804b0956 0x152c2698b8d02bd)))))))) (q (q (q (q (q (q (q (w 0xb5c03987cd06c2 0x192400c818513be 0x45e2128b52820b 0x1861cf80611905) (w 0x137c24e84a1025d 0x45c109814300c2 0x1cc0668049008e 0x1862cf8d3c808f)) (q (w 0xe7c109849d09bd 0x1cc1c1868d0906 0x45c1458046822f 0x3fc05681de808f) (w 0x2fa41f180630862 0x169406182650746 0x18459f86e7008e 0xb5c082811700e6))) (q (q (w 0x1f34324818513be 0x130200cc3610032 0x11dc2b0404789aa 0x2be05781fc80c3) (w 0x177c1b88a5708e9 0x1bc41040c389d2 0x205c406813d101e 0x1be28c88210986)) (q (w 0x145208bc26d129d 0x254046412f81ae 0xbfc0a480e700d6 0x3ec21383bd0f9e) (w 0x3504406406b8292 0x1ebc00f8815025e 0x33f4126406b80d6 0x1ac40683310a0e)))) (q (q (q (w 0x23600f8815025e 0x1a742718a9d1035 0x208c36b81cf0a6a 0x1a7c1988007011a) (w 0x7c40a812f00d6 0x2054097880d0b66 0x11b4037406b803e 0x2360358817000e)) (q (w 0x144204ac3c50d79 0x23d42e040e78a16 0x205c261868b0d26 0x1ae046881500d6) (w 0x14ac16083f71b65 0x4be26186950cea 0x1ac41080bf05b5 0x2baa0afc08d102a))) (q (q (w 0x57c30480e7124e 0x1104035882116ae 0x1812035c08d102a 0x22c13d408d9646) (w 0xc3c02b8bc31bea 0x8ac30c83070076 0x296c360819f031a 0x20742c883c91792)) (q (w 0x22e2ee86590d62 0x203202bc0571be9 0x2a7406b88150116 0x204a073c06b1026) (w 0x57e406806b18ee 0x1b5433384ff0559 0x1ac3e781590c86 0x1ebc27f8cfc830b))))) (q (q (q (q (w 0x67e410880d1a82 0x205c0738823030a 0x57c40b86a302be 0x26c2073c06b1026) (w 0x31dc40b415f8406 0x3bc0378816830b 0x204c037c81502b2 0x204a0f5c06b039f)) (q (w 0x616406806b030a 0x1e2c0db835d0109 0x10a433c8663073a 0x167c2a387cf14c2) (w 0x6da042c3810cd6 0x6e335801b14ca 0x102401c85fb0861 0xd9462783a30452))) (q (q (w 0xe141f086628073 0x151c00d80390f16 0xe04731866b0b3e 0x2140c2401b810a) (w 0xe6073881b03d6 0x6e00d83810af9 0x105418383e90075 0x39e2ee86590d62)) (q (w 0x196435b8dd30529 0x3640ba41858bba 0x2f605e880a836f 0xec0f5c66f07d1) (w 0xc1c271803b901a 0x196435885dd1a56 0x33468d87ae83fb 0x206c0fe8038849b)))) (q (q (q (w 0xdbc07341fd8036 0x1ab431686370902 0x1d6c631829481cf 0x99639686bd082a) (w 0x15ac0c5832d07ee 0x39c2dd8ca70c0a 0x11b4271881d1cae 0x39e2ee82dd0cb2)) (q (w 0x99632c8bfd04c9 0x19645c382250529 0xe4073880c844b 0x2084321801b1036) (w 0x7ec05e40e783fa 0x994183803a817b 0x1ac423684e3103a 0x2f201dc5dd0cb2))) (q (q (w 0x185420186bd060e 0xfec1fb85710c0a 0x1964271803b0752 0x3a3c2dc403b8bba) (w 0x5c422a40bd87ee 0x13143a9861b08a6 0x177432c851b184e 0x29244ca880c82e3)) (q (w 0x241c20c8171102e 0x203c40e85c7040e 0x204c2ee80bd08da 0x62c40640bd80d6) (w 0x2ec35e40bd817a 0xf5c3c78171092e 0x61411283f7194e 0x20742ee80bd0076)))))) (q (q (q (q (q (w 0x1ac409846d101e 0xe42a480e70cb2 0xa2c0fe801b1036 0x2b1c19d403b8036) (w 0x2fc440b813f120e 0x106411484290f5e 0x173c0f38044817b 0x1140cf86da808b)) (q (w 0x18ec1bd84011a66 0x18a43e780bd06ca 0x199c4068637088e 0x6c40d803b1046) (w 0x2f466d803909c6 0x199c01c84e306ca 0x111c31b880d1046 0x6e00d881b0076))) (q (q (w 0x112400d89270699 0x256c01c84e30f9e 0x204c037803b1046 0x1ac341401b80d6) (w 0x270402988ec8073 0x36417681748077 0x2074036880a808b 0x284c2768b35101e)) (q (w 0xedc09e806b1026 0x284c27184830702 0x204c26e813d02b2 0x14e28c801b00d6) (w 0x31c2b280d904d1 0x136c3c583ed07ce 0xeac4938e030c76 0x190c0ac88131c02)))) (q (q (q (w 0x138c035801b09ba 0x204c02988231426 0x14e09e806b0a32 0x1b420f824d0929) (w 0x14ac02983f71016 0x203c40e813d1426 0x1ac409801b0956 0xe440b4053901a)) (q (w 0x2a4400d403980a6 0x208c0a2826a80db 0x2054029881700da 0x1b634988210072) (w 0x6c1db852d0259 0x20540298817010a 0x4d425f406f8072 0x1bc405806d0a66))) (q (q (w 0x6c03588130d26 0x131a036c053102e 0x6c26b84cf0912 0xe440a8053102e) (w 0x33414f401b80da 0x311c2d38c508073 0xdec1de801b00d6 0x1b600d87f480a7)) (q (w 0x1be035846d039d 0xd441b78779138d 0x169c32983a71ab6 0x206403588131036) (w 0x20c03684190036 0x1ebc63b84e3188e 0x12f409e852b083e 0x1bc40a806b1026))))) (q (q (q (q (w 0x17741fd84ae810b 0x22c2eb80a31312 0x6c40c881d0a86 0x1944036806f102a) (w 0x1b41a3881a80db 0x1bc40a8085102e 0x25cc01181468117 0x1f3c04581390f5e)) (q (w 0x21440b806f102a 0x6c40c833f1042 0x22e328881d101e 0x2064410868f1321) (w 0x1024029401b8036 0x14d2029c06f102a 0x42c0298429079e 0x13fc00d83790daa))) (q (q (w 0x21440b808b1046 0xffa00dc06f102a 0x1b440d405389fe 0x10a43d78a610272) (w 0x20840298823085e 0x12ac03588130992 0x205404288170036 0x311c40d408b80de)) (q (w 0x208c29b813700da 0x204c264882100a6 0x205c00d84ab00d6 0x22c0378815010a) (w 0x205c03788150a02 0x133c1e7401b810a 0x6e00d880c80d7 0x1aa2036c40914e5)))) (q (q (q (w 0x1be340897b03ee 0x21618a865d0129 0x3a6c72b83111bc5 0x279c2ee8d2b153a) (w 0xa54470408b8ce6 0xbbc22840958bba 0x31e1d9801a817b 0x22aa073c4bd1089)) (q (w 0x211a096c89d0142 0x566424884501de 0x5c63dd80a10f79 0x61634086d50d49) (w 0x62e50a8c170da5 0x1cd20cfc1e10035 0x3443748b810312 0x5ee0bd801a839f))) (q (q (w 0x78606f827f0539 0x3f20f3c0df0691 0xa0fbc0e500fa 0x6444841fb8b3a) (w 0x1c6038801a83fb 0x212a103cb010d49 0xbec17842258032 0x7760ee801a8453)) (q (w 0x2702126cd6b05ad 0x88420040418082 0x8861c184411a7e 0x100a132c0bb0e41) (w 0x4f43d3426987ae 0x1ef407787ba84d7 0xd2c077854c84f3 0xa8c07280df0e16))))))) (q (w 0xb2a13fc3db0fa2 0x39407b8077027a 0x304a145c27f026e 0x326c135429584fe) (w 0x4e43df829501be 0x9ae09e828b04fe 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,6980034645),(2,1491011),(3,16980287575),(4,17614035657403322253988199937570127876),(5,1310855),(6,16912449588),(7,7181353014),(8,163),(10,127008694263955),(11,35666484901452295575085077),(12,1876181),(13,1376296),(14,1148536116372553888),(15,15101255893),(16,127008962437172),(17,9335065932723656384674),(18,1040448624192888897),(19,1148544910854865062),(21,44734867480189599946022964),(22,14905446628856175190060),(26,32040371597466399528099881),(28,9002857882567747993621),(29,531458844581601287),(31,139649050722388),(32,1315888263386586928308278557191955302624665640),(33,2555875795948277500941155002843158),(34,50583239663669),(35,1139532216122646624),(36,67),(38,9372085527150213128245),(41,1148557008301686999),(43,262464748901864310168371920935),(44,454899300183744553),(45,104465886683271),(48,70126147029229946415054908),(50,14295408774),(53,1139534415615606849),(54,9076843046387410673871),(55,5192928284428498160185022963236917),(56,9195020328),(58,8560329707622524969126),(60,1144045712361316558),(63,69827377504311),(66,572024226576769071),(68,127008023134343),(69,2576175540340806345716204707528769),(70,1010192321501883865282869149762),(71,68917073707699979160289333),(72,391858251249393671),(74,572014334193418278),(77,88515048620085),(78,860288146155643045),(79,9445881505704490549431),(80,16979255381),(81,35667149065325183559393312),(82,1107986125593821247),(83,35667148993257142550298631),(84,35737819275296),(85,314468810091798112895806922805),(87,172884214058017033564603082934562710855734),(88,14631420108),(89,122602056753217),(90,1745029),(91,139102583947328),(93,572025328839942191),(94,4612154448319676424245),(95,1761487),(96,9445881507353758130336),(97,4353900032388059816015),(99,1031427681042202664),(100,9335178530960543686844),(101,609133602644027140802219761702),(107,8322211925),(110,572010484829118496),(111,10000425012),(113,571992890830880815),(114,10000310324),(115,954863183070994486),(116,14295408692),(117,125908443381812),(118,954845044417790005),(119,15100207189),(120,70126146709437536547643445),(121,3837386676580274069545),(122,84024698282161779601981458),(128,68726725247027),(129,1613957),(130,15369773269),(131,68723839148049),(132,118211594346591),(133,140204712927451),(134,14647097636781151133702),(135,9408979014756534509774),(136,118209782268051),(137,77380587633871626778149073),(138,144296839149656702550584573363150118862852),(139,140200484724787),(141,9933299847),(142,10737942580),(143,1008923970584100949),(144,257522056647699677509469937670),(145,127557309071495),(146,14352044306644888641580),(147,135255031505111),(148,572024777003687974),(149,74357239932042989802758277),(150,1144053407936053374),(151,4612122903879489126432),(154,46733271162933),(160,1099005318040682629),(163,123709823836305),(165,140203236384913),(166,666601471106318388),(167,32038969464754120205443078),(168,633902377325937933076073472041),(169,9408911461311812714686),(170,50583239294995),(171,1153045209396535389),(172,963886880704430134),(173,4686035998007666155573),(175,270246217769164845),(176,77380587521265141942583382),(180,68727664894005),(181,1013431426489106496),(182,108307600121909),(183,262473513614020486333089488900),(184,1139528367697166352),(185,95119098552372),(186,414377898989232148),(188,92919806599220),(189,125905154768936),(190,463926289976598566),(191,125905692565556),(193,6510313489),(194,9408979022453854183644),(195,1108002618603749428),(196,8389361709),(197,631424986976139913159822000214),(200,17614218290707897049534109230584750124),(205,436884902009708561),(206,17614360195764928077464281604348329988),(207,1044931881580167208),(208,968374536339710062),(209,77078356151939224693342370),(216,138544169877557),(217,9297717512285738139702),(219,50583239622709),(220,1035923583082487942),(221,1035927981531652230),(223,1148557008503054549),(224,1148555359436914863),(229,563006585048571945),(230,98411995471925),(231,2535563671553217398503552250331140),(232,999917327058370612),(233,123704789999668),(238,1044926384022028328),(240,134151425646644),(241,135800693096500),(242,572025876515315765),(243,134153036259380),(244,105014165512245),(245,549710364216100099993358893159),(247,8191322730618191741062),(248,53330676514857),(249,3837138962656239099909),(250,1153045213960839328),(251,1089588),(252,170158797759894530408221780229803448131616),(253,5839167529),(254,125909114552404),(255,102266259734690),(259,633901773896676366566597238994),(261,2150098843603716459575852614696964),(262,563003285440143392),(265,139103053717710),(267,563010433339228201),(268,4058752127206894788649),(270,116009349562505),(272,9335052418626105172130),(273,19608222563467932033285623397015142404),(274,117110202990646),(275,1416257951496762858236700938436683053010354196),(276,68726725287989),(280,15435898944),(281,1035927981732978822),(284,135252212572212),(287,807172572984498698003656917070),(288,8560329705974398378119),(289,824228557777330270),(292,123709823770769),(294,127008022511748),(297,486445939729899561),(305,74355690085702754573393952),(306,4686031508154148978735),(307,309517956960900548364993863684),(308,37480722248666069948809260),(309,100609676443681),(313,53332421566496),(314,1153061707238965408),(315,468430992672481327),(316,1013427578130792464),(317,12282388532),(318,12550823988),(322,262470492037476332793661677600),(323,46733271146501),(324,572010483352567863),(329,1843221),(331,103365100077108),(332,1098981675118133300),(333,1098981675118002228),(335,9002857882567748780084),(336,135252682399796),(339,46733808115765),(340,139102582898752),(342,633902378470275654318923940002),(344,4706091023448653364388929567383605),(346,572025878663061569),(347,12752183462),(351,53332488675407),(353,15301681216),(354,436895896656183316),(355,1008875592206434356),(356,468430991464456233),(358,9076694405056833142919),(359,2150098845719521151874586942537734),(360,16912310364),(361,572025876515373109),(362,9335065932723589333078),(363,9798992004),(364,116556621840445),(371,68723436593188),(380,562979093835259945),(384,139100905906228),(385,1013409977488539702),(386,68726725288027),(393,563009333559468052),(395,4685909879623900274705),(396,38387748699819012279222310),(397,4685936901221664596009),(398,105015642783906),(399,1148522920622260386),(400,17047404663),(401,4686022498752313917487),(405,4685941425712683999273),(409,14647106643980540108804),(412,35738288988192),(417,14905446628855638245408),(418,1153045214363558048),(419,15503990999),(422,950348591616016516),(423,1787984032748314628),(426,67103315660577396190797865),(427,68725852823612),(428,1459221259950268420),(429,117110606028852),(431,105016045478050),(433,2150183025642303247206571399487492),(435,572024230267854903),(436,1139538264443338957),(437,8449599697538193727694),(438,125359158239381),(442,9335034403677772824780),(443,1468220762757849094),(444,1148557009174143191),(452,3099395315891592929286),(453,123708951216273),(455,9408852910117939150934),(456,68725181480980),(457,4685968447310448222249),(459,38387748699819012279484454),(460,391843407506776071),(461,262474118076966323544475885574),(464,436884902143926289),(470,1576329145255452749),(471,8389402689),(472,125909182636167),(474,37782953658532082238308398),(476,16846086342),(477,172883050658922936315089959724831226650668),(479,923326993851793540),(480,51682885427219),(481,53332018733109),(483,20771337597356400662571190830609244164),(485,986377388634980484),(486,69825498570814),(492,1008928926104912016),(494,4058752127205888040982),(501,125906363392052),(503,68725986730004),(504,69825297080375),(506,9003002017000096694336),(508,139103522553943),(510,486445940870553617),(512,981902929958592674),(513,37480722248663321169739820),(515,135255031472307),(517,81922005327925),(518,59380607868976),(521,139653480751319),(523,1071978770998018193),(532,15101280465),(533,117110270623796),(540,262472608211071987804788867116),(541,1148557008301646014),(542,3837386691972967055367),(543,76775866388575340004491462),(546,138552828133500),(549,314468810091798109047516307497),(555,1144040764491153513),(558,1044961021591658632),(565,9445872501804441968788),(567,2190757759855823119718147621781548),(573,1148557008704381135),(574,1139528367697477686),(575,35738288988177),(577,14899929286),(580,15101255887),(581,64379912048927321551708201),(583,527400239652400104080677445673),(585,140200551833772),(586,52232909922324),(588,15503909074),(589,117654724190272),(591,32644834507268216423055401),(593,69827377766465),(594,16912982191),(596,123709421158464),(598,123709353992244),(601,21104030009140724628202379155176013868),(602,4612122915423690072104),(607,1310772),(608,139103255052384),(613,572025879132758064),(620,8560302679977849061511),(624,122105418783585388640698400),(626,9076694401207132921908),(631,127008962699430),(632,139103657705574),(633,105785658358789363949223996),(634,7858979576871576707132),(636,436901396831920160),(646,1112515566226948150),(651,69827377856565),(654,38387453493360987906490416),(655,4353900032386247680047),(658,572013783833567273),(663,1135037413594800300),(664,17114816695),(669,572016533216559145),(671,562985691710398512),(672,4362510353),(674,9408965503957450809504),(678,963852242866847796),(679,117110606282804),(681,17114652887),(682,572025879267156034),(683,15436791927),(684,9371959419221404950654),(685,16040779983),(688,1062977070777794724),(691,9371513496330056687701),(694,70126184003809825900249221),(695,38387195238944507204976679),(699,1144038014773264510),(700,463906499438387236),(704,123709756710964),(705,1035951623716372582),(707,137999716352052),(711,116009483796532),(716,1044962121102794887),(724,35665710034617308832768041),(727,562985691710398505),(730,2393537278867217863065048172249092),(731,562985691240636452),(732,57180980633648),(740,77078097897519442973646900),(741,1139528917520408738),(742,118209782267956),(744,68010009948727726712479785),(746,292763115857379348),(748,140202833797267),(757,1098981675117879348),(760,59380540940356),(761,139103523487844),(762,139654017630414),(763,563009331411722291),(764,262470492258846274375257702404),(769,1139533865390080096),(772,1139531666433941652),(775,21103644608691097889752363336064270377),(777,69825297104947),(787,4612172442925298786324),(794,454899300452180009),(803,16980549684),(805,16443547700),(806,16443416628),(807,454899300049502253),(817,9076843046387410665607),(829,20771337592412197324946041076980236332),(830,563007134804705348),(831,1148522370866495654),(834,38386567995586860485615652),(835,2251609940124150302693580440264748),(845,117656133484605),(848,1008859098793828405),(853,9933299845),(857,1130533264211607716),(858,70126220505421030774784055),(863,68176902283348),(865,81917978779698),(866,824228557710147671),(867,9408979012007419551796),(868,1098981675453677620),(872,113260906021007),(878,1108019661033865268),(879,53332018872340),(880,1769950938648330244),(881,17114259508),(882,414377898519330836),(884,1823994134176776196),(885,77078245480481431733387424),(886,1153060604707446836),(887,1098976177224319028),(888,9298257996473999458356),(889,3318025),(890,3350793),(891,1139514621251829812),(892,124807187562548),(893,124805576818740),(895,8117526748222268145716),(896,134698496589876),(898,17114521813),(899,32040223973969267557703684),(901,81922609545268),(902,1099003665350557748),(903,1031424930988851252),(904,10738622516),(906,633902378359595182180152098990),(907,69273527959604),(909,116558232870965),(911,105016045436981),(912,572024230804701231),(918,1769972931565568044),(920,1783483730447679532),(921,140200551743650),(922,1819512527466643500),(923,1842030525603495980),(929,495453140125351953),(930,68726725189692),(935,631419546256333135290557579426),(936,468430991934283783),(938,3318085),(939,32989308690452),(944,3318087),(948,14610298737421724516418),(951,16616688747296235092697038377055305734),(954,3318097),(958,15503646892),(959,3318111),(960,563007134804705316),(961,53332622712849),(972,311994441502579288907440308268),(973,80273342496832),(979,1008886589873487968),(988,74355689707397636625268756),(995,35737685008416),(1000,1843348),(1007,4612176960270029594628),(1014,66498778860209895488528425),(1023,140204712927415),(1039,468412297619251205),(1052,47832917008403),(1064,454896551404675113),(1081,3837377668281373466665),(1083,9335065928322052685958),(1085,571992889958408224),(1087,2150098844208105591415721020260358),(1090,125359358812256),(1092,35737685065760),(1130,126456051867702),(1132,563009333223923780),(1134,6912925781),(1137,1819512527936528430),(1146,69827377725500),(1147,114905475432480),(1148,1843336),(1151,311992929939422362203222278210),(1152,9408979022453115945148),(1155,60480052396080),(1156,9127592000),(1157,17114259622),(1158,17114259634),(1164,30240126828564),(1165,135255031472338),(1167,53332018757652),(1168,1099002018432434381),(1170,15436906601),(1171,14899929223),(1174,69827377872958),(1176,3173137230899041058820),(1178,105014165512240),(1181,17114521798),(1183,1143996227424780340),(1185,69825901232176),(1188,968383332164452484),(1189,135252212596799),(1191,140200484724914),(1195,1187861),(1197,17114521810),(1198,127557107761288),(1200,118211594346631),(1201,572010483352526896),(1202,79792683055667943508590596),(1206,56631627399206),(1209,15101255878),(1210,292763115857453076),(1211,14161469606),(1215,1148557008301629628),(1216,140754602959056),(1218,32989040254996),(1220,69825901404230),(1221,118209782366374),(1223,69827377766453),(1225,10738630801),(1227,1310865),(1228,571992890495352870),(1229,35738154696721),(1230,53330676531217),(1236,463926290647785513),(1240,32989040255012),(1249,571992890495377446),(1250,262463237818372264576912883718),(1252,9003056068993060438149),(1256,454892702644117542),(1257,69827377872990),(1258,572010484829167686),(1261,7181180969),(1262,53332018872373),(1266,562985691106377760),(1267,68727664549933),(1271,463901001410486280),(1272,68726725238869),(1277,67623992074260),(1278,35667370430758767011749926),(1280,1004420926618452022),(1281,68725651431484),(1282,563000536661000252),(1283,3763487110841554223108),(1284,454899300049428518),(1286,572008833883758630),(1287,127008694263970),(1289,53332622876704),(1295,68727664844892),(1296,1148555359906676919),(1298,563000534983155732),(1299,127008962683044),(1302,1040423327438913576),(1303,53332153114644),(1304,7674566190327676371077),(1306,81917978796085),(1308,16510574807),(1316,1013430876867526816),(1321,68725315903508),(1328,127008694296791),(1332,8389304373),(1334,127557308047429),(1335,17181712591),(1340,1148518522240204962),(1341,1823994136525709318),(1342,11208491143),(1344,138001461469350),(1347,1153045214095081632),(1348,68727664844860),(1349,4990044759106894469259077324824638),(1350,1310853),(1353,114362497957957),(1355,1035944471051493460),(1357,495453137709432877),(1360,15101255815),(1365,140202833797318),(1374,140202833797330),(1375,12282282047),(1377,68725584339004),(1382,468396903785209861),(1390,1135007166018068534),(1391,1135033556780195901),(1398,17282012711237326575327518455906025508),(1402,139653278580841),(1403,125356540239926),(1405,125358553505876),(1409,9408979013657022865618),(1410,31435797989182994966487072),(1411,454896551270432809),(1413,563005482785480745),(1418,4612172464368527310884),(1419,53332018831392),(1421,2150190453584585897409895756611588),(1422,9445881522749001416894),(1424,572022030372397118),(1427,463926292258414633),(1428,35738154770464),(1433,53332421550148),(1435,572010485097603104),(1447,35667149065325183895003177),(1451,139102516822221),(1461,16913301571),(1462,69827377799228),(1464,38085074315869460290191404),(1467,8389484636),(1469,55528894382085),(1470,14430101702),(1471,68725651284027),(1473,9408965508355497582782),(1481,127008492937426),(1493,1031441426817859781),(1495,563007134804615245),(1496,122609975935040),(1500,35667149065323536439697440),(1502,860252403705200678),(1503,4686004449718382747689),(1505,968378385771675814),(1508,69825297129531),(1509,53330676457513),(1512,4353900032388327727111),(1519,105009870544949),(1523,15503909077),(1529,3837386693623241170985),(1532,14429184071),(1535,8264789916149141192736),(1538,14942159966418610733060),(1540,1008923424519667808),(1543,14905446628855839596585),(1548,38085074311363111413989420),(1549,8264807930547650601001),(1551,1044962121573073032),(1552,68723839180832),(1553,68725987065888),(1554,122408425186410819356295234),(1558,1004420928631717972),(1559,70126220825214540153864254),(1561,122609976574016),(1562,3837386691973973729321),(1563,563007134804607024),(1564,4353895502397200211990),(1571,15503966423),(1572,135254360342735),(1574,454893802491289620),(1575,127557309087877),(1577,3837386668332997222436),(1580,1040453574143000708),(1582,76473782561597640269111313),(1584,100059652210741),(1587,463906499438460975),(1591,140202431144134),(1592,42374132388109497791028127430919815206),(1595,53332622876737),(1598,140752589545632),(1601,66800826099900788803485832),(1605,1139534415078654100),(1607,1107986125593673863),(1610,68726724984891),(1612,53332488224785),(1613,1187975),(1620,67102983902949884982067334),(1624,135254360367302),(1630,14905446628855638204448),(1634,46733606690866),(1636,563005483121025065),(1637,68725986992195),(1641,9003002016997144002708),(1646,5704802357),(1647,35738289086505),(1648,571992890830938160),(1649,562985691710398496),(1657,35737685082132),(1658,35737819324436),(1659,46733606707253),(1662,123709958094993),(1663,53330676531260),(1665,68723839320096),(1666,3689691126247949647876),(1675,1139534415078768788),(1676,1148557009039925461),(1677,1212561),(1681,1098995421161300116),(1682,292768063391268881),(1684,35738289143825),(1688,130307430326444),(1691,4686035998007800373303),(1692,81917643235378),(1695,139102651064525),(1696,8389140497),(1697,562985691240636436),(1704,122060220833975),(1707,15100608533),(1710,139654017433777),(1714,495453138984640553),(1715,562985691106394148),(1716,122056529363007),(1717,15503909011),(1718,1040435979809603750),(1732,531458844850053158),(1733,5963320608758734235036160794886150),(1736,563003285440069692),(1737,119859586490514),(1743,311992929976338370547801489474),(1747,468429893161033796),(1753,68725987065921),(1754,9408663734184577466400),(1758,14315123789751604518916),(1764,17047142519),(1765,14362787959),(1772,122060220457095),(1779,824256599484776550),(1781,262463237744553761983627837444),(1792,122060220809399),(1793,122060220588179),(1794,454892702778335252),(1795,122407539720160235898421252),(1796,17047535735),(1799,999917325514866823),(1802,4686022498755199959119),(1803,123709488275639),(1807,68725181481013),(1810,563003285440184340),(1814,454899300049428500),(1815,1315888263718934519309604655732203339942871044),(1816,463904850171043881),(1823,67103315620048850452799526),(1832,81917643251765),(1835,572022031244599355),(1838,6510190624),(1839,32947065962167475334619174),(1840,14295392392),(1841,130857387729111),(1842,68723839320112),(1844,7342691439533838475398),(1845,35738289143849),(1850,68725181521973),(1854,105009870544944),(1855,1783483730447704105),(1862,68723839320109),(1867,262474118076930293647676858374),(1870,14905541226988472623148),(1877,35737148137504),(1885,1139534415615606848)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9fe423800708f9 0x1afa052c66f0149 0x13fc1c7428b81ae 0xa7652980d6852b) (w 0x5a2152c65d177d 0x143c62341698b62 0xb2e0088c588583 0xea16dc5ad0f31)) (q (w 0x164c164403b8cae 0xbc61a085f88593 0x30a17fc5ad0d0d 0xbbc31340c38cbe) (w 0x99e2d58266862b 0xc8a0b0cc7d02c1 0x19bc09543238ce6 0xcb62cb87808257))) (q (q (w 0x22103c645040d 0x16fc24f400982c6 0xcfe02489308663 0x122a065c6110195) (w 0x5cc00d4341891e 0xd262d0801a82e7 0x6a1a5c5a50035 0x20400d43618b46)) (q (w 0x21e043801a8103 0x6a03dc07b0035 0x69400d417982f2 0x69e0d3801a834b) (w 0x6a0d4c1a90035 0x6b400d41af835e 0x5de0bb801a835b 0x6a0eac1d50035)))) (q (q (q (w 0x76400d41ab8356 0x75e0eb801a83b3 0x6a0efc1df0035 0x6f40dc401b83b6) (w 0x6f60de85a68373 0xe2045c6590115 0x5ec2b1403982ba 0x21c1d141db8c96)) (q (w 0xdee00c885a86e3 0x19a401f437f90c2 0x20fc0d5879a807f 0xe162fb8d668707) (w 0x29a1c6c27b0a9d 0x29e14681210c3e 0xb5a1c7c2dd0535 0x77a1cec07b0222))) (q (q (w 0x21c0ee43ab810e 0x1b4c2bd84828767 0x17bc0a943b78cda 0x8d415b41538652) (w 0x4c2b64235834a 0x38b41a787308653 0x24c0dc434f92ea 0xf1625b83b4877b)) (q (w 0x2a2a1e4c0e101f5 0xadc15e83070c7a 0xd021e7c66d035a 0x20407f43418b7a) (w 0x198c62782d687a7 0x167c2a380790812 0x1e61c0866b1cc6 0xf5e2cd82ef0915))))) (q (q (q (q (w 0x9d21a0c59b0681 0x97419e81370a26 0x253c19281b884eb 0xb5c6b582830222) (w 0x3f403e808700e6 0xd061a088ac864b 0xae21edc9270371 0x323c37884a50372)) (q (w 0x3a4334827b071a 0x1ac416342b98c9a 0xf86289854487bf 0x22d434087c7026e) (w 0xf7e42483df1cea 0x176c30e8bbd1705 0x65c3308219186a 0x3344fd80e887c7))) (q (q (w 0xaea1f2c4f51512 0x199c19b8307039a 0x261406684f487cf 0xfb6043890887d3) (w 0x684271818d1c7d 0x25da0d0c5dd0486 0x22ba121c499035a 0x138c50643fb8826)) (q (w 0xa5a1aac19706aa 0x25220bcc0e502f2 0x6b41ce43ff8892 0x101632686dc873b) (w 0x772204c2ed1a51 0x77a119c19f0466 0x27615b82bd013a 0xa0415b81a503fd)))) (q (q (q (w 0x367a18fca79063e 0x21d4045441587aa 0x11b426088b51162 0x1c3a211c59110be) (w 0x2afc169442582f6 0xaf2218c8af035a 0x22bc0d6866d04f6 0x10c442f44438846)) (q (w 0x130445a84230886 0xb4c42f443188da 0xaf4183827b0887 0x11b426088b5056e) (w 0x2242226c8af0cda 0x22b42cd8003030e 0x10c433687ef0042 0x1efa0c3c423115e))) (q (q (w 0x3dc0a1885f020e 0x6d40e28c0900ce 0x108c457844d031a 0x59423684c1116a) (w 0x166c0018891030e 0x6040a041c58862 0x22b431582830f4e 0x11340da877d038a)) (q (w 0x110a0a0c423115e 0x19b40a082bb060e 0x130445a8423115e 0x217a0a0c18708da) (w 0x22d40a0884900fe 0xa03fc46d0982 0xa6c448864b110a 0x3da0a0c27b071a)))))) (q (q (q (q (q (w 0x4e412387bf0102 0x60619b8335026e 0x504424830d05ea 0x50623684c1116a) (w 0x334074829d1121 0x1fc15182c6830f 0x21241868180836b 0x61c0a082dd036a)) (q (w 0x319c020876e8283 0x16a401d83351072 0x10632a830d04de 0x1b0c16b807b01ed) (w 0x24340d5826d0506 0xcd409b8307056e 0x606177824f13ca 0x16740dac00303f9))) (q (q (w 0x8ac4e888ad038b 0x21240c08247066a 0x217c0a082ef0082 0x130445a88b110ea) (w 0x50603f88b708da 0xc601980311231 0x7ec44880190681 0x7540f082d68067)) (q (w 0x36220c0c07100f6 0x7561288c0f005a 0x11b426080331169 0x16dc60c853e8067) (w 0x7f61c285c505ce 0x1d60d6834900e9 0xe140fe86010369 0x22d40a0807f1162)))) (q (q (q (w 0x6d642f846d0982 0x204122834b033d 0x57442f82610f7e 0x2064568033036a) (w 0x350c0178119078d 0xbbc0a088b104de 0x27944568033036a 0x11b426088b50102)) (q (w 0x1c54366411990be 0xadc0f68639035a 0x2124334831f129e 0x20429f83070232) (w 0x1fc45b87ef0066 0x130436d88b510be 0x46c0dd403388da 0xd240c087bf03ae))) (q (q (w 0x84410f855f1a82 0x1bec387864b03da 0x762040c17b052e 0x8dc11e81d70302) (w 0x20439981ff0d96 0x78c2c386fb0b92 0x22dc3f7817b0b1e 0x130436d88b500fe)) (q (w 0x192c42f818708da 0x22b40e288ad0066 0xc1f288908067 0x130445a80330b2e) (w 0x22d442f82f508da 0x772019c46d0982 0x364162407f813a 0xea41bb408182ca))))) (q (q (q (q (w 0x2c6c682875b0aea 0x11640aa86e10c36 0xb94372816313ba 0x194c06c817505ee) (w 0x65c4fe409d8b2a 0x135c26780b08233 0x60612d89ee8283 0x2aaa0c3c4e503a1)) (q (w 0x14e00880530046 0xef20dac2830705 0x14140584097812e 0x133421441bb868a) (w 0x21120e2c53d0a72 0x1ec16b41d18786 0x86c0cf41e380e2 0xc1c08b41ed842a))) (q (q (w 0x5ce0b986c8822f 0x17320fec94b066d 0xc040b942158356 0x126c42d41738c8e) (w 0x8de019889e8437 0x93e4228003108d 0x27e2898327013d 0x672128c1691195)) (q (w 0xc2401683631c0e 0x3fc0f4894e84b7 0x13fc4298e010c7e 0x15120f4c5d903c6) (w 0x15c214bc5070a62 0x27c4237429d86e6 0x18fc09b81fc858b 0x26120fece0101fe)))) (q (q (q (w 0x78c0fe88451aae 0x7f633384ff0bb2 0xab214bc145052d 0xf0c42442ad8282) (w 0x10cc08442c7907e 0x217c084c9dd1426 0xbb41f342e7826e 0x21c07f813705ce)) (q (w 0x10f46f542c7858e 0xbdc172803104ee 0x4d40aa84590c36 0x218c06c84bd13ba) (w 0x33dc173c26f10ca 0xb1c35082c70092 0xc0467b82308603 0x9843a142c7858e))) (q (q (w 0x14c53481e88603 0x29220f4c2c719ee 0x14c0d843358852 0x33fa0d8c1e9058e) (w 0x3341768cf3022e 0xbbc44d4117864a 0xb1e36d809e83d3 0x96a1a0c2ed10b5)) (q (w 0x222467f80cf0406 0x26144d8802f027a 0x225c08b88450682 0x2254448885b10da) (w 0x7a40fe41178362 0x6c442d811700a6 0x6c61e1889e822f 0x45c0f4c3c3046d))))))) (q (q (q (q (q (q (w 0x10a40b683a683fb 0x29a4222416d8216 0xd2c043816d04b7 0x26020b6c0ef1142) (w 0xd0636a810b0852 0x16440b680bd088a 0x2f608b81fd0b06 0x45c05e80b704b5)) (q (w 0x67c0bb831e817b 0x4f4176833d048a 0x5b61a580870022 0x4f41a18a7b19e5) (w 0x21141378c670ea2 0x2254436889702da 0x9c469c416d9126 0x1eec0a18c1901ee))) (q (q (w 0xcf4051825904c2 0x1ac409e82ed19fe 0x28e0438891112e 0xd0c6798b7b1809) (w 0x9bc6338751027a 0x224443688970146 0x2dec602802c8147 0x7f61768cff19e6)) (q (w 0x224444a80a302d9 0x45c2ab885b111e 0xa4c6a140a3817a 0xd0444d8297108a) (w 0x164405180bd10b6 0xffa051c0bd112a 0x2f649d895b03ee 0x7e208bc13f1931)))) (q (q (q (w 0x1a2c16882a3000a 0x2f209fc4bb16fe 0x369a05ec0a30022 0x28c371416d86a6) (w 0x9b41c7833c83ef 0x8fc06686210bfe 0x1d8421b8495092e 0x12f41a182850a56)) (q (w 0x21c44528bb9023e 0x150c0b6824f04ee 0x86c32380eb1142 0x227c09e8003113e) (w 0xc4a0b6c0030436 0xac2de81f9819a 0x3ac450816d088a 0x28c0fb8003113e))) (q (q (w 0x2f42ab80031146 0x199c0c38aaa8057 0x18320b6c01109fe 0x61e4f8840d0cf6) (w 0x7de2de869b0e89 0x3ac4508341088a 0x28c01580bd0006 0x12ec5018e248057)) (q (w 0x9662c884f0847f 0xbd4502835100c1 0x5ec12c84450992 0xac2c480a3124a) (w 0xae0158231017a 0x2112030c13d04e5 0x397403082850dc6 0x28c448813d0186))))) (q (q (q (q (w 0x223c436889710b6 0xac44a8591017a 0x8ca015c08711f2 0x93a031c1dd00c6) (w 0x237444f40a391aa 0x177c14e40bd915e 0x170c3ef86151a0a 0x364456186990d2a)) (q (w 0x195c42640c38976 0x16f411442598ca6 0x6b41ce807e8453 0x9061a485470482) (w 0xd841b883650499 0x93627781af0702 0x31bc160895d0161 0xac1c08361010e))) (q (q (w 0x1d3a0f4c1e904e7 0xecc0ef820f0926 0x83e0d68361010e 0x21a410784b5107d) (w 0x7a442f80b710ba 0x7a6015801104e6 0x56213bc3811555 0x9dc28c820f19ee)) (q (w 0x12a4008802b03d2 0x7a601581e904ee 0x158c2dd835111b1 0x151c0bd864b0abe) (w 0x9f613e8298841f 0x12f463b84f90509 0xa4e58b82a3000a 0x1324107c349041d)))) (q (q (q (w 0x35b214bc1e90056 0x9ec0d681730926 0x5e40f383be8533 0x52c08d86f70162) (w 0x123424a80cd02a6 0x60c27182930f7a 0x229408f84bd027a 0x217414c827f0c8e)) (q (w 0xac00880d7088a 0x93a08dc27303d2 0x6b4013415395ee 0x83c0a9402784f6) (w 0x4f4030829282a7 0x7e40a641839142 0xb440c184bb0b7a 0x53625d868b041e))) (q (q (w 0x53410d820f0585 0x46c25d802702a6 0x8dc13981e90056 0x1b54156402784e6) (w 0x11ec156411b89fe 0x13fc33286d50c8e 0x9c13b802a829b 0x11ec16a81a282a7)) (q (w 0x7a401580110c8e 0x11120c1c02701de 0x22820d1c183052e 0x60c22281a303ee) (w 0x9e01380ef02a6 0x54e01581ad1215 0xa1420d84e90a51 0x60e09e80611cba)))))) (q (q (q (q (q (w 0x225c0a981a3908a 0x2244139888f10da 0x60a013c02710b6 0x21c47c4153912e) (w 0xf7a013c02703cf 0x2840d880270786 0x212404f80bc8363 0x33dc0d886db0786)) (q (w 0xc9c2ed81ea813f 0x194c289883f1442 0x9c2ce8681013e 0xb9a0d8c09f10c6) (w 0x21740d8859d19ba 0x286013809f0142 0x27c42e82c7107d 0x6c601381fb0142))) (q (q (w 0x4cc54080970da1 0x231a00ec3e1003a 0xdbc1f1409794d2 0x199c24284830c6e) (w 0x16740f5c51303d3 0x28404b81b1004e 0x34e0698154812f 0x246471281630445)) (q (w 0x5560cb865719ba 0x30c02a851f16e1 0x7ec0aa80db067e 0x38c413782f90396) (w 0x12ec06986571872 0x111445188a50b3a 0x1ac40fd81b1012e 0x25e050809f004e)))) (q (q (q (w 0x25e04b809f10bd 0x214c0a283270039 0x25c013805309fe 0x19fc11e81b8803b) (w 0x72029c2cd0da6 0x25c27f81e914d2 0x337a00ec0270b2a 0x14c431809f860e)) (q (w 0x2aac70086370c7e 0x218a050c4ff0cce 0x74050884d19ee 0x2c7200ec097004e) (w 0x6e204fc6d5013e 0x1ffc12d40a18476 0x74051801d012e 0x3bc00e885d19ee))) (q (q (w 0x304087401d812e 0x311c00e40978daa 0xedc5e140a38a26 0x151c2cf83688183) (w 0x227c1e1885c8187 0x43e01381fb0146 0x21743328507013d 0x7412d802703f6)) (q (w 0x1baa00ec0a3021e 0x1ecc50081431cfa 0x199c358884918ba 0x7400686470d02) (w 0x27e013859d04ba 0x28e13d826b1b69 0x39ac09b83070dd5 0x394355410f9652))))) (q (q (q (q (w 0x7a4224834d0f86 0x3174289895b124e 0x3432386810022 0x167412e80a3013e) (w 0x22ba0aac027003a 0x28c04f815503d6 0x74013859d04ba 0x82c72f8606813f)) (q (w 0x27e2a9809e82ab 0x218c38b8bb103d1 0x27c013859d0d62 0x27c5d88c47003a) (w 0x1034210409f8d62 0x70c01c849482c7 0x4fc47f8c190456 0x189431c8671143e))) (q (q (w 0xc1c27183f70d9a 0xcec293852b05ba 0x1ac4610820d1652 0x332c12e866708da) (w 0x12ec2ce8b7f16ee 0x4fe13381868073 0x15e44f785e10052 0x1674746825d0232)) (q (w 0x1b6c09e80388233 0x9c00e809f0d16 0x249c072834c8073 0x61e70083251c06) (w 0x32c1b78a9308a5 0x61c41f819702a2 0x106420f87b50106 0x167425d86670022)))) (q (q (q (w 0x1ac438b4187804e 0x6e602481ce8363 0xacc4f785fd0201 0x6e402a805107ba) (w 0x5440658e25159a 0x61c16481b1032e 0x218c36d88650ca6 0x9c2ce8667003a)) (q (w 0xe404f84bb0d16 0x114a01ccc470a26 0x144c01c405586a2 0xbcc171813e8073) (w 0x9742ce8b290152 0x39ac17181188153 0xb1463840cb8ca6 0xc3413a82670402))) (q (q (w 0x32c183832f0612 0x15e44f780290152 0x9740518849032e 0x1a2c333885f0db6) (w 0x22bc2ce88b110ea 0xe404f8027003a 0x27e17a8e6a8073 0xe62898c470071)) (q (w 0x53421d8935012d 0x4660b6883f001a 0x41c16b80770f65 0xe440668e0f01f2) (w 0x464345814515ba 0x9c008883f04ba 0xe40b685d909fe 0x53404b4077803a)))))))) (q (q (q (q (q (q (q (w 0x2b7c31b810e812f 0x13fc33381e9157a 0x7a4431410f8b3a 0x43e2ce84ff021e) (w 0x111c6c981c11951 0x1aac0f783870c6e 0x4c07289731236 0x199c013810f0596)) (q (w 0x25c03b85d909fe 0x51400e80110072 0x18dc02940138072 0x13fc3338abd1556) (w 0x7ec37188468073 0x14e009801d004e 0xcbc18682670d31 0x12ec05480cb16fe))) (q (q (w 0x15e412e89ef0052 0xd64028896c80ef 0x2ccc379875500d2 0x4f472e8293197a) (w 0x9744f78029032e 0x1a0462e88a50af2 0x191c0fd889f0b3a 0x21c400e8077088a)) (q (w 0x7ec009889f114a 0x228c42e802700a6 0x7601381fb0026 0x207c068815506b1) (w 0x12543aa82e105fe 0x32f4594833b1666 0x4f472e82931d56 0x2294438811f0b72)))) (q (q (q (w 0x9742ce81fb113e 0x15a401380530026 0x9c0fd885d003a 0x1b540b0401d8026) (w 0x7ec00e8145088a 0x9e2029c0270026 0x1a6c6a0839112ae 0x4c00e885d00a6)) (q (w 0x2242009c02703f6 0xbb4013801303e2 0x97442280a3003b 0x4c42d8013004e) (w 0xde42ad811a80a7 0x30401c40698cce 0x1a444d85af060e 0x216c31b86290c7e))) (q (q (w 0x13fc008816d1c02 0x4c013884500a6 0x4f43e380268073 0xc1c62386ea80a7) (w 0x1ac461686670676 0x1a0462e87bb0286 0x4c013825d0b3a 0x14c380889b027a)) (q (w 0x7c2029c0131122 0x2244013805305b2 0x14e009885b0026 0x440f48a0f1129) (w 0x4c2ce805309fe 0x216a01cc039004e 0x68c3718013003a 0x2244447886d112e))))) (q (q (q (q (w 0x76009803910b6 0x14e009889b0682 0x1514540805f0141 0x39a41d2405f8266) (w 0x167c68d8083074e 0x4c40998093085e 0x35043dd850700be 0x16bc09b8893060e)) (q (w 0x14c00889e51992 0x4c4228027003a 0x642034c01310b6 0xf041d683570b72) (w 0xc2401680090efe 0xbbc2d785b70082 0x9bc17c885b0b3a 0x21b444b86b100d2))) (q (q (w 0x223c00e80530a32 0x10601380130072 0x9c020825d10b5 0x11e2020c6e30026) (w 0x94c2068699082a 0x279c2e286170cea 0x216a034c25d05e6 0x4c0138053020e)) (q (w 0xccc0f981c680ef 0x16e427940938556 0x280c2558cfc812f 0x24c17a809708f2) (w 0x225c01687310efe 0x97432a85190b3a 0xe444780530a0e 0x74358802710da)))) (q (q (q (w 0xc3418480770f76 0x4c020884510b6 0x24c1ea8768805b 0x19d4129840d0d32) (w 0xbcc4f385c500d2 0x14642ce8897005a 0x104422825d0caa 0x223c00e805310b6)) (q (w 0x9c009886d0072 0x216c12e8e650d62 0x4e013801300a6 0x36f200ecbaf0841) (w 0xc1c6814027824a 0xe60ea84e0805b 0x16a2020c165014d 0x1c14009405385da))) (q (q (w 0x121c730894880d3 0x1de2208087016a 0x24e09e82f5025d 0x348a04bc0cd0629) (w 0x286326844101d2 0x2272051c48b10c1 0xd9c00740a7897a 0x1b82054c5b10b5a)) (q (w 0x5c38184590062 0x9bc024803b01ea 0x29430940c181a6 0x1ae418040a584da) (w 0xaea065c7830742 0x4418e81ff0502 0x109c21680b081a3 0x41e0a483d281eb)))))) (q (q (q (q (q (w 0x216c42f84bb10d1 0x13dc27e836a821f 0x46e2f284b28233 0x2c2092ca390161) (w 0x7fa097c489024e 0x4437b41318022 0x5360088876827f 0x10020a8c0110795)) (q (w 0x4418e41558022 0x5b60088cd282c3 0xd7a0c3c0110439 0x442e541918022) (w 0x6c600886fe8347 0x2522011c0110045 0x4411041b98022 0x71e008831e8383))) (q (q (w 0x5ba008c01100ed 0xa4404282f705ca 0x1de13780d9026a 0x682042c0e103c5) (w 0x5dc2b040e18cb2 0x3542da413583da 0x2a1a06ac26f019e 0x134c058416f8dae)) (q (w 0x247a08cc4fd0232 0x4646a8417781b2 0x68617682888233 0x15fa0e5ce171159) (w 0x73e2a381ad0692 0x1f44042c08501fd 0xd2c09a41d5828a 0xa340a78290826b)))) (q (q (q (w 0x7a600c88be829f 0x7ae067811519fd 0x2a6a0f8c03b1d2d 0x13b435d41f3840a) (w 0x19b40e741f78bc6 0x7e627888c6839f 0x15ca0ffc66b0a19 0x99202bc57100ae)) (q (w 0x80614789c50c32 0x81646480691145 0x82e423806910a9 0x83646980691151) (w 0x876435806910b9 0x88644f8069116d 0x1d5a111ca6910b5 0x1a4467422b85be))) (q (q (w 0x9fc429423b914a 0x94e1548868847b 0x8264c282091231 0x57e175815f19c1) (w 0x1ef43e18e630f81 0x100c0b1860c84b7 0x9c4172828e82c7 0xe9422481e284cf)) (q (w 0x298421485010902 0x9ce1c083610cd6 0x7c618781f11385 0x9d65308429183d) (w 0x9de46080691141 0x9fe44980751089 0xac40c684e3185d 0x22fa140c30f1386))))) (q (q (q (q (w 0x26c4428815d144e 0xa2e14588a48513 0xc62146c0130259 0x194c2f481930176) (w 0x179c1bb40bb8b2a 0x1cd43b080571b16 0x227202bc72d0e46 0xa3e03488b7003e)) (q (w 0x2484318871f00dd 0x87c2148535052a 0x614480810b0daa 0x1c32280471156) (w 0x11e147828d0982 0x1be2f48193072d 0x42e0e281f50375 0x1e20c2c0131139))) (q (q (w 0x5545be4015802a 0x1e630484d10426 0x18ec627806d087d 0xe043358b930596) (w 0x16f404b84f480db 0x2fe410c409785de 0x34fc03c41558a4a 0x249412188a08327)) (q (w 0x35740ef41bb8b2e 0x8dc08280870026 0x73c03a8241081e 0x117203ac66d035a) (w 0x21c093812f0852 0x1d445788a30cde 0x9d2082c5890376 0x162444288a1010e)))) (q (q (q (w 0x33dc42e412f8b2e 0x4144238019111e 0x4be097824d025e 0x22540828cf71099) (w 0x4bc2cb88b90032 0x33ca082c12f0462 0xec137804901aa 0x101c15d403b861e)) (q (w 0x1f0c204866f060e 0xec42640d5820e 0x1a4704820501aa 0x4be328803a81ab) (w 0x75444781cd0579 0x8dc42e866d035a 0x6ec01d88468377 0x82a0ddc65110ba))) (q (q (w 0x261438f81af0cfe 0xb7410f80cd00ca 0x2c0c4bf846b0c7e 0x25c4548d190daa) (w 0x6ec45580131142 0x414451885d046e 0x41413980d4820b 0x218c1398104835f)) (q (w 0x33dc44e41af835e 0x7161778b6c8377 0xc1c361809b01ed 0x44415b826d03c6) (w 0xa0204dc1ad1316 0x26c424838106c2 0x6bc11088af020a 0xada04dc1af10be))))))) (q (q (q (q (q (q (w 0xb4c4238307035a 0x1d207bc8a303ca 0x4bc42340758692 0x1d604d88a300ea) (w 0x1d445580190025 0xd1c03ac09b10ba 0x41406a8862820b 0x33dc105407580ea)) (q (w 0x8dc12688ae81ab 0x111203ac09b00ea 0x26e0f2804d809a 0x41603a81d50065) (w 0x1ac423681c50099 0x414449885b00ea 0x13603a803301de 0x13407781d50309))) (q (q (w 0x64026c0750066 0x21604280fa820b 0x73c2078d5d0755 0x15240ac827f035a) (w 0x2272088c0130692 0x41408880130136 0x11b401980ef009a 0x160a026c3ed00ea)) (q (w 0x11b4026803303aa 0x6b403f404d80ea 0x21c423809b8cda 0x1eca082cbe706c2) (w 0x24c11e41119a36 0x134082804908da 0x2f7c15b41058ad2 0x15a40268105035a)))) (q (q (q (w 0x4be25a804c820b 0x9840668d1b0f79 0x4f41768889130a 0x2f9c0828569009a) (w 0x7162cb83e8835f 0x13412880490305 0x6bc00381050ad2 0x6be17d81c4820b)) (q (w 0x21a20e2c1050439 0x7140e6c007025e 0x1fa0e2c1050ad2 0x21ac516883f0cca) (w 0x4140e28361010e 0x15a408281cc838b 0x1344c781c4839b 0xf3c42941cf8ad2))) (q (q (w 0x1c27581cd039e 0x7143288569009a 0x11946248212838b 0x1104335808900ca) (w 0x414434885d0c8a 0x2172044c1cf038a 0x3c457a40f781ee 0x227443588ab0006)) (q (w 0x36c50340f18026 0x275451780d30122 0x216c087885d086a 0x3c433981e503ee) (w 0x24628c86570d16 0x7c4122822d0a39 0x3040ae822b0036 0x6344478685002e))))) (q (q (q (q (w 0xc3c0af89990d6a 0x111414580b7025a 0x13404383610122 0x9bc04480130ad2) (w 0x5dc44e40178cae 0xe041b883510026 0x134044801706c2 0x30cc036401b8ad2)) (q (w 0x6c1c080130502 0x21c1b0838112ba 0x211200bc089002e 0x5c1e7883f02b6) (w 0x13ac04480130642 0x215200dc569009a 0x22400b80130136 0x1112026c361010e))) (q (q (w 0x3dc02680890036 0x1340448569088a 0x6c04d847c8037 0x22400b808706c2) (w 0x13605f81248037 0x21c1b0838112ba 0x5c00d81ff00db 0x4bc46340178ad2)) (q (w 0x6bc1bf401b802e 0x4dc07d4089889e 0x338c10181148123 0xbc0678091067a) (w 0x28d44c289b104a2 0x224177826f0092 0x7aa044c0070036 0x1241768cf316f6)))) (q (q (q (w 0x246434826f0c9e 0x28d404887d1046d 0x224145886903d2 0x217200dc0070036) (w 0x6413b858d012e 0x22600b801b040a 0x9bc327804903f9 0x217404488a9008e)) (q (w 0x150c21e88a5089e 0x9bc00c82770b1a 0x6e00b801b040a 0x6d2023c1d5046d) (w 0x20fc485890d016a 0x11a00dc01b10d6 0x1f22023c01b075e 0x4dc44482610286))) (q (q (w 0x11c044c085000e 0x50c3de401b8036 0x21409b888904c2 0x6e00d804790ba) (w 0x1ac40a286d70215 0x6c4c78237000e 0x6c04488688037 0x13ac362401b800e)) (q (w 0x6e00d8046810b 0xac44e88dd1191 0x263c015c0170036 0x5640f284a8808f) (w 0xac00d8047046e 0x13ac2b78a0c8113 0x1b0c07d4091861e 0x244260814504de)))))) (q (q (q (q (q (w 0x11140fc823d016e 0xac00d80170112 0x11c0f382368113 0xac0428088808f) (w 0xae023801703f2 0x111401581e70981 0x223a015c01b008e 0x6e00d802b0786)) (q (w 0xac00d81e7113d 0x1ba200dc02b10ba 0x1cd40ce836317a2 0x33c19e83090406) (w 0x233c024813d19fe 0xbc464826f18ce 0x87417689b1130a 0x82c00b80691c12))) (q (q (w 0x113c147801b08da 0xbe4c7802b8036 0x2d5c61981c10905 0x21a400d80478882) (w 0x382401d8085805e 0x11b4015801700d2 0x33408840898036 0x15a048c5d504ae)) (q (w 0x1e42a180650096 0xc2c048822516ae 0x4f467f833d0622 0x224426885318c2) (w 0x11b404280a9005e 0x110400b80691c12 0x217a017c02b0036 0xc0c424401f803e)))) (q (q (q (w 0x1a4704803a80af 0x1e600d846d002e 0x11b4017801f00ae 0x7e015844f0036) (w 0xae00f807903a1 0x11b401580d51139 0xae00f801b00d2 0xeec018835300ed)) (q (w 0x82427684590c2e 0x36405584bd13ba 0x5c704846d0092 0x6c034886b10ca) (w 0x7c015885b107e 0x106413089428057 0x8c67e85370f66 0x1d44b981450a02))) (q (q (w 0x214c00d884908da 0x2182017c02b00f2 0x188c31789c91312 0x3140938151072a) (w 0x33f40f783351492 0x514550802301f6 0x21a44b9836f0a02 0xac03a802f10be)) (q (w 0x872015c01b08da 0xbe44e820b19ee 0x11b400f80690056 0x39d4422402b8036) (w 0x7c11181e500af 0x11b400f802f0056 0x1d200fc01b00d2 0x68400d846d0b22))))) (q (q (q (q (w 0x7c00b88d5003e 0xae00f80170462 0x87422b80190375 0x5c00f802b0416) (w 0x7e00d806908da 0x4400b80e11129 0xae00d801f0cde 0x138c70084330dbd)) (q (w 0x3fc09b802b1426 0x7c04380fd019a 0xbb43dc402b8036 0x4dc066802b1212) (w 0x19bc04380ff01fa 0x98a015c01b003e 0x19bc07f80fd026e 0xa0c0f1801b003e))) (q (q (w 0x1f2a017c2ed003e 0x33fc09c8221020e 0xbc15d8307066e 0x11b4015821d05da) (w 0x6c00f866f00d2 0x1341ae81348057 0x1fc0d2892501a2 0x7c3378017010e)) (q (w 0x5e01585890036 0x211442d83170f75 0x21140d0885a8037 0xdb41038868803f) (w 0xe8c1dc8bcb07de 0x2d473081bd0372 0x3f406684410032 0xc4383402b802e)))) (q (q (q (w 0x13b4432883f083a 0xf0c59b852b08b2 0x7c04084bd1426 0x4dc03486d90056) (w 0x5c07e80cd01fe 0x82c67a821c803f 0x3f4066846d003e 0x40c47b839e803f)) (q (w 0x3fc09b80fd01da 0x138c1c08d6b17ce 0x1eca00fc01f188e 0x5c0d082ed0336) (w 0xac02388688057 0x10f404e402b931e 0x219441f861f0c36 0x1b7c25e808110c6))) (q (q (w 0xac00d80d90786 0x20c00b846d0092 0x1f403982d71ad6 0x6043e5401b803e) (w 0x6c464820b043a 0x1f403982d71ad6 0x11b400f80670106 0x313200dc01700d2)) (q (w 0x22b44488731021a 0x16a42778be705be 0xc3c0c68195115e 0x57c4e182a50636) (w 0x2124110885f1162 0x372423680490036 0x1f2200dc01700d2 0xbb40cd87c107ae))))))))) (q (q (q (q (q (q (q (q (w 0x258403281a31a36 0x6c22080170032 0x664052814e803f 0x5944b6806f031a) (w 0x1245f3837f10c6 0x194423682a3001e 0x3544271844f002e 0x6c3378cb106de)) (q (w 0x2f2c00b401f803e 0x1ed409d81088057 0x1b64353402f9a36 0xb7432185cf0d66) (w 0x5d4430815d06a2 0x20443486e508b2 0xbc066898f097a 0x1a4015885b009a))) (q (q (w 0x7c00b801b0cde 0x72c1eb81b2803f 0x5c22780190346 0x5a015c2a308da) (w 0x2ec457402f9836 0xa1c456834f0186 0xbb41538e2d116a 0xbc066822b14d2)) (q (w 0x1341e8802b1122 0x6c151800f0cde 0x7c42f801708da 0x5c12380e2803f) (w 0x1914611820c8057 0x227405381b6805f 0x227405381748063 0x2c40178d22808f)))) (q (q (q (w 0x11046a88c4909c6 0xbb4018866f08da 0x28e403488b7027a 0x19bc00f846d043a) (w 0x12c167402f8036 0x3c00b804900ca 0xbb4066846d0546 0x33409e82ed008e)) (q (w 0x7c10e88b7005e 0x3e00d806908da 0x25d4024802b10fd 0x1b5c29c401b802e) (w 0x214a00fc50100d2 0x17401d806500ae 0x25cc23688f901f6 0xbe328800f028a))) (q (q (w 0x12ac47a80451135 0xbb40178e17003e 0x38ba00fc00f028a 0x213405c80010c3a) (w 0x6c115897519e6 0x334176803b05ae 0x23e407d8a8d00ba 0xdbc0a28049068e)) (q (w 0x1944054800f12e6 0x3e2000c46d002e 0x38047018145030e 0x1044368401b8a02) (w 0x7bc6c981331786 0x2640a0402f9c06 0xbc09580f51906 0x6c38d80ed006e))))) (q (q (q (q (w 0x380c70081270c7e 0x7c000866f1c2e 0x3c280814512e6 0x82c72880fa8003) (w 0x504512820c803f 0x156464184ab0132 0x3b401780370256 0x49c31f80cd0e36)) (q (w 0x385c7018e010036 0x4176801f0cde 0x11b44b981450a02 0x28a000c00f00d2) (w 0xbec534885b0232 0x19bc0938001002e 0x3146b4401f801e 0x218c02e82d71c62))) (q (q (w 0xd1c47c80fb151a 0x25cc00b8001107e 0xc60078501028a 0x3d451880991d75) (w 0x18fc017803d0256 0x49c38d886905ae 0x6c00f8e031c02 0x1404018866f1c2e)) (q (w 0x3c0008973028a 0x22fa000c0170b3a 0x3e00b88c71352 0x1cdc11386b90119) (w 0x99c27684e70182 0x36405584bd0412 0x6e00b82a50092 0x17ca00fc59d002d)))) (q (q (q (w 0x5c00781f91352 0x4129400f8002 0x5c02c88a0805f 0xa22018c0190002) (w 0x3c018800705da 0x14a007c0170032 0x3c0174031861e 0x3e000823d089e)) (q (w 0xfc41e08009029d 0xa2c024839909d6 0x5c152826f0002 0x124049885c8013) (w 0xd41bf402f8002 0x5a4227802f075e 0x20fa017c00f002e 0x3c024802f0126))) (q (q (w 0x3c20587d0805f 0x3e000802f046e 0x52464d80651325 0x3c41f85410f66) (w 0x3e000802f046e 0x6a017c0191181 0x229411b824f1b96 0x3c00988ab111e)) (q (w 0x263c004401b8002 0x8dc00d81fb113a 0x3c1278013002e 0xec42e40098002) (w 0x93c00980090aee 0x6e0008dcb001e 0x372c00b803110b5 0x7ec00080130aee)))))) (q (q (q (q (q (w 0x3c12780090036 0x2172004c0170002 0x8dc00080171796 0x2eac68b400f8002) (w 0x12c100401b9916 0x17cc00d80cd00ca 0x15043de82490fda 0x229400b80490ca2)) (q (w 0x146444788a909aa 0x4007885d05da 0x6c3ff88aa8037 0x44548009001e) (w 0x8dc1e180b6801f 0x4007844f1152 0x13ec1e883748037 0x5c428c8cfd02c6))) (q (q (w 0x1dd416a80318002 0x5c41838e9d0716 0x38b44ba8e6b0056 0x364176854104e2) (w 0x6c42e825d198a 0x22a4007844f051a 0x3e00088a5002e 0x5c58580191141)) (q (w 0x6e00782fb0002 0xbec00d8e1f111d 0xb5a007c001001e 0xf2407f800b00fa) (w 0x18741388aec8017 0x5940208b070752 0x24c44481e9048e 0x12403082ed027a)))) (q (q (q (w 0x1c00b86550006 0x1c434401b801e 0x411b801b001e 0xd4114837e806b) (w 0x411b80030036 0x13c1c4401b801e 0x38b443983310392 0xc176825d1412)) (q (w 0x21a400b8165001e 0xd6007800703d2 0xc8c265830b0789 0xbec024851711ea) (w 0x97400786550b5e 0x9402f4037802e 0x4dc01b802f0a0e 0x242d78b29060e))) (q (q (w 0xd417d801b0916 0xbec245837f002e 0x5c0078003006a 0x37421c85268037) (w 0xbb409e802b1d56 0x13ac5e488970092 0x227400b8001046e 0x3c001801b0026)) (q (w 0x1cd43ba8030804b 0xe2c066806b12ea 0x39ac183830b1a36 0x150417681710056) (w 0x225c009889d0002 0x3c001801b1136 0x1524012801704ba 0x99430c8e048057))))) (q (q (q (q (w 0x23c07c839b019a 0x5c32a80090546 0x146444b8013113a 0x6c00780031126) (w 0x18d4198812105d6 0x5940e4804f00ce 0xac4498a0904ba 0xc00d8145002e)) (q (w 0x227401b8025001e 0x3c001801b0026 0x7c000801b0436 0x2618783548003) (w 0x258a007c8e30c1d 0x4075401784ba 0x7e37c855e8037 0x1012012c0050125))) (q (q (w 0xae000866f01d2 0x7640ee819100b5 0x1ec119402f8356 0x2b41ec403185ae) (w 0x4fc13e8130806b 0x67c0ee86ed034e 0x4fa01bc00100e2 0x1ec0bc81dd0352)) (q (w 0x78401b82d70062 0x257401a40378002 0x7740318dd9074a 0x21c25f8031033e) (w 0x192c0f0824d0696 0x6c01ac00102f6 0x1654629403b8a32 0x3aac013833a807b)))) (q (q (q (w 0x15e44f78029027a 0x276c00b820504ba 0x6400985490826 0x22aa020c03b0002) (w 0x4c01d8041002e 0x50c4cb40418032 0x32c023c7b3008b 0xec020820b0b3a)) (q (w 0x10628c80348077 0x104c43185dd02a9 0x1042ce80190026 0xec42e821d107e) (w 0x11141a580368077 0x5ec23680190c96 0x232201bc2b50002 0x159c00688dd041e))) (q (q (w 0x11b401b828d113a 0xde00080190026 0x2272020c1fb1089 0xdc020801703f6) (w 0x4c01d85190db2 0x7b400f40178032 0x5ec0cf864b0422 0x76c2af852f0002)) (q (w 0x7ec2a3817b010e 0x2dc10d85890462 0x64236864b10b6 0x5c01d801f8002) (w 0xde000829a802f 0x37a01dc001053d 0x407240418002 0x13e00086468097))))))) (q (q (q (q (q (q (w 0x192a029c0010c99 0x413d40578002 0x16e000817e80b3 0x1b2202ec0010d8d) (w 0x436e405f8002 0x18e00086ee80c3 0x17aa035c001027d 0x4386406f8002)) (q (w 0x1d6000871080e7 0xfaa03bc0010471 0x408e40798002 0x1f6000893e80f7) (w 0x8203fc00106b5 0x42e640218002 0x216000842a8103 0x12fa006c0010019))) (q (q (w 0x42a640898002 0x23e00084ac811b 0x1c2a048c0010b01 0x40d840978002) (w 0x26e00080e88133 0x5ea04ec00103a5 0x413540a38002 0x29e00081e0814b)) (q (w 0x1092055c001018d 0x41c640ad8002 0x2de0008172816b 0x85205cc0010571) (w 0x410740bb8002 0x9e00080268183 0xa82050c0010141 0xec401840018002)))) (q (q (q (w 0x28c02b80a70696 0x217c00482208063 0x30626480c08187 0x11b400b80c307f5) (w 0x2f201ac6b1006a 0x180c22288910182 0x7ec00b8019006a 0x644488035113e)) (q (w 0x9b401d4035802e 0x5401880348077 0xe4a060c0350d62 0x96a061c895152e) (w 0x8c2fa847f028e 0xc3c0048973017e 0x30423686b10a92 0x1742004c035001a))) (q (q (w 0x2405fc8630bba 0x2601a80c10b3a 0x19740c781290e41 0x92c39a40c5861e) (w 0x5400440c784aa 0x27a004c0350d62 0x2600480c1061e 0x304004859d017d)) (q (w 0xd43588015006a 0x27e0f380348013 0x10bc68d8599012d 0x25c23f8278812f) (w 0x216c18780c30b3e 0x64004809f006a 0x16640468d1a812f 0x217423f8171085e))))) (q (q (q (q (w 0x64222885d061e 0x167419588a30b3e 0x25c077885d013e 0x15205fc009006a) (w 0x16ec1da855d086e 0x3a34171811b0d22 0x2fc339892d0996 0x39ac45185470b3e)) (q (w 0xc3c12e832b018a 0x25c07788a510ba 0xd400280570b3a 0xc2004c09f0012) (w 0x64018c013002a 0x2400b82210036 0x15600988aa806b 0x25e00980ef116d))) (q (q (w 0x240c28017006a 0xcc11040358032 0x27bc03388f8813f 0x240098015040a) (w 0x27c01a825d0032 0x15da01ac0170012 0x87401a80bf8026 0x640048017013e)) (q (w 0x240c28017012e 0x51404440098032 0x5c0188848806b 0x5ba018c0190012) (w 0x25cc0a28a490046 0x21342ee8d650832 0x4c105859d002a 0xc441f846d0032)))) (q (q (q (w 0x56400b80091092 0x2600c80170012 0x15c03c80a705ad 0x2ec00ac0090146) (w 0xbc00a40178012 0x2ac05180030b12 0x8e00b801b0012 0x54038823503ad)) (q (w 0x1ac00481a50146 0x22a00ac0090156 0x21b444b81850b22 0x8444a8017111e) (w 0x6400a889b0012 0x5c06b801a802b 0x8fc05e402f802a 0x33405582dd0042))) (q (q (w 0xbc00b8009015a 0x55c4e94031802a 0x266c2ee88f50f7a 0x3bc2c180bf0dae) (w 0xb7401080190026 0x5c00480a50156 0xc4017868b002a 0x9a200ac02306f6)) (q (w 0x395c483853b03e6 0x2942a48b2910f6 0x84704859304ba 0x5400c80130012) (w 0xb400040178bba 0x17a011c66f014a 0x1dc0b0806b00b6 0x19bc02b800d0002)))))) (q (q (q (q (q (w 0x8c004402d8012 0x5a011c01b005a 0x61400a85930116 0x6444b886d112a) (w 0x7ec01180090042 0xdec00ac0150046 0x6600a801e802f 0xb74035839110d1)) (q (w 0x18402d80cd00be 0x6c337807701a2 0x2402b80170032 0x128c0064009802a) (w 0x5e04d8192802b 0x18cc0394015802a 0x14c04d80a1009a 0x66448889f0012))) (q (q (w 0x14c03f806f05ad 0x7e049800c8037 0x6940d5806b0035 0x16405b8161056e) (w 0x4633780108037 0xc3c4ce80450f75 0x1ef200ac015108a 0x211c187899d008a)) (q (w 0x21a200ac019002a 0x219443080170aaa 0x5442d885d0012 0x660158015800a) (w 0xcec44a825d0485 0xc1c0528afb012a 0x16415e818d0002 0x6442d80090cde)))) (q (q (q (w 0x6c0064019802a 0x2d416e8b2916da 0x223c00488a1014a 0x5600a801910ba) (w 0x22409b8b170509 0xc3c59083cd0152 0x6600a8651000a 0x640738117008d)) (q (w 0x2ffa00cc015089e 0xc3c04481370286 0x2c1200cc0191092 0x4dc03d401b8972) (w 0x10402581b88043 0x284c27180fd0906 0x8642f80870042 0x12c22c81b91525))) (q (q (w 0x346c04180cd0082 0x148c09d84190f6a 0x218a011c4bd0a4e 0x120c623836f17e6) (w 0x24430802309c6 0x20fc43080210b36 0x2400a801910be 0x10402582d68033)) (q (w 0x8605d808701fa 0x1dc62383db0101 0x31dc015c4e30cde 0xc1c19c8020805b) (w 0x64052866f0002 0x840158022805f 0x6400a802f10be 0x229409e82928033))))) (q (q (q (q (w 0x1ac4190830f1642 0x6400a885d113e 0x1ac04680368047 0x58415b81a50356) (w 0x24c006804f016e 0x3a015c87100b2 0x6c08f84ed184a 0x21c4015859b10f6)) (q (w 0x29459b88a51142 0x8c4238009113e 0x3e00a801910ba 0x21841fc8d370019) (w 0xf3c0fc40158012 0x3c003800c8033 0x8c0a9885a8047 0x3c06b82a3000a))) (q (q (w 0x242f988be8057 0x11b43628018805f 0x29406e844b0cb6 0x8c42d889710da) (w 0x11b406b802b047a 0x155200cc00f09d6 0xa8c0028d3710ca 0x5600c800f002a)) (q (w 0x38545b68305015d 0x36cc43040238b2e 0x8a015c00909d6 0x1a2c275865b16d6) (w 0xac00485bd0ce6 0xcc00c800f002a 0x29f416b400f801e 0x66032814c802b)))) (q (q (q (w 0x3a005c1450015 0x24c456400f806a 0x2304034802f006a 0x8e002800f0012) (w 0x26c015c08701f9 0x1254066802a805f 0x31dc00d8bb911fe 0x16340f3809f027a)) (q (w 0x142b482590476 0x8c0c280d70a86 0x9400dc00f005e 0x940f38220804b) (w 0x2c04f4025801e 0x61400d80050126 0x8c2c680250006 0x71c455400b801e))) (q (q (w 0x14c008809b00c6 0x152008c00f00b2 0x4600780110042 0x26c042803f00c1) (w 0x6e007844f00a6 0x61400984570005 0x2c2b480110036 0x1b2005c00f0012)) (q (w 0x22ac00588c90cd6 0x24c04f4011801e 0x61400388d3006a 0x24c04b4021801e) (w 0x84007844f01ae 0x4a008c0050022 0x460088021805e 0x3c464801b0025)))))))) (q (q (q (q (q (w 0x6c0d68de68037 0x44005800f00b2 0x3252005c00f10d6 0x84005401185d2) (w 0x6e00781848017 0x86029816b07e9 0x21aa00fc007003d 0x35043e54023801e)) (q (w 0x3c00b8d1b001a 0x5c0c188aa802f 0x215400788cf00fa 0x5e0078005116e) (w 0x1d8437a89650071 0xa402883770ec6 0x5f44f78b4f164e 0x9dc11d8197007a))) (q (q (w 0x96004800f0016 0x16ec2ed80c90315 0x2c34083fd0602 0x50c109816c8057) (w 0xc1c01587bd0296 0x4f419e833b05ba 0x1674029825d001a 0x2c33280690136)) (q (w 0xac34d83e48057 0x82c13b8025040a 0x1a46e5859d04ba 0x7c004800f0016) (w 0x3c00b8005013e 0x5e2ce800a800b 0x97419e82dd0169 0x16002800b014a)))) (q (q (q (w 0x61200fc0b90015 0x29ba002c00f000a 0x23c00380b10dae 0x146414788ab0122) (w 0x48a015c00f000a 0x1a0402e81131a62 0x1b5426a8d190032 0x9a00cc00900a6)) (q (w 0x25b407984ab0312 0xe9426c836f0132 0x15e403380290652 0x97400b819713de) (w 0x23c4ed8569037a 0x2400580910852 0x212c56e84f4804f 0x6400b809b004e))) (q (q (w 0x2c0048569037a 0x15a40de8019001a 0x6400f80090016 0xa3c2b481bd0056) (w 0x2400580050a32 0x240df4019801e 0x350420b87c0803f 0x2445c837d0bda)) (q (w 0x9c17a83e4804f 0x24404780b10a06 0x1400f800d002e 0x1600d802b0032) (w 0x10741998e7f186d 0x4040b382f10086 0xafc33e81890d32 0x142618011065a))))) (q (q (q (q (w 0x16f432a8017060a 0x12441f800f0016 0x1c006886510c2 0x614011806910ba) (w 0x240078005013e 0x2c540ae80848033 0x342de80190986 0x5c04f8185000e)) (q (w 0x8c034885d10c2 0x660078009000a 0x17c45a781bd14d9 0x2400580170ad2) (w 0x1dd400e86048037 0x92c12f80c705b6 0x2c00785bd002e 0xabc0ae803a803b))) (q (q (w 0xb6c0c7822f0386 0xfcc00d801d042e 0x8421482dd05fa 0x14c04d809107ca) (w 0x64008851910ca 0x21842de80170caa 0x1a442e8007001a 0x2c00281850046)) (q (w 0xf92008c009001e 0x218400b80b505ba 0x440048005107e 0x1a442e8007001a) (w 0x3c0c280050046 0x311a003c44f000b 0x97401282050166 0x166c001820b1b92)))) (q (q (q (w 0x2c00780051182 0x2c002802d0012 0x154110800f10d6 0x14460859b0006) (w 0x24005800f000e 0xdbc5a788c8801b 0x2c4608973068e 0x82c02a8009001e)) (q (w 0x23042cd8dc90006 0x14004800b001e 0x1d400a4011800e 0x34943e58149013a) (w 0x19bc0008081060e 0x1544358011014a 0x34460859b0006 0x14003800b001e))) (w 0x380130012 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h56 h58 h60 h64 h75 h76 h79 h92 h96 h100 h108 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4013,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1076,(R u37 Z1972 37),(R u56 Z2872 56)⟩,⟨⟨(R u76 Z184 76),Z4091,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u121 Z1274 121),(R Z2217 u108 108),(R u121 Z3132 121)⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z1544,(R u79 Z2415 79),Z3420⟩,⟨Z928,(R u100 Z1799 100),Z2643,Z3756⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4032,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1112 85),(R Z2033 u36 36),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R Z349 u69 69),Z4125,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1340 u92 92),(R u101 Z2311 101),Z3199⟩,⟨(R u14 Z690 14),(R u79 Z1595 79),Z2450,Z3498⟩,⟨Z959,(R u100 Z1867 100),Z2677,Z3867⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4051,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1170 85),(R u121 Z2093 121),(R u121 Z2945 121)⟩,⟨⟨(R u1 Z420 1),Z4147,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1393 u75 75),(R u14 Z2344 14),(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R Z802 u12 12) u15 15),(R u37 (R u1 Z1666 1) 37),Z2488,Z3561⟩,⟨Z992,(R u101 Z1891 101),(R u56 Z2766 56),Z3910⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4071 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u56 Z1202 56),(R Z2164 u108 108),(R u57 Z3014 57)⟩,⟨(R u76 Z489 76),(R u14 Z1503 14),(R Z2381 u78 78),Z3319⟩,⟨Z896,(R u100 Z1752 100),Z2590,Z3649⟩,⟨(R Z1041 u92 92),(R u101 Z1932 101),(R u56 Z2813 56),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4017,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1081 21),(R u101 Z1987 101),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨(R u14 Z261 14),Z4100,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1293,(R (R Z2221 u75 75) u108 108),(R u121 Z3144 121)⟩,⟨(R u79 Z657 79),Z1554,Z2420,Z3428⟩,⟨Z933,Z1810,Z2647,Z3769⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4036,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1133 21),(R u100 Z2048 100),(R u121 Z2933 121)⟩,⟨⟨(R Z377 u136 136),Z4131,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1355,Z2325,Z3207⟩,⟨(R u79 Z753 79),(R u79 Z1599 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3505⟩,⟨Z969,(R u37 Z1873 37),Z2700,Z3872⟩⟩,⟨⟨⟨Z87,Z4056,Z87,Z87⟩,Z1188,(R u121 Z2106 121),(R u121 Z2980 121)⟩,⟨⟨(R u65 Z450 65),Z4153,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1456 21),(R u14 Z2348 14),Z3258⟩,⟨(R u76 Z821 76),(R u101 (R u65 Z1692 65) 101),Z2541,Z3611⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1896 101),Z2770,Z3916⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4077 u96 96),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R (R Z1230 u96 96) u120 120),Z2168,(R u121 Z3038 121)⟩,⟨(R u76 Z501 76),(R u14 Z1510 14),Z2387,Z3325⟩,⟨Z900,Z1757,Z2594,Z3665⟩,⟨(R u21 Z1057 21),(R u101 Z1937 101),Z2824,Z3997⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4021,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1104 85),(R u101 Z1997 101),(R u57 Z2921 57)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4115,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2281 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z674 14),Z1562,(R u79 Z2426 79),Z3449⟩,⟨Z942,(R u100 Z1847 100),(R u60 (R u56 Z2652 56) 60),Z3817⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4041,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1154 u151 151),(R Z2061 u120 120),(R u121 Z2937 121)⟩,⟨⟨Z401,Z4135,Z401,Z401⟩,(R (R Z1364 u28 28) u155 155),(R u14 Z2333 14),Z3211⟩,⟨(R u79 (R Z773 u75 75) 79),Z1614,Z2476,Z3521⟩,⟨Z980,(R u37 Z1878 37),(R u37 (R u21 Z2720 21) 37),Z3901⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4060,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1193,Z2135,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u14 Z466 14),Z4161,(R u14 Z466 14),(R u14 Z466 14)⟩,(R u21 Z1467 21),Z2361,Z3262⟩,⟨(R u21 (R u1 Z847 1) 21),Z1712,Z2560,Z3633⟩,⟨Z1022,Z1905,Z2797,Z3983⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4083,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u57 Z1242 57),Z2183,Z3105⟩,⟨Z532,(R u14 Z1514 14),Z2399,Z3351⟩,⟨Z908,Z1782,(R Z2615 u179 179),Z3689⟩,⟨(R u85 Z1062 85),Z1957,Z2851,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4026,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1108 85),Z2011,(R u57 Z2925 57)⟩,⟨⟨(R u79 Z335 79),Z4119,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1336 u92 92),(R u37 Z2296 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z684 14),(R Z1577 u15 15),Z2435,Z3491⟩,⟨Z946,(R u100 Z1856 100),(R u56 Z2660 56),Z3825⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4045,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1166 85),(R u57 Z2074 57),(R u121 Z2941 121)⟩,⟨⟨Z406,Z4141,Z406,Z406⟩,(R Z1389 u92 92),Z2340,Z3231⟩,⟨(R u14 Z791 14),(R (R Z1630 u64 64) u160 160),(R Z2484 u108 108),Z3546⟩,⟨Z985,(R u37 Z1885 37),(R u101 (R u85 Z2746 85) 101),Z3905⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4066 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u56 Z1197 56),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3010 57)⟩,⟨(R u14 Z478 14),(R u85 Z1488 85),Z2372,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1735 u36 36),(R (R Z2567 u58 58) u178 178),Z3642⟩,⟨(R Z1037 u92 92),(R u37 Z1910 37),(R Z2803 u120 120),(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4087,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1256,(R (R Z2193 u44 44) u171 171),(R u57 Z3117 57)⟩,⟨(R (R u76 (R Z613 u75 75) 76) u108 108),Z1518,Z2411,Z3380⟩,⟨Z923,(R Z1788 u36 36),(R Z2620 u179 179),Z3750⟩,⟨(R u85 Z1068 85),(R u37 Z1961 37),(R Z2856 u120 120),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4014,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1077 21),(R u37 Z1973 37),(R u56 Z2875 56)⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z4092,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u121 Z1277 121),(R (R Z2218 u75 75) u108 108),(R u121 Z3137 121)⟩,⟨Z618,(R (R Z1547 u78 78) u96 96),Z2416,Z3424⟩,⟨Z929,(R u100 Z1800 100),Z2644,Z3757⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4033,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,(R u100 Z2042 100),(R u121 Z2930 121)⟩,⟨⟨Z353,Z4126,Z353,Z353⟩,Z1341,(R u101 Z2317 101),Z3200⟩,⟨(R (R u14 Z692 14) u142 142),(R u79 Z1596 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3500⟩,⟨Z962,(R (R u100 Z1868 100) u108 108),(R u100 Z2683 100),Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4052,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1171 85),(R u121 Z2096 121),(R u121 Z2977 121)⟩,⟨⟨(R Z429 u137 137),Z4148,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1447,(R u14 Z2345 14),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u79 (R u76 Z808 76) 79),(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57),Z3606⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1892 101),(R u56 Z2767 56),Z3911⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4072 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1203,(R Z2165 u108 108),(R u57 Z3015 57)⟩,⟨Z495,Z1504,Z2382,Z3321⟩,⟨Z897,(R u100 Z1753 100),Z2591,Z3651⟩,⟨(R u21 Z1044 21),(R u101 Z1933 101),(R u56 Z2814 56),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4018,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1083 21),(R u101 Z1988 101),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨(R Z270 u5 5),Z4101,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1305,(R Z2222 u75 75),Z3158⟩,⟨(R u79 Z660 79),Z1557,(R u79 Z2421 79),Z3430⟩,⟨Z934,Z1811,(R u56 Z2648 56),Z3773⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4037,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1140 21),(R u100 Z2050 100),(R u121 Z2934 121)⟩,⟨⟨Z386,Z4132,Z386,Z386⟩,Z1358,Z2329,Z3208⟩,⟨(R u79 Z758 79),(R Z1601 u96 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3506⟩,⟨Z970,(R u37 Z1874 37),(R u37 (R u21 Z2710 21) 37),Z3898⟩⟩,⟨⟨⟨Z88,Z4057,Z88,Z88⟩,(R u56 Z1189 56),(R u121 Z2109 121),(R u121 Z2981 121)⟩,⟨⟨(R Z455 u75 75),Z4158,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u21 Z1458 21),(R u14 Z2349 14),Z3259⟩,⟨Z830,(R u101 (R u65 Z1698 65) 101),Z2547,Z3612⟩,⟨Z1016,(R u101 Z1898 101),Z2771,Z3917⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4078 u96 96),(R u76 Z172 76),(R u76 Z172 76)⟩,(R (R Z1232 u96 96) u120 120),(R Z2169 u108 108),(R u121 Z3039 121)⟩,⟨Z505,Z1511,Z2388,Z3326⟩,⟨Z901,Z1758,Z2606,Z3666⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1938 101),Z2832,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4023,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1105 85),(R u101 Z1998 101),(R u57 Z2922 57)⟩,⟨⟨(R u79 Z331 79),Z4116,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2284 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z677 14),Z1566,(R u79 Z2427 79),Z3470⟩,⟨Z943,(R u100 Z1848 100),(R u56 Z2654 56),Z3820⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4042,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1156 85),Z2064,(R u121 Z2938 121)⟩,⟨⟨Z402,Z4136,Z402,Z402⟩,(R (R Z1365 u28 28) u155 155),Z2335,Z3225⟩,⟨(R u79 (R Z775 u75 75) 79),(R (R Z1627 u28 28) u160 160),Z2477,Z3522⟩,⟨Z981,(R u37 Z1879 37),(R u101 (R u85 Z2736 85) 101),Z3902⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4063,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1194,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z469,Z4167,Z469,Z469⟩,(R u85 Z1475 85),Z2366,Z3263⟩,⟨(R u21 (R u1 Z849 1) 21),Z1729,(R (R Z2562 u58 58) u178 178),Z3635⟩,⟨Z1028,(R u37 Z1906 37),Z2798,Z3984⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4084,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u57 Z1245 57),Z2188,(R u57 Z3106 57)⟩,⟨(R (R Z533 u12 12) u15 15),Z1515,(R Z2406 u15 15),Z3357⟩,⟨Z920,Z1784,(R Z2616 u179 179),Z3690⟩,⟨(R u85 Z1064 85),Z1958,Z2852,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4027,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1109 85),(R u56 Z2019 56),(R u57 Z2926 57)⟩,⟨⟨(R u79 Z343 79),Z4122,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1337 u92 92),(R Z2299 u173 173),Z3187⟩,⟨(R u14 Z687 14),(R Z1579 u15 15),Z2437,Z3493⟩,⟨Z954,(R u100 Z1857 100),(R u60 Z2662 60),Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4048,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1167 85),(R u57 Z2076 57),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z408 1),Z4142,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1390 u75 75) u92 92),Z2341,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u14 Z792 14),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2485,Z3557⟩,⟨Z988,(R u37 (R Z1888 u5 5) 37),Z2753,Z3907⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4068 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1199,Z2150,(R u57 Z3011 57)⟩,⟨Z479,Z1496,(R Z2377 u78 78),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1749 100),Z2586,Z3644⟩,⟨Z1038,(R u37 Z1911 37),Z2806,(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4088,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u121 Z1265 121),(R (R Z2194 u44 44) u171 171),(R u57 Z3118 57)⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R u14 Z1519 14),(R u79 Z2412 79),Z3384⟩,⟨Z924,(R u100 Z1796 100),Z2639,Z3752⟩,⟨(R u85 Z1069 85),(R u37 Z1969 37),(R u56 Z2862 56),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4015,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1078 21),(R u101 Z1985 101),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨(R u100 Z186 100),Z4094,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u121 Z1280 121),(R (R Z2219 u75 75) u108 108),(R u121 Z3138 121)⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z1550 u78 78) u96 96),(R u79 Z2417 79),Z3425⟩,⟨Z930,(R u100 Z1801 100),Z2645,Z3765⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4034,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1130 21),(R u100 Z2044 100),(R u121 Z2931 121)⟩,⟨⟨Z369,Z4127,Z369,Z369⟩,Z1352,(R u101 Z2320 101),Z3205⟩,⟨(R (R u14 Z693 14) u142 142),Z1597,(R (R Z2457 u44 44) u176 176),Z3501⟩,⟨Z967,(R (R u100 Z1869 100) u108 108),(R u100 Z2689 100),Z3870⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4054,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1182,(R u121 Z2100 121),(R u121 Z2978 121)⟩,⟨⟨(R u65 Z437 65),Z4149,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1449 21),Z2346,Z3245⟩,⟨(R u79 (R u76 Z810 76) 79),(R u37 (R u1 Z1677 1) 37),Z2511,Z3608⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1894 101),(R u56 Z2768 56),Z3912⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z4073 u96 96),(R Z139 u75 75),(R Z139 u75 75)⟩,Z1220,(R Z2166 u108 108),(R u121 Z3036 121)⟩,⟨(R u76 Z499 76),(R u14 Z1506 14),Z2383,Z3322⟩,⟨Z898,(R u100 Z1754 100),Z2592,Z3661⟩,⟨(R u21 Z1046 21),(R u101 Z1934 101),(R u56 Z2815 56),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4019 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1085 21),(R u101 Z1995 101),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4102,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2276,Z3166⟩,⟨(R (R Z669 u69 69) u78 78),Z1558,(R u79 Z2424 79),Z3445⟩,⟨Z936,Z1817,(R u60 Z2649 60),Z3774⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4039,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1142 21),Z2052,(R u121 Z2935 121)⟩,⟨⟨Z399,Z4133,Z399,Z399⟩,(R (R Z1362 u28 28) u155 155),Z2330,Z3209⟩,⟨(R u79 Z760 79),Z1608,Z2465,Z3517⟩,⟨Z971,(R u37 Z1875 37),(R u37 (R u21 Z2716 21) 37),Z3899⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4058,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1190,Z2112,(R u121 Z2982 121)⟩,⟨⟨Z459,Z4159,Z459,Z459⟩,(R u21 Z1461 21),Z2356,Z3260⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1703 65) 101),Z2548,Z3613⟩,⟨Z1019,(R u101 Z1901 101),Z2778,Z3981⟩⟩,⟨⟨⟨Z173,Z4081,Z173,Z173⟩,Z1235,Z2170,(R u121 Z3040 121)⟩,⟨(R Z510 u78 78),(R u14 Z1512 14),Z2390,Z3327⟩,⟨Z903,Z1763,Z2610,Z3668⟩,⟨(R u85 Z1060 85),(R u101 Z1939 101),Z2849,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4024,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1106 85),(R u101 Z2000 101),(R u57 Z2923 57)⟩,⟨⟨Z333,Z4117,Z333,Z333⟩,Z1322,(R u37 Z2287 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z681 14),Z1571,(R u79 Z2428 79),Z3488⟩,⟨Z944,(R u100 Z1850 100),(R u60 Z2656 60),Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4043,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1157 85),(R u57 Z2067 57),(R u121 Z2939 121)⟩,⟨⟨Z403,Z4139,Z403,Z403⟩,(R (R Z1366 u28 28) u155 155),(R u14 Z2336 14),Z3227⟩,⟨(R u79 (R Z776 u75 75) 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2482 u108 108),Z3524⟩,⟨Z982,(R u37 Z1880 37),(R u101 (R u85 Z2742 85) 101),(R Z3903 u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4064,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u56 Z1195 56),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u14 Z476 14),(R u85 Z1481 85),Z2367,Z3293⟩,⟨(R u85 (R u65 Z862 65) 85),Z1732,(R (R Z2563 u58 58) u178 178),Z3639⟩,⟨Z1031,(R u37 Z1907 37),Z2799,Z3985⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4085,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u57 Z1248 57),(R (R Z2191 u44 44) u171 171),(R u57 Z3111 57)⟩,⟨(R (R Z534 u12 12) u15 15),(R u14 Z1516 14),(R Z2408 u15 15),Z3359⟩,⟨Z921,Z1785,(R Z2618 u179 179),Z3694⟩,⟨(R u85 Z1065 85),(R u37 Z1959 37),(R Z2853 u120 120),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4028,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1110 85),(R u56 Z2025 56),(R u57 Z2927 57)⟩,⟨⟨(R u79 Z344 79),Z4123,(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1338 u92 92),(R u101 Z2304 101),Z3192⟩,⟨(R u14 Z688 14),(R u79 Z1591 79),Z2439,Z3495⟩,⟨Z956,(R (R u100 Z1865 100) u108 108),(R u60 (R u56 Z2665 56) 60),Z3865⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4049,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1168 85),(R u57 Z2080 57),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z414 1),Z4143,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1391 u75 75) u92 92),(R u14 Z2342 14),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u14 Z793 14),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2486 u108 108),Z3559⟩,⟨Z989,(R u101 Z1889 101),(R u56 Z2764 56),Z3908⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4069 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u56 Z1200 56),Z2152,(R u57 Z3012 57)⟩,⟨(R Z483 u12 12),Z1500,(R Z2378 u78 78),Z3317⟩,⟨Z883,(R u100 Z1750 100),Z2588,Z3645⟩,⟨(R Z1039 u92 92),(R u37 Z1912 37),(R u56 Z2811 56),Z3989⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4089,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u121 Z1268 121),(R (R Z2195 u44 44) u171 171),(R u57 Z3124 57)⟩,⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R u14 Z1520 14),Z2413,Z3385⟩,⟨Z925,(R u100 Z1797 100),Z2641,Z3754⟩,⟨(R u85 Z1073 85),(R u37 Z1970 37),(R u56 Z2863 56),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4016,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1080 21),(R u101 Z1986 101),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4099,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1288,(R (R Z2220 u75 75) u108 108),(R u121 Z3143 121)⟩,⟨(R u79 Z656 79),Z1553,(R u79 Z2418 79),Z3427⟩,⟨Z932,Z1808,Z2646,Z3767⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4035 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1131 21),Z2046,(R u121 Z2932 121)⟩,⟨⟨Z370,Z4128,Z370,Z370⟩,Z1353,(R u101 Z2322 101),Z3206⟩,⟨(R (R u14 Z695 14) u142 142),(R u79 Z1598 79),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3503⟩,⟨Z968,(R (R u100 Z1870 100) u108 108),(R (R Z2695 u120 120) u124 124),Z3871⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4055,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1187,(R u121 Z2102 121),(R u121 Z2979 121)⟩,⟨⟨(R u65 Z441 65),Z4152,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1452 21),(R u14 Z2347 14),Z3252⟩,⟨(R u79 Z812 79),(R u37 (R u1 Z1678 1) 37),(R u121 Z2516 121),Z3610⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1895 101),(R u56 Z2769 56),Z3913⟩⟩,⟨⟨⟨Z141,(R Z4074 u96 96),Z141,Z141⟩,(R Z1229 u96 96),(R Z2167 u108 108),(R u121 Z3037 121)⟩,⟨(R u76 Z500 76),Z1507,Z2385,Z3323⟩,⟨Z899,Z1755,Z2593,Z3663⟩,⟨(R u21 Z1050 21),(R u101 Z1936 101),Z2823,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4020,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1103 85),(R u101 Z1996 101),(R u57 Z2919 57)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4114,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3178⟩,⟨(R u14 Z672 14),Z1560,Z2425,Z3446⟩,⟨Z941,(R u100 Z1845 100),Z2651,Z3816⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4040,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1144 21),(R u100 Z2055 100),(R u121 Z2936 121)⟩,⟨⟨Z400,Z4134,Z400,Z400⟩,(R (R Z1363 u28 28) u155 155),Z2332,Z3210⟩,⟨(R u79 (R Z772 u75 75) 79),Z1609,Z2470,Z3519⟩,⟨Z972,(R u37 Z1876 37),(R u37 (R u21 Z2719 21) 37),Z3900⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4059,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u56 Z1191 56),Z2117,Z2999⟩,⟨⟨(R u14 Z465 14),Z4160,(R u14 Z465 14),(R u14 Z465 14)⟩,(R u21 Z1462 21),Z2358,Z3261⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1704 65) 101),Z2551,Z3632⟩,⟨Z1021,(R u101 (R Z1904 u69 69) 101),Z2796,Z3982⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4082,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u57 Z1239 57),Z2181,(R u121 Z3041 121)⟩,⟨Z528,Z1513,Z2394,Z3328⟩,⟨Z906,Z1765,Z2613,Z3670⟩,⟨(R u85 Z1061 85),(R u101 Z1940 101),Z2850,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4025,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1107 85),Z2009,(R u57 Z2924 57)⟩,⟨⟨(R u79 Z334 79),Z4118,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1335 u92 92),(R u37 Z2290 37),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u14 Z683 14),(R Z1574 u15 15),Z2429,Z3489⟩,⟨Z945,(R u100 Z1854 100),(R u60 (R u56 Z2658 56) 60),Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4044,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1159 85),(R u57 Z2070 57),(R u121 Z2940 121)⟩,⟨⟨Z404,Z4140,Z404,Z404⟩,(R (R Z1388 u75 75) u92 92),(R u14 Z2339 14),Z3228⟩,⟨Z777,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2483 u108 108),Z3525⟩,⟨Z983,(R u37 Z1882 37),(R u101 (R u85 Z2745 85) 101),Z3904⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4065 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1196,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u14 Z477 14),(R u85 Z1487 85),Z2369,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1734 u36 36),(R (R Z2565 u58 58) u178 178),Z3641⟩,⟨(R Z1036 u92 92),(R u37 Z1908 37),(R Z2802 u120 120),Z3986⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4086,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u57 Z1251 57),(R (R Z2192 u44 44) u171 171),(R u57 Z3112 57)⟩,⟨(R (R u76 (R Z612 u75 75) 76) u92 92),(R u14 Z1517 14),Z2409,Z3372⟩,⟨Z922,(R Z1787 u36 36),(R Z2619 u179 179),Z3703⟩,⟨(R u85 Z1066 85),(R u37 Z1960 37),(R Z2855 u120 120),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4029,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1111 85),(R u56 Z2031 56),(R u57 Z2928 57)⟩,⟨⟨(R u79 Z346 79),Z4124,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1339,(R u101 Z2307 101),Z3198⟩,⟨(R u14 Z689 14),Z1592,Z2444,Z3496⟩,⟨Z957,(R (R u100 Z1866 100) u108 108),(R u100 Z2676 100),Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4050 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1169 85),Z2086,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z415 1),Z4146,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1392 u75 75) u92 92),Z2343,(R (R Z3234 u64 64) u191 191)⟩,⟨Z797,Z1659,(R Z2487 u108 108),Z3560⟩,⟨Z990,(R u101 Z1890 101),(R u56 Z2765 56),Z3909⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4070 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u56 Z1201 56),Z2161,(R u57 Z3013 57)⟩,⟨(R u76 Z488 76),Z1501,(R Z2379 u78 78),Z3318⟩,⟨Z894,(R u100 Z1751 100),Z2589,Z3647⟩,⟨(R Z1040 u92 92),(R u37 Z1913 37),(R u56 Z2812 56),Z3990⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4090,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u121 Z1271 121),Z2207,Z3129⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),Z1533,Z2414,Z3412⟩,⟨Z927,(R u100 Z1798 100),Z2642,Z3755⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1971 37),(R u56 Z2869 56),Z4008⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
