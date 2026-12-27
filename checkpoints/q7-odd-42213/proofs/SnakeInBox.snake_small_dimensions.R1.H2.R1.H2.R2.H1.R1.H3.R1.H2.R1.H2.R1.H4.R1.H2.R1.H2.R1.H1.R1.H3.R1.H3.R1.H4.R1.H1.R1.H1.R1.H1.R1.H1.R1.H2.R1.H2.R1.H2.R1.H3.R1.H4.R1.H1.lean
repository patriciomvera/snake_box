import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s2742652 : Store4 := (node (node (node (node (node (lf 57349) (lf 1384601) (lf 136905372803303) (lf 126453501706256)) (node (lf 13892722831) (lf 127557309087880) (lf 141303419347153) (lf 13892722831)) (node (lf 1318945) (lf 1761491) (lf 69827176546366) (lf 1318945)) (node (lf 11879686285) (lf 123710025162959) (lf 3326257) (lf 11879686285))) (node (node (lf 10000375941) (lf 139100906021045) (lf 68727060930605) (lf 1376296)) (node (lf 10134659219) (lf 7315628109) (lf 2023651) (lf 10134659219)) (node (lf 55528088969221) (lf 51682885648406) (lf 141304224751857) (lf 55528088969221)) (node (lf 7449600047) (lf 53332555735073) (lf 3342661) (lf 7449600047))) (node (node (lf 10134560903) (lf 1564833) (lf 69826572574823) (lf 126455917625396)) (node (lf 1677910035) (lf 14027448519) (lf 140754200477928) (lf 1677910035)) (node (lf 6912598055) (lf 14967087323) (lf 3326211) (lf 6912598055)) (node (lf 11879686289) (lf 15504023779) (lf 3277139) (lf 11879686289))) (node (node (lf 9731907717) (lf 1468220762757849094) (lf 140203773452463) (lf 131956697071716)) (node (lf 18143619768329) (lf 15101206735) (lf 68727664902204) (lf 18143619768329)) (node (lf 8560081976655523119240) (lf 16980353229) (lf 3227941) (lf 8560081976655523119240)) (node (lf 32988906012692) (lf 61029808365639) (lf 3342701) (lf 32988906012692)))) (node (node (node (lf 9798992004) (lf 4228358203) (lf 136905372803301) (lf 139647641436176)) (node (lf 2951695233922430500872) (lf 745551) (lf 8892402629997261095088) (lf 2951695233922430500872)) (node (lf 1319065) (lf 14698569875) (lf 9445881521099734106302) (lf 1319065)) (node (lf 15906218149) (lf 17114603743) (lf 3277117) (lf 15906218149))) (node (node (lf 13221666949) (lf 1564735) (lf 139104396091621) (lf 1867876)) (node (lf 1220629) (lf 14832738501) (lf 2056403) (lf 1220629)) (node (lf 125906229469349) (lf 999917328870719638) (lf 141303956250849) (lf 125906229469349)) (node (lf 16040452239) (lf 436900847076114464) (lf 3342663) (lf 16040452239))) (node (node (lf 13355901063) (lf 1153025970829394080) (lf 69826572574767) (lf 125358687682646)) (node (lf 5838675991) (lf 14966972615) (lf 8389615675) (lf 5838675991)) (node (lf 95668787273862) (lf 9224371956933029675162) (lf 3195149) (lf 95668787273862)) (node (lf 16174686353) (lf 59930162520101) (lf 3293533) (lf 16174686353))) (node (node (lf 11342585993) (lf 15503843527) (lf 1080995317645164718) (lf 131956831289446)) (node (lf 17593863946248) (lf 15101206733) (lf 139104127525053) (lf 17593863946248)) (node (lf 1433773) (lf 69825498701915) (lf 3309863) (lf 1433773)) (node (lf 12148056213) (lf 60480052543526) (lf 3285391) (lf 12148056213)))) (node (node (node (lf 4630585349) (lf 4501284810151336230938) (lf 16712081641) (lf 117657945423896)) (node (lf 7674638256168252850312) (lf 1794255) (lf 1007715) (lf 7674638256168252850312)) (node (lf 10805780625) (lf 14765670548) (lf 9408965512754617893054) (lf 10805780625)) (node (lf 3288719399) (lf 14967038159) (lf 3277119) (lf 3288719399))) (node (node (lf 2617319431) (lf 1564859) (lf 139104396091565) (lf 2064508)) (node (lf 1243022085866012676) (lf 15906480269) (lf 1126035161941164210) (lf 1243022085866012676)) (node (lf 810742502202318980) (lf 9076798001593970114710) (lf 9482770506747171700960) (lf 810742502202318980)) (node (lf 26941055115281) (lf 123710025212065) (lf 3260747) (lf 26941055115281))) (node (node (lf 22541666164743) (lf 15369609413) (lf 13503521126143398363182) (lf 138552827412566)) (node (lf 10268893319) (lf 16040714383) (lf 16980599003) (lf 10268893319)) (node (lf 22542605918217) (lf 1567305453124927564) (lf 3178773) (lf 22542605918217)) (node (lf 3557187603) (lf 55531914428452) (lf 3277151) (lf 3557187603))) (node (node (lf 1207006484530044932) (lf 15503777927) (lf 62129856946225) (lf 136355548954736)) (node (lf 720660063086346376) (lf 16175079633) (lf 1139548160517701820) (lf 720660063086346376)) (node (lf 1417261) (lf 69825364451415) (lf 3260715) (lf 1417261)) (node (lf 4228177943) (lf 9076870068535266394278) (lf 3187075) (lf 4228177943)))) (node (node (node (lf 2508919334607006007301) (lf 1423171021246464044) (lf 68727060930661) (lf 131951596797976)) (node (lf 3422724115) (lf 6241787981) (lf 811059) (lf 3422724115)) (node (lf 29140078370853) (lf 1761367) (lf 17249067257) (lf 29140078370853)) (node (lf 4228243495) (lf 1843297) (lf 3178821) (lf 4228243495))) (node (node (lf 2617434119) (lf 2089151) (lf 1135039063399366828) (lf 136350717116456)) (node (lf 12147957909) (lf 6375989319) (lf 17114783975) (lf 12147957909)) (node (lf 56628003282983) (lf 6241869851) (lf 3227907) (lf 56628003282983)) (node (lf 11216124826914795126800) (lf 1153045214430625952) (lf 3211601) (lf 11216124826914795126800))) (node (node (lf 9740061023700435124228) (lf 15369543813) (lf 140203907735759) (lf 131956428636256)) (node (lf 14429642887) (lf 62128917192781) (lf 2072701) (lf 14429642887)) (node (lf 22542538801160) (lf 16980353243) (lf 3244315) (lf 22542538801160)) (node (lf 12148170899) (lf 1044961022799544484) (lf 3178861) (lf 12148170899))) (node (node (lf 1216014783430647814) (lf 127557309087940) (lf 62129789599792) (lf 139654620758136)) (node (lf 999887088542466190) (lf 1728595) (lf 69827243663423) (lf 999887088542466190)) (node (lf 4094009381) (lf 12913288357382577635406) (lf 3211569) (lf 4094009381)) (node (lf 4161060886) (lf 9076870067985174806694) (lf 92368640737296) (lf 4161060886))))) (node (node (node (node (lf 141838207991812) (lf 2039977) (lf 16175145191) (lf 131951059927056)) (node (lf 113811198713999) (lf 127557309071496) (lf 132507057660081) (lf 113811198713999)) (node (lf 53328528744465) (lf 1794259) (lf 69827176415294) (lf 53328528744465)) (node (lf 15906250925) (lf 15101321431) (lf 3178813) (lf 15906250925))) (node (node (lf 11074117765) (lf 16980091061) (lf 68726792429645) (lf 1474612)) (node (lf 10403094675) (lf 6241755149) (lf 2023635) (lf 10403094675)) (node (lf 55528894341157) (lf 47834259308566) (lf 17249050873) (lf 55528894341157)) (node (lf 4058562945784431820814) (lf 53332622934096) (lf 3211591) (lf 4058562945784431820814))) (node (node (lf 11208302727) (lf 2105535) (lf 62129856897103) (lf 131953475846196)) (node (lf 47830433718291) (lf 14966989007) (lf 2056315) (lf 47830433718291)) (node (lf 6912532487) (lf 16846135515) (lf 3350935) (lf 6912532487)) (node (lf 16174686381) (lf 15436906723) (lf 3342675) (lf 16174686381))) (node (node (lf 10268778629) (lf 1468229558850871302) (lf 131407143362735) (lf 136354743648356)) (node (lf 18143619751945) (lf 16174948559) (lf 68727664771132) (lf 18143619751945)) (node (lf 483373) (lf 1135030266232520908) (lf 3309861) (lf 483373)) (node (lf 29140413874196) (lf 56631493189671) (lf 3162479) (lf 29140413874196)))) (node (node (node (lf 1089541) (lf 4094124083) (lf 16175145189) (lf 1245208)) (node (lf 7674566190327676371080) (lf 181425459019852) (lf 9445818464107209818288) (lf 7674566190327676371080)) (node (lf 1319057) (lf 14832787605) (lf 9445881521099733975230) (lf 1319057)) (node (lf 15906349229) (lf 14967070935) (lf 3326269) (lf 15906349229))) (node (node (lf 13221798021) (lf 8523341883) (lf 132507057823949) (lf 1884262)) (node (lf 29138736029715) (lf 15906480325) (lf 2056371) (lf 29138736029715)) (node (lf 125906229502117) (lf 1108007568553951382) (lf 17249018097) (lf 125906229502117)) (node (lf 1450033) (lf 53332622835744) (lf 3162443) (lf 1450033))) (node (node (lf 13356032135) (lf 1613893) (lf 69826438291503) (lf 126458199326806)) (node (lf 5838659603) (lf 16040714439) (lf 8523833435) (lf 5838659603)) (node (lf 126455515512999) (lf 1810525) (lf 3260685) (lf 126455515512999)) (node (lf 1466419) (lf 55531981545509) (lf 3342685) (lf 1466419))) (node (node (lf 11342651529) (lf 13893165191) (lf 1144046262788145326) (lf 136354877866086)) (node (lf 17593863929864) (lf 16174948557) (lf 1153060609606910172) (lf 17593863929864)) (node (lf 1532077) (lf 53332690001999) (lf 3162411) (lf 1532077)) (node (lf 846776247694688404) (lf 56631426072614) (lf 3309935) (lf 846776247694688404)))) (node (node (node (lf 2483200005) (lf 1548349) (lf 16175145129) (lf 123155503644696)) (node (lf 7674638256168252833928) (lf 14631420108) (lf 1007699) (lf 7674638256168252833928)) (node (lf 15100813465) (lf 14094467220) (lf 141304359002353) (lf 15100813465)) (node (lf 4228259887) (lf 17114587351) (lf 3309887) (lf 4228259887))) (node (node (lf 4764803079) (lf 17114325179) (lf 132507057627309) (lf 2080894)) (node (lf 10268876947) (lf 8707854109071898083468) (lf 17114800375) (lf 10268876947)) (node (lf 1026915284316102788) (lf 6376104027) (lf 3162371) (lf 1026915284316102788)) (node (lf 62125695672361) (lf 1013431976714698912) (lf 3293515) (lf 62125695672361))) (node (node (lf 22541666164741) (lf 1876165) (lf 13503584176538181550126) (lf 139652339056726)) (node (lf 14429659287) (lf 1712209) (lf 16980598971) (lf 14429659287)) (node (lf 26940786663433) (lf 1567320846287716428) (lf 3227925) (lf 26940786663433)) (node (lf 483379) (lf 59380406452260) (lf 3318163) (lf 483379))) (node (node (lf 94567664820356) (lf 127007486173319) (lf 62129856716849) (lf 138554572243056)) (node (lf 155037179535378) (lf 15101206673) (lf 1153060608667254972) (lf 155037179535378)) (node (lf 3288703013) (lf 69825364418639) (lf 3309867) (lf 3288703013)) (node (lf 4161159206) (lf 8781695141208057757862) (lf 3219847) (lf 4161159206)))) (node (node (node (lf 9463472261) (lf 1423205656064114732) (lf 62129722662989) (lf 136349643374616)) (node (lf 5570207763) (lf 7315529805) (lf 679987) (lf 5570207763)) (node (lf 55528357437477) (lf 52232641470487) (lf 141304358904033) (lf 55528357437477)) (node (lf 3154436111) (lf 53332690051153) (lf 3195205) (lf 3154436111))) (node (node (lf 4764917767) (lf 17114325179) (lf 1080994217999302828) (lf 139649252048936)) (node (lf 12147925125) (lf 7449731143) (lf 17114783959) (lf 12147925125)) (node (lf 2751782919) (lf 6376087635) (lf 3252619) (lf 2751782919)) (node (lf 97318524493969) (lf 1859683) (lf 3293521) (lf 97318524493969))) (node (node (lf 9731907719) (lf 1630279) (lf 140203907735727) (lf 136354475212896)) (node (lf 1253401) (lf 53331750395921) (lf 68727732019293) (lf 1253401)) (node (lf 26391030841352) (lf 15101305037) (lf 3244321) (lf 26391030841352)) (node (lf 1482805) (lf 1062975421309026468) (lf 3195245) (lf 1482805))) (node (node (lf 9731956871) (lf 114362498449544) (lf 62129655382064) (lf 139654889193596)) (node (lf 999903581619568782) (lf 6107619411) (lf 69827243532351) (lf 999903581619568782)) (node (lf 7315234853) (lf 123710025195735) (lf 3244337) (lf 7315234853)) (node (lf 1482921) (lf 132506789404901) (lf 98965710602256) (lf 1482921))))) (node (node (node (node (lf 1106053) (lf 2039961) (lf 16712016103) (lf 136349106503696)) (node (lf 11745222791) (lf 647245) (lf 9445818464107210014928) (lf 11745222791)) (node (lf 158336117121040) (lf 1728659) (lf 69826371108926) (lf 158336117121040)) (node (lf 12684992677) (lf 140202833862863) (lf 3195197) (lf 12684992677))) (node (node (lf 13221601413) (lf 16980091053) (lf 68726792429613) (lf 1753174)) (node (lf 10403111059) (lf 14832771277) (lf 2023603) (lf 10403111059)) (node (lf 55528894275589) (lf 51682885550102) (lf 17249050865) (lf 55528894275589)) (node (lf 11879702671) (lf 436900847076114464) (lf 3227975) (lf 11879702671))) (node (node (lf 13355786375) (lf 1548465) (lf 62129856897071) (lf 139650057355316)) (node (lf 1677910023) (lf 16040730831) (lf 8523849851) (lf 1677910023)) (node (lf 10847144907794660253702) (lf 14832853147) (lf 3178761) (lf 10847144907794660253702)) (node (lf 11879653521) (lf 1876069) (lf 3178845) (lf 11879653521))) (node (node (lf 11342520453) (lf 1468229559387742214) (lf 140203773255855) (lf 138553766936676)) (node (lf 17593863946260) (lf 14027448465) (lf 68726725247036) (lf 17593863946260)) (node (lf 483375) (lf 1826911) (lf 3211559) (lf 483375)) (node (lf 32988905898004) (lf 61029808136231) (lf 3211631) (lf 32988905898004)))) (node (node (node (lf 1409359877) (lf 8254890043) (lf 16712016101) (lf 92369177608216)) (node (lf 7674638247921714299016) (lf 1695949) (lf 9445818464106941382832) (lf 7674638247921714299016)) (node (lf 15100813457) (lf 14832672917) (lf 9445881521099197104318) (lf 15100813457)) (node (lf 15906218125) (lf 17114587355) (lf 3211583) (lf 15906218125))) (node (node (lf 7231862348606289805445) (lf 8523341871) (lf 132507057823917) (lf 1966192)) (node (lf 29138736029701) (lf 15906611405) (lf 1859795) (lf 29138736029701)) (node (lf 125905692565637) (lf 1108003719927611542) (lf 17249018081) (lf 125905692565637)) (node (lf 26941189333009) (lf 53332488618016) (lf 3195211) (lf 26941189333009))) (node (node (lf 7305658333200028598407) (lf 178125984538628) (lf 13503584177088541540430) (lf 131955757547606)) (node (lf 5838659591) (lf 16040845519) (lf 8523833403) (lf 5838659591)) (node (lf 1384489) (lf 68725987057755) (lf 3162383) (lf 1384489)) (node (lf 434227) (lf 59380406698052) (lf 3162463) (lf 434227))) (node (node (lf 6198790635083801870468) (lf 15503909063) (lf 1144045712428351662) (lf 138553901154406)) (node (lf 10268893333) (lf 14027432081) (lf 1153060609606910140) (lf 10268893333)) (node (lf 1532079) (lf 69825498701911) (lf 3195179) (lf 1532079)) (node (lf 4228276247) (lf 60480052314150) (lf 3342703) (lf 4228276247)))) (node (node (node (lf 4630683653) (lf 68723570860085) (lf 9150666052579048063144) (lf 125354526933016)) (node (lf 1543675923) (lf 1679437) (lf 1007667) (lf 1543675923)) (node (lf 15100813457) (lf 120960373522580) (lf 17249067261) (lf 15100813457)) (node (lf 3288719375) (lf 17114587343) (lf 3326271) (lf 3288719375))) (node (node (lf 1543626759) (lf 1564847) (lf 139104127590605) (lf 117659019165736)) (node (lf 12147925139) (lf 6376005711) (lf 16712130791) (lf 12147925139)) (node (lf 1368103) (lf 6241869907) (lf 3187075) (lf 1368103)) (node (lf 62125695639569) (lf 1153045214564941984) (lf 3342667) (lf 62125695639569))) (node (node (lf 22541666230281) (lf 1613957) (lf 140203907735783) (lf 125359358771296)) (node (lf 118207768879239) (lf 62128917192783) (lf 17114816731) (lf 118207768879239)) (node (lf 26940786647049) (lf 15101305051) (lf 3277077) (lf 26940786647049)) (node (lf 417811) (lf 1062977070778040516) (lf 3309923) (lf 417811))) (node (node (lf 112161729912964) (lf 1035945575865442438) (lf 62129789829200) (lf 139654083887216)) (node (lf 119859250946194) (lf 16174948497) (lf 2089087) (lf 119859250946194)) (node (lf 4094042157) (lf 12913153249393756520526) (lf 3326251) (lf 4094042157)) (node (lf 4161159190) (lf 9076843046387410583718) (lf 83572547584016) (lf 4161159190)))) (node (node (node (lf 10000343173) (lf 1423205656064065580) (lf 62129722662957) (lf 138548666662936)) (node (lf 5570224147) (lf 6241755205) (lf 67076786634802) (lf 5570224147)) (node (lf 29139809902597) (lf 52232641372183) (lf 17249067249) (lf 29139809902597)) (node (lf 7449468967) (lf 53332690051105) (lf 3227973) (lf 7449468967))) (node (node (lf 4765048839) (lf 17114325167) (lf 1135039063399170220) (lf 123157382692916)) (node (lf 810731505810817156) (lf 7449862223) (lf 16577781975) (lf 810731505810817156)) (node (lf 6912548903) (lf 8255168603) (lf 3260675) (lf 6912548903)) (node (lf 11879702673) (lf 6913040483) (lf 3162451) (lf 11879702673))) (node (node (lf 10268778631) (lf 56630687948871) (lf 132507191861423) (lf 139653010145376)) (node (lf 18143619768341) (lf 62128917192721) (lf 68726792364093) (lf 18143619768341)) (node (lf 26391030824968) (lf 16980386013) (lf 3326241) (lf 26391030824968)) (node (lf 33538661720085) (lf 1062977070777794724) (lf 3244397) (lf 33538661720085))) (node (node (lf 113809185431687) (lf 1044949476048404616) (lf 141303419363537) (lf 113809185431687)) (node (lf 999903581619536014) (lf 5839151123) (lf 69826438225983) (lf 999903581619536014)) (node (lf 7315365933) (lf 140202833862875) (lf 3260721) (lf 7315365933)) (node (lf 1482905) (lf 136904835916005) (lf 117657408552976) (lf 1482905))))) (node (node (node (node (lf 1204359) (lf 136351522816152) (lf 15638257833) (lf 138548129792016)) (node (lf 2951623176328392572936) (lf 745549) (lf 9445818464107210014896) (lf 2951623176328392572936)) (node (lf 10805780625) (lf 14698602707) (lf 9445881521099734106334) (lf 10805780625)) (node (lf 11611185293) (lf 15101321423) (lf 3244349) (lf 11611185293))) (node (node (lf 11074183301) (lf 139100905971885) (lf 13429788193594314162220) (lf 1835104)) (node (lf 14161240211) (lf 15906513101) (lf 2056419) (lf 14161240211)) (node (lf 10773348923201055662084) (lf 1108007568553951430) (lf 17249050849) (lf 10773348923201055662084)) (node (lf 16040452263) (lf 53332622934048) (lf 3293511) (lf 16040452263))) (node (node (lf 13355835527) (lf 2105521) (lf 69826572574799) (lf 123159664394326)) (node (lf 47830433718279) (lf 14027448463) (lf 8389615707) (lf 47830433718279)) (node (lf 127005338427527) (lf 14967070875) (lf 3178765) (lf 127005338427527)) (node (lf 16174686377) (lf 59930162520133) (lf 3277149) (lf 16174686377))) (node (node (lf 10268844169) (lf 14430101703) (lf 1144046262788341966) (lf 139653278580836)) (node (lf 13745371906056) (lf 132506252353743) (lf 141304224768221) (lf 13745371906056)) (node (lf 163831125229612) (lf 53332690034775) (lf 3227943) (lf 163831125229612)) (node (lf 12148170901) (lf 60480052543558) (lf 3244399) (lf 12148170901)))) (node (node (node (lf 2483101701) (lf 4228341811) (lf 15638241449) (lf 98966247473176)) (node (lf 7674638256168252850316) (lf 1794253) (lf 9445818463007429755056) (lf 7674638256168252850316)) (node (lf 1843361) (lf 14765670596) (lf 9445881518900173848766) (lf 1843361)) (node (lf 1433647) (lf 140202699579599) (lf 3244351) (lf 1433647))) (node (node (lf 1105927) (lf 1432213954964701230) (lf 139104396091597) (lf 2031736)) (node (lf 1243006692703223812) (lf 14832738445) (lf 1728691) (lf 1243006692703223812)) (node (lf 125906229436549) (lf 1108007568553853078) (lf 17248952545) (lf 125906229436549)) (node (lf 62125695688745) (lf 141302345490653) (lf 3244363) (lf 62125695688745))) (node (node (lf 1122313) (lf 1679557) (lf 13503584177088541540398) (lf 136353804124246)) (node (lf 10268893331) (lf 14966972559) (lf 17114833147) (lf 10268893331)) (node (lf 26940786663461) (lf 68725987057741) (lf 3211535) (lf 26940786663461)) (node (lf 3959857203) (lf 59380406698020) (lf 3211615) (lf 3959857203))) (node (node (lf 1207006484530069517) (lf 14430036103) (lf 1974385) (lf 139653412798566)) (node (lf 10805780629) (lf 132506252353741) (lf 1153060609606779068) (lf 10805780629)) (node (lf 12483674284) (lf 69825498701903) (lf 3244331) (lf 12483674284)) (node (lf 3422871575) (lf 9076870068535266394310) (lf 3252619) (lf 3422871575)))) (node (node (node (lf 4630814725) (lf 68723570810925) (lf 1941613) (lf 126454038577176)) (node (lf 1812111379) (lf 5436448837) (lf 811091) (lf 1812111379)) (node (lf 1351717) (lf 14765555860) (lf 141304358969585) (lf 1351717)) (node (lf 7449485359) (lf 9371954918371161194702) (lf 3350935) (lf 7449485359))) (node (node (lf 2617368583) (lf 17114325167) (lf 139104127590573) (lf 131952670539816)) (node (lf 10268876933) (lf 7449747535) (lf 16712130775) (lf 10268876933)) (node (lf 3154452519) (lf 8255152219) (lf 3195139) (lf 3154452519)) (node (lf 11216124826914795126824) (lf 1153045214564843680) (lf 3178833) (lf 11216124826914795126824))) (node (node (lf 9739988966106397196292) (lf 15369543813) (lf 132507192058031) (lf 126458870415456)) (node (lf 14429642899) (lf 53331750412305) (lf 17114816699) (lf 14429642899)) (node (lf 26391030841380) (lf 139103322218715) (lf 3195163) (lf 26391030841380)) (node (lf 12550840499) (lf 1062977070778040484) (lf 3342691) (lf 12550840499))) (node (node (lf 1215997189231337478) (lf 14027382921) (lf 62129789829168) (lf 138555109113976)) (node (lf 855771900466610318) (lf 8855446076609906966672) (lf 69827243663455) (lf 855771900466610318)) (node (lf 7315267629) (lf 12913288357932669026382) (lf 3178801) (lf 7315267629)) (node (lf 3355754518) (lf 9076870068535266164902) (lf 1179664) (lf 3355754518)))) (node (node (node (lf 11074084997) (lf 16980091067) (lf 68727060930637) (lf 139648178307096)) (node (lf 3025491222364862709779) (lf 7315497029) (lf 2056439) (lf 3025491222364862709779)) (node (lf 55528894308389) (lf 51682885648454) (lf 17249067233) (lf 55528894308389)) (node (lf 4228243471) (lf 53332689952801) (lf 3260741) (lf 4228243471))) (node (node (lf 9597689991) (lf 1564849) (lf 1957999) (lf 125356405981236)) (node (lf 1237015) (lf 4058707078566841466894) (lf 2039929) (lf 1237015)) (node (lf 56627600613383) (lf 4501428942933745877018) (lf 3293443) (lf 56627600613383)) (node (lf 16174686383) (lf 194620404039779) (lf 3195219) (lf 16174686383))) (node (node (lf 11342520455) (lf 56630687883271) (lf 140203773452495) (lf 126459138850916)) (node (lf 13745439023113) (lf 12396716465226540220432) (lf 68727664902236) (lf 13745439023113)) (node (lf 11342749833) (lf 139103322218701) (lf 3178789) (lf 11342749833)) (node (lf 32988906012708) (lf 1892455) (lf 3260781) (lf 32988906012708))) (node (node (lf 11745239183) (lf 127556637982856) (lf 132507057856689) (lf 11745239183)) (node (lf 999903581216882830) (lf 1522266157846519826) (lf 69827176546398) (lf 999903581216882830)) (node (lf 11879686309) (lf 15101321435) (lf 3309873) (lf 11879686309)) (node (lf 2039989) (lf 15638257893) (lf 125353990062096) (lf 2039989))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19f612e836b063d 0x5ba33fc4c50a05 0x140a119c233046e 0xe3c19346818926) (w 0x4dc0f9438f8976 0x15bc0938167045a 0x14e429a853b0abe 0x14022afc0030a66)) (q (w 0x1f404646838882 0x7d203ec29300ea 0xdfc1494685892a 0x126c1904687870e) (w 0x1a2e0e681f48d13 0xcaa346c4cf09d5 0x344004468f8976 0x128c19740cf819e))) (q (q (w 0xe0413383298652 0x2ec12a83128d23 0x5ba34ac4a90d27 0x13ba118c231046a) (w 0x196a34bc4cf0a2a 0x148c33d4699821e 0x17cc2d6469b8a32 0x171c2f485de8d3b)) (q (w 0x1a7e11186968bbf 0x19e2350c3930d1d 0x1a6e34d86770a2a 0xcb2351c40f07a9) (w 0x124c27f46a584da 0x7f40fd860c8d4f 0x1aa6127830e8c1b 0xcba355c4cf09d9)))) (q (q (q (w 0xcbe25d839304de 0x155a356c26f0651 0x66c0f945578be6 0x93c18b419b833e) (w 0x1abe0e681e2833f 0x13ca1d4c3650751 0x174c2d946b18852 0x1ace0b3828b0ae6)) (q (w 0x2235ac0b50011 0x150c2ba46b784de 0xc04188457582ce 0x1aee24c83d08d73) (w 0xcb235ec4d302dd 0x105c27946bf84de 0x1b0e26585028d83 0x1ad22b9c57302cd))) (q (q (w 0x7340f046c58176 0xd0e1a184b08d8f 0xa0a364c06701e1 0xcaa365c2d3009e) (w 0x131427146cd8602 0x1b4608f81de8d9f 0x139e25884e70621 0x138a369c25307b1)) (q (w 0x8a40f946d5892a 0x1b661b6831e8daf 0x1144145869d0bc9 0x1b7617c86d88db7) (w 0x141a36fc1cd03e5 0x17bc29c46e1899e 0x1b96001856f0dc7 0xf541ec81890879))))) (q (q (q (q (w 0x1ba6113816e8dcf 0x1ba2375c11f02ad 0x1b8c2d742218442 0x3fa371c28b0006) (w 0x4d40fb40ff81ea 0x1bb620c847a8dd3 0xf3a377c1cd03bd 0x10d41ea46f18922)) (q (w 0x15062a185408de7 0xc9226bc4d702dd 0x7340fb45438192 0x150e1b685428deb) (w 0xa37bc2dd0755 0x3a229cc53b0a72 0xa7c26f453b80aa 0x1bee11485008df3))) (q (q (w 0x59a372c6e502cd 0x12640f9456f8ade 0x1bfe24883cc8dfb 0xa2d7c5af0515) (w 0xc8a299c5350a66 0x31407445358192 0x1c0e26785088e03 0x7da382c0ad01d5)) (q (w 0x1c1e06483230936 0x782384c25907b1 0x2fc350470b8daa 0x1c3620c84de8d43) (w 0x1c3e210821709c1 0x1a76145869d0b9d 0x12d4260471186f2 0x1c5615583d68e27)))) (q (q (q (w 0xa0a38bc24b062d 0x12641e74719803e 0x121a38ec1e30e37 0xf9a243c48d054e) (w 0x2421f3c323092e 0x110427f407f80fe 0xff41e083f48e3f 0xc0c07a4721896a)) (q (w 0x1c961de83e88e47 0x16e42cdc5f30b35 0x1ca6165846a8e4f 0xfb2395c49707d5) (w 0xba41dc472d827a 0x13fa398c35f0e5f 0xe0c1db4733898a 0x1cde20c84e08e6b))) (q (q (w 0x13b2395c72b0645 0x2e418947398852 0x1cee22087328173 0xca22a0c5410005) (w 0x131426f473d86f6 0x1d0625e83f48e7f 0x11da3a1c44108f1 0x130c27847458882)) (q (w 0x135c2844747882e 0x19a40da86008e93 0x89410f816e8e97 0x1d3e26285008e9b) (w 0x143c285845b09ad 0x5bc11d850a8ea3 0x127c28744d789ae 0x61c099450d8a1a)))))) (q (q (q (q (q (w 0x12dc260450f8046 0xcbe06c832e8ea7 0xa29fc53f0005 0x14f400145378a6e) (w 0x14f62b581668007 0x59a2b5c56d02cd 0x16ac14541678ae2 0x15c62d6828a8adb)) (q (w 0xa2a2d5c5b10515 0x16d414545ad8b66 0x16c62e082fe8517 0xbfa2d9c5c305fd) (w 0x16f417f45b58b7e 0x16f62eb83be85ff 0x15321dfc5d5077d 0x17c42e6454d8be2))) (q (q (w 0x17062f885e28b7f 0x15b229ec5f10a79 0x17c417f456d8be2 0x15262f9854885ff) (w 0x176a2c2c5f30b09 0x17cc29b45c38be6 0x15ae2f9856a8a6f 0x16d22b8c5f30ae1)) (q (w 0x17bc2a945b58be6 0x15862f785608aa7 0x16722b3c5ef0acd 0x17bc2d2459d8bde) (w 0x167e2f4859e8b4b 0x15f22a5c5e90a95 0x17a4001457d8bd2 0x59e2f481668007)))) (q (q (q (w 0x169a2d5c5e90b55 0x174c2dd45a78ba6 0x17262e985c88b77 0x16b229fc5d30a7d) (w 0x165c2ca45ad8ba6 0x162e2cb858a8b2b 0x16022aec5970ab9 0x1403e45818b2e)) (q (w 0x165e08f871c80fb 0x77a2e6c11f07a5 0x222e9c11f0d76 0xc4418b830504aa) (w 0x73c37245d586ba 0x78408e85d783a2 0x94c14145db83ca 0x77a2f1c2f10816))) (q (q (w 0xe1414945e98e36 0x62c277437d86fa 0x2dc00443858876 0xa7c35945ef8166) (w 0x17c61e783d102ee 0x17ce32184410c81 0x5721c2c38509d5 0xc5235dc1b500aa)) (q (w 0x1254368471d8496 0x10fc28047558e6e 0x1d6605f832c8eaf 0x15b409085990499) (w 0x137a3adc3cf079a 0x7d23aec3cf0922 0xb641d6471b8e36 0x13bc0c186bc8ebf))))) (q (q (q (q (w 0x4fc37246bd89e6 0x133c285413f8272 0x7040de816e8ec3 0x57402780928ec7) (w 0x143e0a681170a1e 0x17c23b2c0c10a71 0xfa22f8c49903a6 0x1d9e1de8441027a)) (q (w 0x15ca3b4c26d07f1 0x7c411581570236 0xda4361476b845a 0xb5416c828a8d87) (w 0xdbc20d828a8edb 0x1b0c3b683ab08f6 0x3042a0853f0ed6 0x3ac072805300a2))) (q (q (w 0x1db4265833e8edf 0x127219fc3a1073e 0x11ec23c83c909f2 0x14fc04b809b067e) (w 0x7d411585750ae6 0x4ec09b81eb0396 0x56c08b811b0242 0x2a407180dd02ba)) (q (w 0x56c0f880e6812f 0xce40ea809e8397 0xe8c145853f066a 0x15cc029805101c2) (w 0x8ac0e584fd0aea 0xcfe26584fe813f 0x13e61cf84730eda 0x13f42d6841b08e9)))) (q (q (q (w 0x13e41d1836f06d2 0x13e611585750ae6 0x1dc61cf84730a09 0x1dce073815303f1) (w 0x11cc3b68369067d 0x140426685748eeb 0x1dde36184730eda 0x56a3bcc13d0e49)) (q (w 0x1b8a3bdc0e903e2 0xd94283477d8182 0xd2c23b83a7087e 0x133c35584ef082e) (w 0xeec3b445078976 0x11c409a814f079e 0x1dfe25e8769887e 0x1daa04fc447013d))) (q (q (w 0x14c02880c10a7e 0x15023b5c77b01ca 0xa2a3bdc05300a2 0x11ec23c841b088e) (w 0x74c06081f48f03 0x4ec09b85750a82 0x5740ad81210236 0x1e160ea81f48f07)) (q (w 0x1dec3c147878182 0x12ec3b0477b8f0e 0x1e26156843a8f07 0x126c0fa478b89da) (w 0x1e3e20e84768f1b 0x223c8c4d309dd 0x24c012879380f6 0x79c02783130122))))))) (q (q (q (q (q (q (w 0x18cc3b180970396 0x4040eb81d90bee 0x9616983010206 0x3640ebc0d70011) (w 0x9b413d832d04aa 0x79e18084b10786 0x79c25e87670c55 0x18cc04b81cb009e)) (q (w 0x1e4c04841e785a6 0x139c027832d816a 0x25c34a82490396 0x134c2fb86330ec6) (w 0x940f3849f094e 0x8a418081030202 0x25c04f402585a6 0x107420d81a10c66))) (q (q (w 0x18a4012847b08f2 0x1b0c3b68780804b 0x18cc31480250ef6 0x25e11c8782804b) (w 0x9404fc5150726 0x1e3c2ba40258c4a 0x1dec116822b09fa 0xe9c16a83690516)) (q (w 0xc441a583ad0ebe 0x18cc314876f0152 0x36400441cb8602 0x79e25281d90656) (w 0x932273c24d07a5 0x1a561e683cf0242 0x72a3afc26d064d 0x145428341cb804a)))) (q (q (q (w 0xfaa012c0250396 0x141e1de81cb827a 0x14323acc75901c9 0x9ac13d476f8472) (w 0x9601286248ef7 0xa4a1c7c267071d 0x1aac27782ad06b2 0xd843544781899e)) (q (w 0x9611180248f1f 0x1dc61d084f90ee1 0x1d1e23a874709fd 0x1da43c9c49503e5) (w 0x17c23cac5050a06 0x2fc0fc81f5029e 0xcc61b2836f0662 0xcc42f8c26d0c55))) (q (q (w 0xcc63618767035e 0x9223cbc13b03ed 0x14543b047998a2a 0x1e7633784bb0f37) (w 0x1e6608087990c65 0x141c33783930f39 0x1e62283c25b04da 0x9223ccc6330472)) (q (w 0xcc41d1479d8472 0x6bc0d9877109f2 0x1e643b3862b097a 0x3143b243318356) (w 0x4843b2c1f709f3 0xf341e987690932 0x12f420d829d08ea 0x75405880e68f3f))))) (q (q (q (q (w 0x564090876503da 0x55427345538aa6 0x11c43b4855300a6 0xd4a273c59d097a) (w 0x17143cf84e7067e 0x1e54115856f0a7a 0x18ac25e8331073a 0xc043cc87670ee2)) (q (w 0x13640ed86290c4a 0x940d981af0356 0x2d405d86b68663 0xd2c1808311064e) (w 0xcfe1d58365075a 0x92c075815507a5 0x197c188830f0152 0x13c420b84750882))) (q (q (w 0xcfc180849f097a 0x15d219fc3ad0696 0x139e3ba87770456 0xcfe0d981af067e) (w 0x39400480bf0d59 0xc4405480b50176 0xeb41d5834b06ca 0x8e433747698602)) (q (w 0xc04193850704da 0x11a23b8c7790a0f 0x8dc193838f04da 0x199c28a86e10ec2) (w 0x1d6211bc3010ee2 0x19bc188826d0152 0xd2c34b86670ef2 0xc0411b8365074e)))) (q (q (q (w 0x199c3bc866e846f 0x8de11b84bb097a 0x11bc19f876908e6 0x11ce2208474867f) (w 0xcc4012833f0c49 0x36435640258446 0xcfe20c83cc8663 0x1ab629e85830431)) (q (w 0x15d43b64759841a 0x137c1d684c7041a 0x154c0f9476989ca 0xf3c0aa814f0ade) (w 0x1dc624a84910992 0x1dd611781670b21 0xaf41d547778412 0x1e563b6828b08f2))) (q (q (w 0x1d6e24884c70eb5 0x1d66272875909bd 0x19fc29882290491 0x1a84319479f89ea) (w 0xc0418880a90ee6 0xe643cf87770ee7 0xe7408081ab08de 0xd2c3b887370426)) (q (w 0x6bc0d984190eb2 0x18aa3cfc63103b6 0x8241de81f30efe 0x15cc39b869503a6) (w 0x15b42d6875b0b32 0xd3c1d58475057a 0x6cc20c8769069a 0x8243b9477f835e)))))) (q (q (q (q (q (w 0x1d6c27385750e6e 0x10640d981af0eda 0xd3c1a6877f05aa 0x10643cf87690696) (w 0x139e31881b3035e 0x1b3c27184c70e21 0x15cc10485008ed3 0x18a23b9c5ad0e22)) (q (w 0x1afa273c02509ce 0x14c12640d981b2 0x19fa35fc15d07a6 0x1dfe22985750412) (w 0x46c3bf81650431 0x179434a83bd0d7e 0x15b42b8858b0b32 0xd341d0839b0f2a))) (q (q (w 0xb643ad873709be 0x106423d847705aa 0x1d6e0e9849c8d7f 0x14423bfc4c909c5) (w 0x1afc31447958976 0x76c01284e70c62 0x8e428840258c4a 0x1afe1a0836289cf)) (q (w 0x4e6222813907d1 0x1e7e0c981970a01 0x1e860c981970a09 0x1d5a3d1c5150d55) (w 0x5623abc2290986 0x1e9602880e90072 0x6e421385c30af1 0x1ea60bb829b0f4f)))) (q (q (q (w 0x1eae2b685d9084d 0x5623d6c1770536 0x1d5c24547af80a6 0x149417a824909da) (w 0x4043cc862d0bee 0x9223abc2230206 0x18b429284310462 0x1d5e08082230eae)) (q (w 0x5dc3d547998c62 0x6443c9879e8f63 0x14743ce47938326 0x1ed622884fe8f67) (w 0x15da3dbc491077a 0xf4a3dcc1b90a7a 0x943cc47bb802a 0x15b42db47998356))) (q (q (w 0x8ac0f947bd85be 0x12640b9814f0f72 0x1ef414b83cd07a6 0x12640a781f28f7f) (w 0x1efa3e0c3cd07a6 0x1d7a3e1c7930f52 0xda43e1475f897a 0x5dc21347c3856a)) (q (w 0x8de1118236884f 0x1ecc33784bd0a0d 0x1a541de844d046e 0x166c2e185c1084e) (w 0x88c16f85b90b6e 0x15f40dc42378356 0x1f042e881730326 0xa5c14d837907a6))))) (q (q (q (q (w 0xad41b28237050e 0x18242928096846f 0xd9411b810b0c06 0x15042d040978f86) (w 0x113600a8237849a 0x11341e981210dc5 0xda404a80c50f56 0x105c3d186328a0f)) (q (w 0x154405845c38446 0xf4c09085d18a66 0x31428385c3089a 0xb6c07580e9012a) (w 0x76c04b80550362 0x25e1d683a7056a 0x7da2e1c0bf0d99 0x3aa301c0e902a6))) (q (q (w 0x173c1bc4015802a 0x9404b46098a6e 0x141c07440978f32 0x1540d882db01d6) (w 0x1e4c1b482b50f7e 0x6c615a83690f5a 0xfaa16dc4510a01 0x180c33681530932)) (q (w 0x2fc12d826d01d2 0x12ec18086cd064e 0xd9404b81b10cf6 0x943cc83ad074e) (w 0x6e42c0828a812f 0x137c3cf81750846 0x1314367836906de 0x64c0c881f88363)))) (q (q (q (w 0x31400c85388a0f 0xf1c1e480e101ba 0x152424e81f500de 0x1e1c2bc857b0416) (w 0x5dc3bb81b90f72 0xc09081588033 0x7e42c480e1018a 0x64c0c882190f0e)) (q (w 0x131c19d801902ca 0x5dc21187110ed2 0xf1e0c981f280df 0x5d424a8771029e) (w 0x152627284df0eba 0x643bb878705fd 0x1ee42bb84c909c6 0x6621181770372))) (q (q (w 0x48410c85390b0d 0x31424a815909c6 0x1e1c0fc81f301c2 0x16060b281930322) (w 0x5dc03782890032 0x76c08181b10a92 0x11441de849c80df 0x17ac359877303a6)) (q (w 0x2542d585b10b5a 0x6c402a80eb01d2 0x137c3cf81750846 0x9426286cf06d2) (w 0x13920d8c3ad056a 0xb7a2a4c42502ea 0x13242dd84df0846 0x15240dc87b90afe)))))))) (q (q (q (q (q (q (q (w 0x8622c3c3ad056a 0x1da416f85b90b0a 0x17ae1d682b503b6 0x108c14b86ff09bd) (w 0x161c0b285ea8ee3 0x1bc1d687710a92 0x161e39382de82cb 0x1b322f5c3c90939)) (q (w 0x1b32393c66f097a 0x1c42393c7270976 0x1c9c1de849d0676 0xd9426484e30416) (w 0x8643b44711817e 0x76c388853d0b06 0x59402a81ad01d2 0xeb415a81b10ee2))) (q (q (w 0x25c2a4802500de 0x1e8410487b880df 0x620b2c6cf0cfe 0x15fc2dd82df0512) (w 0x662a481b90eb2 0x40c00c85490b01 0xe8c08181650ee2 0x25c2a4806f074e)) (q (w 0xfaa00cc02503b6 0x644392406f8076 0x3143014097832e 0x1ee42bc81d30a6e) (w 0xef41e741658372 0x560298014835b 0x3ac07480950a81 0x18c20d8c1550242)))) (q (q (q (w 0xe403745498446 0x5cc117871a80df 0x15ec0dc816302ee 0xf3a2bfc5070b1e) (w 0x141c0aa84990f52 0x9322c0c0e90c06 0xa6c2134583852e 0x16ee1c9867a8b1f)) (q (w 0x19bc201826d0e81 0x4843dd47118cea 0x14cc0d887ae8e37 0x1aaa2ecc5d90bc2) (w 0xa841e947418446 0x171c1a94759853a 0x26c17f45ab8b56 0x5dc3d3409b866a))) (q (q (w 0x166e2cd824c8ed3 0x3143b9c0c10a6d 0x6e407485790f43 0x1e9e0b981550242) (w 0x126400a877d0c05 0x1d643d883cf07a6 0xa8c038477d8f4a 0x153c2a38079010e)) (q (w 0x31406085370a66 0x55409087a701d2 0xccc1b7877d02e6 0x7e203cc39d0736) (w 0x15ec0a781550aa6 0x15e43d081730372 0xa8e0b981210372 0x151e228859b0bc9))))) (q (q (q (q (w 0xd4c2e3859f0499 0x39c38d85470512 0x5622a3c1f702a6 0x13fc2a380e103e2) (w 0xf4c24c84910a06 0x1d643b481ad079e 0xa8e3c981030546 0x13fc2f382b708a1)) (q (w 0x30424880150a72 0x6b41e783d30f4a 0x1e4c3d487a70b02 0x163c3db86948a8f) (w 0x6c42ec85a10bda 0x1b0a0d8c299029e 0x6c40ac877d03e2 0xb5c07480c50182))) (q (q (w 0xa8c1d5854700aa 0x940ed879300f2 0x10c411840798032 0x7ac25584ee8363) (w 0x15d42f042a38446 0x133428144ab884e 0x145429286748a8f 0x15e43d081f68a9f)) (q (w 0x154e3dc81b903a6 0x153c339851d0cf5 0x30406285d08a9f 0x14322bdc0e901d6) (w 0x19ec33685bb08aa 0x10fc3bc45818ce6 0x16ec11c85810a1a 0x3ac05482a30cf6)))) (q (q (q (w 0x153c1a5811702aa 0x75422683d08b1f 0x1e9430180e50932 0x162c10e459b8eb2) (w 0x109c25585e10422 0x1c6c19c833702ee 0x3ac3ac857b0efa 0x5640f781f10322)) (q (w 0x11341e9421d8b36 0x1e9429c85dd084e 0x3ac2cd80c10eb2 0x109c2ef83528673) (w 0x87414483390e36 0x8763ac81db01d6 0x64c117816302c9 0x109c1e7849903e6))) (q (q (w 0x54c00185d90b22 0x30410e805300aa 0x163c3d287590b36 0x9400c80790f32) (w 0x58e13683ee80f3 0x39a0b2c3bd00dd 0x127417f809b013a 0x83c10484e10792)) (q (w 0x6e433f85770f72 0x1e7c1a68103073a 0x1ed204dc173098a 0x6e4043839b05ae) (w 0x17042a5857d00e2 0xd40b285510aaa 0x3ac04a85d10162 0x554090809b01d2)))))) (q (q (q (q (q (w 0x13143cf834f02e6 0x93421283d2806b 0x21e2bb85990372 0xdbc1d582b709fd) (w 0x10940ba84e08137 0x1ee4115867e813b 0x13143cf8103073a 0x4f40f882da8163)) (q (w 0x6e402a815901d2 0x15b42b885770bca 0x76c01a80b10136 0x2743cf834d069e) (w 0x99415f4035898a 0x15042d4828b0137 0x141c04b8787018a 0x154c0c98197032a))) (q (q (w 0xd3c08183a1073a 0x4840a78173069a 0x2c626d85ea812f 0x15ea0b2c6ff09c1) (w 0x4840aa81db012e 0x55604a85d0812f 0x54c24c83c7010d 0x8dc29980eb07a2)) (q (w 0x3ca043c0c102aa 0x6e410885790aae 0x12440bb84dd0f72 0xf4c0c881ef03e2) (w 0x14c00a815907a2 0x1c9a043c0c1010e 0x6561dd87110726 0x4f40aa801507a2)))) (q (q (q (w 0x1540ac80eb026a 0x1e942cd80bf010e 0x561a6834f03b6 0x21e21286f10139) (w 0x15e42da81950939 0x7bc3dc81b90992 0x56409a8191027a 0x27605f80e10182)) (q (w 0x4f403b844f0135 0x15c42a685c10276 0x74c2bc857703ee 0x15fc3dc81b90b4a) (w 0xe74043809d0a0e 0x25c00a81030742 0x1e41a7834d006a 0x5631480250032))) (q (q (w 0x56200cc0510e01 0x14c0ae40358026 0xe40aa40778242 0x1e60ad80e901d6) (w 0x2c40b282090431 0x16c40ab85890236 0x7b40f882370006 0xe03b80190182)) (q (w 0xca431983650cfd 0x9bc05f80030d42 0x2a405a800901ca 0x76c18086930622) (w 0xe1a7834d0696 0x134405a807d0011 0x1a4c3c783110862 0x72418084f309de))))) (q (q (q (q (w 0x17dc318852505ea 0x13c02a85490c5a 0xc03b81db00f2 0xe1a58015004a) (w 0xc04349832d0621 0x18b42fb82f50392 0xc0435a83108033 0x642fb806100b6)) (q (w 0xd2c00cc1010206 0xca2001c003004a 0xe9c05f807d86ca 0x2ec05a86b701ca) (w 0x21e00186b90152 0x1f605f825b00f9 0x660128019010d 0x21e2c182970b0d))) (q (q (w 0x1b3c27184c706f1 0x14dc1048786812f 0x1dc3ae84250432 0x1dcc0fc409b8b0a) (w 0x46c0a882190412 0x14403b81db0136 0x16dc2df80970b0a 0xad402a82df0b72)) (q (w 0x25e1d68771074e 0x1dc04b81db00f1 0x1c443c1858080f3 0x8a41dd83bd026a) (w 0x2640fa849d03ee 0xcec19e80e50a9e 0x14dc2b8877306d2 0xad416f85b906ca)))) (q (q (q (w 0x3043b58608812f 0x5440fb81f301be 0xa6c1e683d30932 0x21c0288097050e) (w 0x1de03b82b500aa 0x1b32043c4cd0a01 0x3a405f81eb094a 0x57408b80eb0152)) (q (w 0x4f425e866c812f 0x2fc04b82230d9a 0xd9403b80e902b6 0x941d683a700f2) (w 0xd8a03bc003002a 0x1aaa03cc3130552 0x75a04bc2270862 0xe4c3478693065e))) (q (q (w 0x79a04cc3010c66 0xc4c0f582a90d7e 0x16c13d409b8602 0x2d4186800904de) (w 0xbd4349850f0136 0xc0429885f7048e 0x92421f86fa8137 0x17dc17a81c90916)) (q (w 0x137c20b809b0c5a 0x26e27a84d9098a 0x18b42fb81c90ead 0x4041cc809b0c62) (w 0x1b3c2a4409b8206 0x1dc04c809b0426 0x5401280030032 0x6c424740038c52))))))) (q (q (q (q (q (q (w 0x144c04b40158492 0xd041ca82928033 0xe0018624804b 0x1d4203bc4a70a21) (w 0x1d2204cc51d0466 0x14740e181bf0466 0x276254830e8137 0xa4a058c3bd07a1)) (q (w 0xa6c26f40c186c2 0xbd4085801481bf 0x121a00ac5250392 0x115404d840308aa) (w 0xc043af409b8a3a 0x556148836281c3 0x16b20cac4d309d9 0x5ba0d8c36f06d2))) (q (q (w 0x8ca0dcc1c3037e 0x99c1494097812e 0x70e1808692837f 0xfd41f781a70291) (w 0x79e05a831283af 0x1a32001c1ff0005 0x13020f6c42f06c2 0x11aa0f7c4b30a2e)) (q (w 0x50c0fb420f858a 0x15bc29f84f90433 0x94c099421d8ae6 0x24400d80748267) (w 0xb841db401b811e 0xabc03a4227870e 0x22c04881810042 0x1d616482748043)))) (q (q (q (w 0x13aa045c41908ed 0x145438141818852 0x99602e8008846f 0x4ca143c3650661) (w 0x1334359413384aa 0x141428182bb0892 0x106439f4289863e 0xabe0d584768537)) (q (w 0xc3a15fc44709fd 0x94c18742d78602 0xc3c014831085b7 0x14340d480fc85bf) (w 0x836106875a85ff 0x4c218fc2530625 0x12f4352432d8312 0xce61ca850c865f))) (q (q (w 0x894276433b88b2 0xcaa19ec437099e 0x41c3644353896e 0x7be20881ee86f3) (w 0xc421cdc4050e25 0x1004260407980f2 0xff438943bb896a 0x100608683b68793)) (q (w 0x109e19380490655 0x7d2217c4b70602 0xc043c7444f8192 0x12ae1c88330890f) (w 0xcc226dc27104fd 0x94c18b43318706 0xcbe180832e8707 0xeda0cac4290329))))) (q (q (q (q (w 0xc1418f4507870e 0x145e08983b68a1f 0xeb21c4c3890801 0x9e2200c0eb0d96) (w 0x99c171840b04a6 0x174161827a8a63 0xb5a2a4c0d50652 0xc1c19542d784a6)) (q (w 0x153625683d4860f 0xcb61ec832d07a9 0x2cc2874553895a 0x61e0c381308a1f) (w 0x9d22aac68903ed 0x9e414182cb008a 0x115425c83f68aaf 0x8ac11686b28aef))) (q (q (w 0xae01581308af3 0xba617082e90525 0x3242bdc68903e9 0x16062eb81e08aff) (w 0x49a2c2c35b0d51 0x14fc2b080cd0f2e 0x13922c3c5730ade 0xb44234458b82f6)) (q (w 0x162c0ef41a98352 0xf41914469842e 0x1d722c5c0cd03ee 0x1a9c190458f8832) (w 0x166e180831e8b23 0x167e22a84b90e05 0x14320b1c3c102c5 0x13fa2d8c43f06ca)))) (q (q (q (w 0x142a2dac4c506da 0x94c18a45b78972 0x12cc28c84c08b73 0x16fe15383d48967) (w 0x1b022e0c0c90aa9 0x63421d45d78426 0x2a438b42b18562 0x1fe0dd807e8bb3)) (q (w 0xd4a0ddc0a90d5d 0x145419e43538602 0x144e289859e867b 0x25a04dc4b90135) (w 0xa340aa40978a3a 0xfcc25083f682ab 0xfde08f86ae87e7 0x82404a806f0dc9))) (q (q (w 0x55c0f181df0326 0x4f40e686df03ee 0x55c0ba81de8b3f 0x167e09e81cd0b3e) (w 0x7342cf800d03c5 0x47c1de813d02b2 0x9362ce824c8b3f 0x16f424e459d8b5e)) (q (w 0x177609281e28b7b 0x13ca2efc13d03ed 0x30c19145e18556 0x82c0f945e585fa) (w 0x1bf41f445eb8412 0x39a0c9c1970326 0x14542db41978192 0x30c19045b7899e)))))) (q (q (q (q (q (w 0x15c42e783768c07 0x15c6362831086ef 0x75606581d503ed 0x173e20c86f10e6d) (w 0x6460c8819d08f1 0xca215fc493057d 0x1aca304c041008a 0xf441e7829f083a)) (q (w 0x132c1b884fe87a3 0x1a1634285008997 0xc522d4c5a904c5 0xa641d3468f895a) (w 0x15a40a246958756 0xffc0b146a18a7e 0x6240bf848882c7 0x1226299854482ff))) (q (q (w 0xdcc28246a580b2 0x184c2c183a48d4f 0x14cc1b283b10b32 0xfac21f825f0a1a) (w 0x12ec30881d50ef2 0x4f408083bd0696 0xd041668292874b 0xab404c82370763)) (q (w 0x25c11187a30d3e 0x120c13c40198032 0xe9412d824908fe 0x7ac18683cd07d6) (w 0x4f40d681170242 0x185c1de8019094a 0x145404b85130c1a 0x88c3d184170d3e)))) (q (q (q (w 0xd0414940198c2a 0x12e411b876108be 0x1e8c34f82ad0a2a 0xec43b040978446) (w 0x1a7c1568515046e 0x621d2c2230f46 0x88c26785150e72 0xec624c83e88033)) (q (w 0x105c157447f83ee 0xc740fb44838c32 0xfa41f683a70932 0x9243068101027a) (w 0x10fc1ae86130906 0x88c3d1834b0a2a 0x6434f84bb0c22 0x6604b8617074a))) (q (q (w 0x145400c80250a19 0x88c3d1869f055a 0x8b436f40198472 0xaa42f040258282) (w 0x29e0538722812f 0xaa62b685c506a1 0xc760c581830491 0x111c27f82b508e9)) (q (w 0x95405b8316874b 0x144e26286828907 0x19fa227c1cd089d 0x1694131459986da) (w 0x4f40ad45af8b5e 0x183620583d48bc3 0x1bd2308c4210d65 0x18560648613827a))))) (q (q (q (q (w 0x1132341c13d0b81 0x4f437546a98156 0x1ae602a815a8d6b 0x1b1a35fc4fd03f1) (w 0x40c1d646c1842a 0x16a62a085a88d93 0x126e0fb849b0a69 0xfbc09a825b0e0d)) (q (w 0xac1ea46cb87e2 0xbf424e402b87ae 0x1b9612c83da87af 0x8da378c0cb0641) (w 0x28c00446fb8972 0x1e3429a40298052 0x122402b40a38192 0x97c066872a80af))) (q (q (w 0x15862b0856e8913 0x17b237ec13d03f1 0x111435945ed8aea 0x1c0e08f81ac8e03) (w 0x131427047118832 0x107420d86b28e27 0x1c5e114844e883b 0x1c8e05680ab0439)) (q (w 0x4c2393c4f90add 0xd341d1472b804e 0x16ce2a085b28e6f 0x77a3a4c0ab0dc5) (w 0xdb43414751839e 0x1c940a781ac8eaf 0x58e25e81628ebf 0x1da62b7813b0a71)))) (q (q (q (w 0x137a3b5c22b010d 0x1db2263c4c70666 0x1dc61d383ab069a 0x1dce06180c70a81) (w 0x1df6264821509c1 0x126a3c1c1750d65 0xce06480330062 0x11d224dc56b0ac9)) (q (w 0xa6620f84df0532 0x11d224dc49b0289 0xfa22b2c76d083e 0x1e36220871f0922) (w 0x2ba3c9c0cd0a71 0x1222057c5330aa2 0x6841f444898286 0x11c07c45338332))) (q (q (w 0x14406380e68aa3 0x1e8606685408f33 0x1dcc2a0825f0645 0xcde19b849c8f4b) (w 0x16da3d3c2bb0e65 0x59c2c445b78472 0x86e0ba81678436 0x162620182f104f1)) (q (w 0x187a3d4c1d30ae5 0x187e307861d0032 0x57201ac00d0069 0x15da3d5c00d0026) (w 0x4642af47ad8806 0x140a2afc11f039a 0xefa3d7c4cd0412 0xefc24e47b18b5a))))))))) (q (q (q (q (q (q (q (q (w 0x1d4610a8750877f 0x61a3dac3e508e9 0x16f2011c3db0046 0x7dc0fa813d09f6) (w 0x13dc22083be830f 0xfee1fd83d4877f 0x56227bc0cb0f09 0x7542a080170022)) (q (w 0x5e09e82628023 0x19021fdc3c107f5 0x1d6a27dc6450b6e 0x15e41bb45b78992) (w 0x147c28e865886ef 0x10b621682328b7b 0x138c3adc49503bd 0x14340d480fc89c7))) (q (q (w 0x135c0b784b90476 0xbfe11e82fe8477 0x8ea26bc43f0a19 0x10641e9423b85fe) (w 0xbc4209848c85ff 0x1ede22284788f0b 0x1e123ddc1990289 0x1e160e384130aae)) (q (w 0x11da3dfc17b03bd 0x6e412447c18892 0x6840be86ac8f87 0x1f1e06480e48f8b) (w 0x122a3e4c3870525 0x1bfc38647cb88ba 0x1c363cf87c08dff 0x1542308c41f0c21)))) (q (q (q (w 0xadc23b45518092 0x9441ee42b788f6 0xd7c14947c18856 0xb0413a435786ae) (w 0xfca1afc27f0506 0x12841ec43f3887e 0xfae01883ea8f9b 0x7dc3e7c1990eed)) (q (w 0xee23e9c44f0fa3 0xbac24742ef85de 0x97c12e86e28773 0xfce12d83f28dc7) (w 0x49a3eac0810121 0x5e40b345618ac2 0xf9a3ecc2090faf 0x157a3edc0c704be))) (q (q (w 0x6ac0ae455f823a 0x1f7e19e82328fbb 0x1d3411984610a11 0x1f8626782250c56) (w 0x133c28482cd0ec1 0x1426081853a859b 0x704269878b0d79 0x7061248763037a)) (q (w 0x175c2cb453b8472 0x103426045d783ca 0x6160c281308f17 0x95e12b812f07b1) (w 0x94414982e3091d 0x129c1ea84d10372 0x1f8e2148739032a 0x89411984610df5))))) (q (q (q (q (w 0x102c3f144618e9a 0x1f0a32cc6590caa 0x6540dc46fb8462 0x1bce12886f2832b) (w 0xfca3e1c43102dd 0xde42ff43f3826a 0x13ac253802a86f3 0x1f962af81de8fc7)) (q (w 0x1a1a028c05101d1 0x89c1ab83b50e62 0x110e221870086af 0x1f02380c11903bd) (w 0xa7422647318816 0x1f0628a87e0889b 0xa4a0c9c1410325 0x1f0a3f0c395071a))) (q (q (w 0x1f0e27784f309a6 0x16a622384410b51 0x16ba3f3c17d08ed 0x8f407f47e98276) (w 0x8f62f6845281ff 0x5ba229c11d03c5 0x13ba110c2210f22 0x47c2eb45ed894e)) (q (w 0x1e4626883848baf 0x1302060c3590181 0x148e25a84050a46 0x1fae1b2836d09f5) (w 0x1232230c4610d2d 0x540e4874d08ae 0x1c240138316802b 0x6f435e425984b2)))) (q (q (q (w 0x100c00a41bd8492 0x115e2308644802b 0x562fb80150c59 0xe1e1c3808101f9) (w 0x1af61e083ff0da5 0x1a823f6c52706ad 0x82424d47ef85fa 0x1b1c0cc803302f2)) (q (w 0x1abc22781f7032e 0x16423f8c0c9039a 0x150c2aa83f387e6 0x1fb431e87eb0fe7) (w 0x3241ef80e50202 0xf7c0a687f1080e 0xa4c11c82cc8fd7 0x12e4230835906c2))) (q (q (w 0x1fc43f586450a2a 0x1fba3f5c3df029a 0x15fc2aa8321045a 0x3243f947ef8192) (w 0x1fac10347f386da 0xc923f5c60b0a46 0x3340fb87f5807a 0x17a608f85e88fef)) (q (w 0x1ef2028c0c700a1 0xc842c882bb05f6 0x31e1b683250a12 0xed23dec13b0ba1) (w 0xd94313852706ba 0x3a42a183250202 0x5343508031007a 0x8b40e680c903ee)))))) (q (q (q (q (q (w 0x4642c3435d889e 0xd741034587823e 0x1fac1ef80ab015a 0x15543fa87ee86bb) (w 0x43c3f647eb8192 0x18f420387f28fdb 0x148c1ae82070fda 0x161e0e6858686bb)) (q (w 0x144231ec35d0c65 0xa4c22f83950e2e 0x133c230835906c2 0xcc352445f8972) (w 0x1a960e686e88a23 0x115a22fc45f0c79 0x13ea22bc45f06ba 0xd641b08293072a))) (q (q (w 0xd7432283df08ae 0xbec190435d88be 0x77a1b8c37107bf 0x1bc222bc0af0026) (w 0xd74305445f85fa 0x8b409b86de86bb 0x61c0cc857489f7 0x32c0ea84f708be)) (q (w 0x7341fb855f05fa 0x61e35786c702f2 0x61c31ec0cd0f2d 0x14fc1df4187839a) (w 0x7d427b813b0636 0x8ac2f580870f5e 0x1abc1fb811d030e 0x2a438e4187839a)))) (q (q (q (w 0xefe2eb85d30637 0x47c2e985d903c9 0x134c21886fa8a7f 0x1b42218c4ef09e6) (w 0x153418f45d3839a 0x153621482530816 0x17661ac8303061d 0x1d3414983590d2d)) (q (w 0x143222cc45b08b2 0x7b411c84590fc2 0x3dc1a380f483db 0x2cc004808501fa) (w 0x3da1a3c2df0622 0xc6c2e640a7814e 0x14342c183a88637 0x1de4008843f0b42))) (q (q (w 0x6b409083cd0912 0x40431b83bd027a 0xf1421d831d03f6 0x19a420b869f0696) (w 0x42400c40118972 0x11fc05f80c90476 0xcf40fd8637027a 0x10fc33480110cc2)) (q (w 0xe54166850d0972 0x1e8c1ac83610526 0x7b432182230d3e 0x32428440118472) (w 0xea616e85fe867b 0x173222cc4110981 0x102c3f1445b8496 0x122a284c2250852))))) (q (q (q (q (w 0xd84149845d05c6 0x9143a6850906b2 0xf1423786590852 0xf6c3958314848b) (w 0x1d340dc87ca88bb 0x88c32c41b9843e 0x1f0a1e2c3c508de 0x8e419d45098e9a)) (q (w 0x159e2b385e68677 0x1c1a19cc43f0671 0x9cc1fc4583827a 0xb6a0a3c463028e) (w 0x135a139c4ef0952 0x32405183e70452 0x118e05080bc87f3 0xc9226bc2e70a0d))) (q (q (w 0xfe606483f906ca 0x16c2283c22b0ae5 0x86c3d545a18452 0x13ec3d7845f015e) (w 0x86e0e6863d06da 0xc44078830504c9 0x17360f686328b63 0x1b4410d80db040d)) (q (w 0x12fc26c81cd07ee 0x120c2d845e783b6 0x31e06480c68b63 0x16c624180cf0b61) (w 0x241a38085014d 0x8d42d880b301da 0x424241850902da 0xe9c1a580c70c16)))) (q (q (q (w 0xdb423786950756 0x29e0fe8622810b 0x183c1ae86830c81 0x40c00a862a818f) (w 0xe8c169860b0d06 0x31c11184310696 0x11bc0428101014e 0x173431085e706da)) (q (w 0x117200ac6270c52 0x12a4112822304a6 0x10a40c086b1094e 0x117c11587e4810b) (w 0x157a063c1cd0c7a 0x31c0ef863d0a8e 0x84c063c1cd08be 0x65424540ed86da))) (q (q (w 0x1ce426184ff087e 0x6040dc82928303 0xb4c1b083590852 0xdb4042834b0746) (w 0x912042c0150b9a 0x560428015078a 0x105c10985e90c51 0x8dc251830e810b)) (q (w 0x11da0c0c6450466 0x19040c0843f0ebe 0x190c31f864508c2 0xaac20b8621010a) (w 0x188a042c18b0876 0x2140c0c62101da 0x18ec1df8644810b 0x1e3c149418b8cce))))))) (q (q (q (q (q (q (w 0x21427584a909a2 0x62a042c0150446 0x133c25482130302 0x214111828d070a) (w 0x20c00d4085802a 0x119428640838ec6 0x606112874d0466 0x12640e7818f07a1)) (q (w 0x19d408f86d10e9a 0xa4c0c086670c8a 0xdb41b583670426 0xe540c0418b86ca) (w 0x199c2e986448303 0x60610982930302 0x89410f80830e99 0xb4c32182dd0bf6))) (q (q (w 0x4040c08293018e 0x84c0c583a70746 0xd641b086210446 0x20e00a80850696) (w 0x6f2042c1010f39 0xc6c2eb41818222 0x63e34b86328317 0x9220cac2390639)) (q (w 0x6e610382390212 0x12fc355843b0306 0x73e0c783610c66 0x40c319853b0bed) (w 0xe9c08081fd0c3e 0x81e0ed834b09b2 0x7ac20a830d0aad 0x14343cd84a50972)))) (q (q (q (w 0x10ec0c484bf0632 0xb4c11c83610d56 0x87e1b2834b075a 0x10ec10f81010329) (w 0x73c10383610d56 0xd720c7c633031e 0x1bdc32f85ff0302 0x130c1b686610e3e)) (q (w 0x6042fd419589de 0x190c2f986f706ba 0x13cc20b81950316 0x140c11484ff0952) (w 0x60627784c306da 0xc7421d8097061d 0x140c11481810202 0x130c25484f306da))) (q (q (w 0x1bdc2fa409789de 0x6061b687c70c32 0x6060c0810b0379 0xa8c18a81890265) (w 0xa341cb80fa8267 0x9240b7843b034a 0x60407a8101063a 0x8a409980a9016a)) (q (w 0x134404b81fd0a06 0x13bc25484c309a6 0x13d4310831909e6 0x54041818f06da) (w 0x5be18e843a812f 0xdb4063821b07ed 0xb740e085fa8303 0x7041d4418b8c86))))) (q (q (q (q (w 0x13640c581810cc2 0x190a0c0c0db0202 0xf3408f82970512 0xa220c5c681079e) (w 0x5c40c5866105b2 0x124427684170876 0x140c36186810986 0x1104316417186da)) (q (w 0x13fc0c0835d0c56 0x8a40b784ed0986 0xe9c1d1810102e2 0x40c2fb416f86da) (w 0x20406041718c16 0x130c276818d011e 0x8a411f82310a06 0xb4c0fe81710382))) (q (q (w 0x5bc1d383a30202 0x188404b834b06c2 0x54041818f06da 0x4f40ea80ae8107) (w 0x23e0e6863d0c2a 0x25e3e084b90c55 0x4f43638035011d 0x5be1118622811f)) (q (w 0x5bc109808f012d 0x2ba047c6210c66 0xabc124409788be 0x17e4286810b087e) (w 0xeb41d382dd06ca 0x6ac19c84768303 0x3040c080850317 0x1aac34b84170696)))) (q (q (q (w 0x21631b863b0fbe 0x10fc23b81ab0371 0x12fc0c0c2390a1a 0x18b41d3836503b6) (w 0x19a405f85de831f 0x12e41ca823b039a 0x40414987df059a 0x1f7c0c58248832b)) (q (w 0x13bc35584170182 0x6540c5c101099e 0x105c00a8085031e 0x20c3558435086e) (w 0x133c27783590696 0x11fa008c011011e 0x42c3a5813d0192 0x11dc00c81ab0492))) (q (q (w 0x143425c843f03fa 0xd9411c81810ec2 0x1aac20b84bf074e 0x4426784ef0696) (w 0x54041808f010a 0x23c0c580108033 0x4631980190106 0x4431080ed02dd)) (q (w 0x21604e84ee8033 0xdb412983a70696 0x23e04180110032 0xdb4063821b030d) (w 0x96c36e831e813b 0x19c040827b0042 0xb4c16e85f900cf 0x2141a580c10746)))))) (q (q (q (q (q (w 0x274080836d04a6 0x19a042c0db09b2 0x7f414985fb04a6 0xb4c1b083590202) (w 0xdb41a583a305ba 0x1802033c08504e6 0x185c1148103037a 0x13bc261871f0a06)) (q (w 0x4f43c640858202 0xdb41ae862b018f 0x240a3829281db 0x88409980b50176) (w 0x10d424f84a909a2 0x13bc2f68085086e 0x1884076836d09e6 0x6400a862d00ce))) (q (q (w 0x21604780830022 0x9f400d804f0fb9 0xffc13481170256 0xa4c12980810d7a) (w 0x4ae1ff87f28037 0xdb4063801b0c55 0x5c41d182d30202 0x2141a5835906c2)) (q (w 0x18b4033862101da 0x441b68083002a 0x11fa008c08f0032 0x6621f8015827a) (w 0x5200dc6bf0b81 0x4431340678882 0x20e3ac85aa8023 0x2161cc85250021)))) (q (q (q (w 0x18cc06d84d90139 0x4431680a70a2a 0x23e04286210732 0xdb404ec5150c65) (w 0x4ce029877281db 0x1fda0a3c45f0f41 0x117c2a081470d12 0x1a0411583d0828f)) (q (w 0x4842d786d9092e 0xa2c3b381470002 0x5c62248447028f 0xb541d1834b0e8d) (w 0x5c4282822d028e 0xe6404e8010828f 0x216042862c813b 0xd74311859f0c55))) (q (q (w 0x5c4111814682e3 0x1884047809d010a 0xbec0648320828f 0x606047860b02e3) (w 0xc8401d80c30b51 0x4841e684970db2 0xe8c23a8083053a 0x51c14282d90836)) (q (w 0x274042860b0302 0x18a4310808f09b2 0x461cc801101da 0x114201dc36d0c65) (w 0x124c34084ff0342 0x30e1b680c68107 0x182c061812b0c55 0x44042809d0c42))))) (q (q (q (q (w 0x2161008011811e 0xa0a047c4570d8d 0x276129806b081e 0x1dba076c0cb0f25) (w 0x12b4379412b8a2a 0x153c0f6862c828f 0x4aa0c0c4f509b2 0x16ac1508475087e)) (q (w 0x1a403f874c830f 0xd2c2fa86970216 0xeac1d382d305ba 0x16ac17d83210192) (w 0xeac1d3869505aa 0x61c1d6407f89b2 0x2ac288410b89b2 0x32407280e9015a))) (q (q (w 0xd9c08582dd0c16 0x53403f836506d6 0x1fe04281810022 0x1a3431584170f69) (w 0xe8c1a5810b8a2a 0x8bc10486c6830f 0x16bc3718595015a 0x61c16a82d90eda)) (q (w 0x117c192832105f6 0x76c1ae84f50fee 0x3240fb81990302 0x214305844f039a) (w 0x42c17280c0830f 0xfe40e280690122 0x4ac31585f70352 0x1502034c46f0a2a)))) (q (q (q (w 0x1a2085c0ad0156 0x7dc0c38365073e 0x40430581030192 0x7341ae818100fe) (w 0x1a6042801103b6 0x1a403fc1fb0c45 0xb943ea40698022 0x23e0e6808e8257)) (q (w 0x512042c0850c15 0xaec1f280830ace 0x440a686330b22 0x324192803d0642) (w 0x6062d385688107 0xafc38f814504c6 0xf424980830c66 0x155419283210332))) (q (q (w 0x1a4008814d0afe 0x1a401d80850192 0xa4c0a3878e8023 0x2742ec827f0582) (w 0x154a01dc25300d6 0x443134069816e 0x4408783568023 0x9e2008c0110a4e)) (q (w 0x1d12035c283008a 0xbf4301408382e6 0xf9c27e8324810b 0xa0a0a2c0c90146) (w 0x254057414782be 0x2be09786e4812b 0x536266822b0a05 0xa34175846d02fd)))))))) (q (q (q (q (q (q (q (w 0x4dc3b4415f82d2 0xdfc1aa83b282e7 0xc5c034830e82ff 0x2b40b9876480d3) (w 0x1c920c3c1cd0156 0x12c0a4418b8282 0x392025c3f107de 0x1c1a0a4c0e9001a)) (q (w 0x2420c7c14304be 0x85c3804091822a 0x6961fe83d8832b 0xcb20d4c44308e9) (w 0x5dc0ab41b98812 0xaa20bbc11b035a 0x1a741ba41ad8542 0x7061ad872e837b))) (q (q (w 0xed20e2c10f0e69 0x17241a841cf86aa 0x7ee20f84de83db 0x11ea0ebc40503ad) (w 0x10642cb4207836a 0x85c091875a8437 0x12d40eb421f8e1e 0x8861b383a283af)) (q (w 0xc4a111c5bf0dcd 0x2ac29b4225816e 0x13dc22785d08463 0x8d636a86d08467) (w 0x154a11bc34f0759 0x1aba11dc31f04a6 0xd6c177423f822e 0x79e18281e6848b)))) (q (q (q (w 0x2ac056821502e5 0x7dc35786ef032a 0x16c13e4173839a 0x1f440fa427384e2) (w 0x6961e081a484fb 0xc42112c2550449 0xee2144c305016a 0xa9414942a38866)) (q (w 0xaae1aa82928553 0x1ae2157c0050179 0x102426042bf836a 0x14ac1dd42cd8a56) (w 0xa6e1a5829a85df 0xd8a18ac42b07f5 0xb86152829305c2 0x86218dc07b01f1))) (q (q (w 0xe44149406f80de 0x30416b42198716 0xffc0d383f4863b 0x11ac25e826d0782) (w 0xbcc1c4432d88ce 0x18e03182648673 0x82426f87c50e65 0xd1e262867f0d9e)) (q (w 0x10bc1a980a10011 0x5e60bc83d286af 0xaba1aec52f0489 0xa41a442af800e) (w 0x2b41184029861e 0x2b400786ae8463 0x8c15943498e0a 0xc2618483428047))))) (q (q (q (q (w 0x221a1c0b503d5 0x4bc00443758e12 0xd84278437586ea 0xc0c157831286c3) (w 0x98c0c087ba870b 0x19fc0d087328303 0xcee28e833a84c7 0x602086c10d070d)) (q (w 0x94418a4181807a 0xe1e3d8849c862b 0x85c389817b0ddd 0x18441a8873e8713) (w 0x15521cac56d0b8a 0x60606485430302 0x7d21cbc3c702ad 0x1e9a105c20b0412))) (q (q (w 0x6841f6439f8572 0xdfc0e743a78332 0x29605280fa839f 0x3ee181835505b5) (w 0xdb41bfc3e50b21 0x142a0a2c0c9028a 0x3aa1c6c4d5071a 0x8da099c0e50266)) (q (w 0xdac1b3828b0eda 0xdb413142378ee2 0x154c00f86d284c7 0x12640e5428b895a) (w 0xd3c06f83a28753 0xeae18285b881bf 0x12e404d838d0525 0x26e11c833b0a3a)))) (q (q (q (w 0xe8a0a2c1450aa9 0x6a11cc2d506d6 0x4dc1cb401b8192 0xcee178878485ab) (w 0x17421c6c29d0df1 0x147c19c4397806a 0x25e3fb80968673 0x1ee20ffc1ff0c45)) (q (w 0x5f40ac84fb00aa 0x1c0c2e986b50bd6 0x924216848e82b3 0x18ea124c1c905ea) (w 0xe8e329866f0c2a 0xc7c36980270371 0x5620dcc41104a6 0x6e20acc13d023e))) (q (q (w 0x76c16684a10946 0x18840ac862a8373 0xe6c25983a30c52 0x6e429584110ea6) (w 0x7fc102860b0406 0x37c2bc41598c5a 0x6e626283890cfe 0x112c0a081930345)) (q (w 0x13e20c9c22d0336 0x1b04117419b8692 0x16b43718593015a 0x124c17d825d01be) (w 0x113c1908085064a 0x73406481f70282 0x97610a877e8347 0x8d20b9c11f02e5)))))) (q (q (q (q (q (w 0x116c18b42358696 0x67a166c34b09ba 0x35c348419f86b6 0x9e21a4c3550526) (w 0x2a42cd439b84d6 0x7460e883d68747 0x716178852f0389 0x792134c2690b11)) (q (w 0x7f430e43b982f6 0xeee00e800883fb 0x191a1dfc0110c95 0xa7c35443c58022) (w 0xf1e0088648853f 0xaa1ebc0ad0e91 0x2a416643d9887a 0x1d5408f875d0b2e))) (q (q (w 0x8d429f42cd8832 0xf962a08236846b 0x562001c0030c45 0x11f410743ef88de) (w 0x75c0d380430502 0xd0a021c3c10e42 0x53c0fb41a783b2 0x83e1b383de83af)) (q (w 0x10a140c4190dfd 0xf0425a804b0e52 0x692021c3c907fa 0x6d40ae404b8e2a) (w 0xff41e0804a82bb 0x6961b387368097 0x4c21a1c5190791 0x94402582a70e32)))) (q (q (q (w 0x10c0b483d90056 0x7fc0ed83430406 0xbbc1e084050a46 0x188416686288057) (w 0xac0ac820303fe 0xac29186308057 0x2fc2dd83528057 0x12e27c868a8087)) (q (w 0x13820b4c1350aed 0x15ba177c2170f7e 0x6543638343830e 0x51c3984353839a) (w 0xc420a3c2eb04a2 0xd9e26883590052 0x73c1ae84d70525 0x9d21e4c10f06bb))) (q (q (w 0x70414943d98aa2 0x43c113c227039e 0x1e421f8c52d07bf 0xf22147c359051e) (w 0x8b41ca43598a5e 0x1d3c3b5829906e6 0xf2626284cb0e66 0x1a2133c2670a91)) (q (w 0x764311406984a6 0x16a409083d083b3 0x7ae0f586228243 0x188a05ec1db0179) (w 0x2ec31140b5816a 0x7a60f486228177 0x188a094c1290c45 0x76c098412f825e))))) (q (q (q (q (w 0x2e605c86228263 0x188a1e8c6930c45 0x70c31143f58d8a 0xfee2b886228387) (w 0x188a12bc2570c45 0x76c23140af815e 0xa26144862287fb 0x188a0c2c1db0309)) (q (w 0xdd431141e783ce 0x8e0ed802286eb 0xaba1c2c1db0709 0x76c14542af83b6) (w 0x7f60fe86228517 0x188a0d3c1a70c45 0x76c11d44058e82 0x1a60ed80688477))) (q (q (w 0x140433f82bd0379 0x13e407341bd898a 0xaf634783da83b7 0x7340fb84fb0e4d) (w 0x104605684528813 0x46436f822b0811 0x1e7c3c14409823a 0xe9423b84c70412)) (q (w 0xa64399874f0e26 0x12b418f4299898a 0xa0c02283f506ea 0xaa2022c1e704f2) (w 0xc041c742a98682 0x2dc0c283da871f 0x2de1878317095a 0x16120c2c3310011)))) (q (q (q (w 0xa414944158602 0x127c16f83fd0d22 0xa4a014c4150602 0x106e13786910e7a) (w 0xa4c1bd8029060d 0x1c14480a10d22 0xb7c0044029882a 0xa601483310602)) (q (w 0x2cc00480d50835 0xc4401484150906 0xd6c1a440298602 0x18241dd40a18052) (w 0x612059c30d04f6 0xe04059831304aa 0xc0414982e9037e 0x284014835b06aa))) (q (q (w 0x15541f983248053 0x4f400d847e8143 0x6162da83c88167 0x58a0f9c3a903e5) (w 0x4f40f94163865a 0x944215860c83e7 0x9c0c4813084a3 0x128c3e683d50626)) (q (w 0x68436f42558942 0x6860d78479033a 0x2c2144c4e90879 0xef41e786af053e) (w 0xf6c0c6802c8163 0x4f4315402d825a 0x44c1b1412d8dea 0xc0c09680bf01e2))))))) (q (q (q (q (q (q (w 0xa7e0088624831b 0x19ac33c80c30cb5 0x6342ea829f0c9e 0xc0427386210c5a) (w 0x17bc1c184a30952 0x9ec16582c904d6 0x103420583ff051a 0x143c031809d0506)) (q (w 0xa240f540c384a6 0xb4061812f015e 0x9ac2f780090706 0x9ec25684af051a) (w 0x143c03182830816 0x424078402d84a6 0xc0413a80490616 0x94c13d828307fe))) (q (q (w 0x2be287802d00c6 0x161a061c49509c1 0x4f40f981d5074e 0x18c431282150c56) (w 0x2a431086af023a 0x10d405486c70602 0x29c05783830046 0xffc12d802d0526)) (q (w 0x94c04e828304f6 0x143c0318303095a 0xb615283628047 0x8a057c2c10525) (w 0x1602078c30305c2 0x46408e84990272 0x1eda08cc1e503c2 0x8843084139835e)))) (q (q (q (w 0xb94149418d89ba 0x1acc2fb829503d7 0x63423d81a5036a 0x85c312867d0272) (w 0xb4c17c8119042a 0x189c31586210c5a 0x102c1ff802f0c62 0xe0c03480090152)) (q (w 0xba418080f10906 0x1a628783030046 0x1a8c13f82a7015d 0xc0c2568253081e) (w 0x3c6011850f00c6 0x12b413f86f3015d 0xa9c05b8360815f 0xc0c25482930182))) (q (q (w 0x14542208632816f 0x19342fe81b508f2 0x69600883bf0c6a 0x6d43a184e70cf1) (w 0x18e4338866b0c0a 0x12a418084a3034a 0x7ce0da8742834b 0x18e4338866b0c0a)) (q (w 0x19340f985fc8443 0x88400883bf0c6a 0x128c0d286e10c66 0x81c2fe41a58602) (w 0x7ce00886350c9a 0xb1417282c30349 0x103420583ff016e 0x18c1298069015e))))) (q (q (q (q (w 0x143c181802305a6 0x194a011c0a701e2 0x84c23c87a30882 0x17f420b8119036a) (w 0xefc0f986350c9a 0xa9417b81550022 0x63423d406385a6 0x8e416e81b50272)) (q (w 0x18ac310862d0bee 0x189c318870b042a 0x9ec13580c10c4a 0xbe017834b00c6) (w 0xd6c174877b0525 0x17416d825301f6 0x8c112850f0012 0x1a6172877a80c7))) (q (q (w 0x8613d80470041 0xd041a280d10635 0x3040838021005a 0x174054802f00d2) (w 0xbe1ff84da8043 0x9ec06083410059 0x35413782670652 0x3e2010c02100ba)) (q (w 0x1a61a0834501de 0x9fc0168049008e 0x84207803b013a 0x174017831f0172) (w 0x894287800900c6 0x86129802305b6 0x12402380690525 0x143c004831f0582)))) (q (q (q (w 0x8c16d82a5044a 0x33c088831a8077 0xbdc14982a9068a 0x5b407f4047854a) (w 0x19e4067804d0296 0xb9416182c70442 0x9fc20680470522 0x17401782d30076)) (q (w 0x143c00480630042 0x94c01182db044a 0x1034317403b8402 0x174010803b0506) (w 0x894129850f0012 0x99414140218046 0xeb408083d88077 0xd1413780478c4e))) (q (q (w 0xa4c017827f0682 0xa94169834b00ba 0xec17182f105b6 0x8428782250816) (w 0x89400482530046 0x17da010c50f0046 0xbd4313860b0d92 0x94c13c82d305e2)) (q (w 0x8e1a5840b0042 0xd8c18181bb063d 0x9d435e8315022e 0x8c18c801102aa) (w 0x8fc1ee402f8732 0x2a41a5873f082e 0x304318840b0b36 0x17da01dc2530a62)))))) (q (q (q (q (q (w 0x100408081030492 0x84c01d86330a3a 0x182c06086310e16 0xd2c205802104a6) (w 0xee2cd80a90a62 0x1892024c5310639 0x189c017c02f0076 0x136297833a8077)) (q (w 0x45418f801d00d9 0x1d402683b70516 0xbc4205802104a6 0xa4c134852f0bc6) (w 0x94c01d80fb06b6 0xa4313403b8046 0xbe017803b009b 0xf7424087530c5d))) (q (q (w 0x94c00e80270506 0x18ba00ec59b0816 0x762cd801d06ae 0x7bc0af81470261) (w 0x7c31787310816 0xd8c01687310506 0x9b4024801d0682 0x8c20582530052)) (q (w 0xbc317401d805e 0x14a412a8458803f 0x9e20582530406 0x55421485210909) (w 0x9d413b82cb004e 0x7400f802b06be 0x7620582530046 0x17c12885e306c5)))) (q (q (q (w 0xc7c2a6823b095a 0x7400282af070a 0x76205802104a6 0x12b418282590179) (w 0x94c00e830f062e 0xe6a00ec40b0042 0x2200fc29305c6 0x8e129801d03ce)) (q (w 0x7e00f82eb00d5 0x9e12b84ad07a1 0x9c129801f0045 0x11a00fc40b003a) (w 0xd2c07d829105a6 0x109c1e0806b068a 0x102c01380090942 0x74187834103ce))) (q (q (w 0x8e00f830304a6 0x182c075810101f1 0x9fc0278041007e 0xc7c05480210046) (w 0xc0c18783450682 0x79c013801f0012 0x8e129840b003a 0xc7c01181e90da5)) (q (w 0x102c00e801f0606 0x7e0ec84b0803b 0x17042a1837f0fd5 0x8e056836d0192) (w 0x1da013c0c90165 0x11042c8402f8942 0x11e20b82bc8077 0x22024c07f0c41))))) (w 0x1762cd81c3016a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8412152194057900466201),(8,16979533911),(10,60480052076566),(11,12027628455864977121286),(12,131398552068118),(13,572018181410177049),(14,1974501),(15,9224480046622016954420),(16,1876121),(17,38386973832957083273863189),(18,69825901010991),(19,572013783363690521),(20,1843415),(21,2040039),(22,1135030266232520913),(23,1148548762098712766),(25,47830433603591),(26,22542538678277),(29,4685981958111276752918),(33,9298280527662785986583),(34,1044961021591584820),(35,8449599685440142737517),(36,426024),(37,1787963140483522564),(38,1761376),(40,391835709717291015),(43,885524789128048197636),(46,125908510883892),(51,572019281995571222),(55,56631425908743),(60,1135030266031128724),(62,118203875909655),(65,4685981960860659458085),(66,51682885181459),(67,69826370846779),(69,563012083211083824),(71,270245116311126022),(72,8301971678658546483336),(74,108099036849946628),(75,3468379726514378416132),(76,1148553161084747948),(77,17114734823),(79,17114833111),(80,8560329651540451844118),(81,47833453936665),(82,8191210140627306176654),(83,1253428),(88,3800484171886006312966),(90,10000425012),(93,10000310324),(96,16980353230),(97,68726724984883),(99,572019281996005417),(108,135254360342663),(111,563017030140936269),(112,15503966423),(118,218258896773124),(133,1842001386330562566),(134,1013423728363749521),(144,11601929389519913297691701410009888738903215718406),(148,125905424130100),(149,932341890627543176),(150,126447394299926),(151,125905155432500),(153,15089828488004130512916),(159,31131979875570177766735876),(162,38387195238944507204673558),(164,17593863946245),(166,8523595835),(170,138553499295951),(172,2039920),(174,508929300297293832),(177,9372026980363983839438),(178,563009333827764284),(179,558479892791279660),(180,9408924972660920205351),(183,16980090932),(184,51683154124825),(185,4612140911129562128406),(187,463926289976598566),(188,486444289657118765),(191,123709756670112),(192,2576118588751695866814047979896857),(194,572025879736991831),(195,119988027657779468155691029),(197,60480052568111),(199,56630687506439),(200,62127776063527),(201,69825900986415),(202,562979093835259945),(203,47830433693704),(205,1787958191271911447),(207,15101173908),(208,508950741915131945),(209,311998672632244966467196854297),(211,103365100068916),(212,279807093676060184251115978796),(214,490945142183379022),(216,1824027674583752780),(220,38388006895683750626705461),(222,38388006891177951707627582),(223,119861197504711),(224,140752589529248),(225,14429495348),(226,16175079639),(229,56631426072617),(231,140752589643936),(232,549493036447866899),(234,5838782483),(235,225206922155171862),(236,12013690932),(237,1787942797303676932),(243,13154541620),(244,11074183220),(245,119860794851473),(246,1824010631885045836),(247,17114800369),(253,563017031214661709),(254,138546787024920),(255,2039860),(261,4094124054),(262,53881573187643),(263,53332421566486),(268,14967038156),(269,4612194980714175078420),(270,255033179362054345897000714244),(271,563012082606710829),(273,76171182117838041390915780),(275,17181712544),(280,1769943792292634630),(281,3210012705747663634436),(282,563005482785480745),(283,15053106176229332672544),(286,38085258954455229361668140),(290,1153054010859167904),(294,218258158952452),(302,68725651234869),(305,572025878663061551),(313,8560329696077518348423),(318,567487091509133334),(320,563012082607030340),(323,14429511775),(327,1153060608935755995),(332,572025879736991852),(333,995365345026777189),(335,16980295801),(337,9445818460806594298029),(341,123709890871500),(344,131957302001805),(347,62129655373872),(351,508929300431577105),(358,563012082606710825),(362,27490945146916),(363,15369732311),(372,15101280465),(375,563017027187785773),(383,563012082606833700),(388,9076816019291618295955),(404,122060220711062),(407,15503909014),(411,441403896880578610),(412,17114603665),(414,436896995362414609),(415,563012082607079492),(417,17531379946473711112232981),(419,572025878461775924),(425,37781145733483925388730393),(428,1974497),(430,140753663434912),(435,1139532766213980294),(440,69825095983126),(442,8560320698770512724020),(443,29017724957491957525372972),(444,8412404430827848237072),(446,140202833862860),(451,302088200883787143912926838834),(452,69827377405997),(454,68727664648261),(455,17114521807),(458,2576175538829280073252304631316526),(459,1918646052142645919750),(463,69827377619015),(465,15369691157),(466,572024230469533775),(467,56629546967087),(469,125908846542995),(472,60480052158502),(476,490925348289355796),(479,1139537163924217958),(482,1139533865389334624),(483,1139536064412590180),(491,27203708975707365537128454),(495,2097377),(498,309519165554809363059594805252),(499,495452589698629654),(501,463924642386616327),(503,2040049),(504,2040033),(506,10000318516),(507,55528894308372),(508,9445881440274957778969),(509,120960373014580),(510,684630166488514613),(514,1153061709319864372),(516,4685711708045015556121),(520,238718270792998917),(526,34156176249234388490338350),(531,1108007568553951367),(550,418872699906048006),(551,47832916992025),(559,6308945939),(564,563000534513369133),(569,572019282331623504),(579,16980304077),(580,6912925703),(589,30829748429675369062522886),(597,14430101639),(625,563000534983155748),(635,5838979091),(636,218254736023556),(637,69822545518633),(643,1819524072674279468),(646,1153061708313116862),(649,572025879736934462),(651,1153045214564843673),(665,56631426015279),(666,47834259308569),(667,216055242866692),(668,218254266122244),(670,213858904293420),(673,572010484829044761),(677,3285261),(686,3350817),(688,30225285519868054475153412),(690,123315045795677840750624845),(693,216057927548972),(695,217707194990636),(697,222105241501740),(698,224854020571180),(701,51682885484566),(702,3285297),(705,463918595072925721),(707,215419098215602639894023913476),(709,47834259144711),(711,563012082607030308),(712,572017632124526614),(716,572025878663061566),(718,405366852517666820),(719,56631627259945),(720,1153061699789250623),(722,3252551),(723,3318087),(726,222657145061452),(729,3320801288466613714948),(730,572025879535558743),(731,68726054076475),(732,125908847050900),(734,141304357847136),(736,51682885287961),(737,135254830145559),(743,563012082606768164),(745,55529364168745),(749,18135842856281025699545094),(750,454892702778163205),(752,56628070391816),(754,47833453633555),(760,14430036070),(777,56628405936150),(798,47832111587335),(834,69826370846742),(835,15101321420),(836,51682885394454),(837,4161183766),(844,136350247354464),(845,141295700902008),(848,30829305680793252013326340),(850,11207614486),(851,572017631654699070),(854,274751466596843564),(855,3557064724),(859,118210855846020),(861,508929300297359377),(862,15504023716),(864,68723436593172),(865,69825498669118),(867,4026966036),(869,74357719601440902301278233),(870,135254830145686),(875,12818202662),(877,33854018585810625662386222),(879,4161183782),(881,31133160660864922755940356),(883,76171182117838041390874820),(885,454892702644117542),(886,563012082606932016),(887,4026966052),(890,3557081110),(894,56629009915926),(901,563000534983155732),(902,572024230469533743),(903,563017031214342189),(904,4612194981816908029993),(905,69827377856572),(909,486444287844851717),(913,255033179472752825838554259477),(918,60480052314153),(921,69827377872990),(925,572025879736934494),(936,68723436593188),(938,4612194980714644938793),(939,4685936918815998025753),(942,563009333827960868),(947,572019281996062761),(949,8523726907),(950,1837530776884428881),(953,1842020078028251140),(954,567488191557648428),(955,567488191758975020),(958,68726724976693),(960,1153061709319618748),(963,4160954387),(964,1080994217999442092),(965,140754200477925),(970,9408965508355497582782),(972,391835709247488007),(978,123616465476733266517180420),(980,222104771739692),(981,26391030702085),(982,1148550411634393254),(985,1148550408748531872),(990,1918646052692401733636),(995,47830903496724),(996,123710025187532),(998,1112516666678870180),(999,567488191758958631),(1001,311987186287233942722688786454),(1003,558479892791279653),(1004,558480992504234021),(1005,495452589698260999),(1011,508967235126427693),(1012,30830929165428868816117799),(1013,38387158331941709458644996),(1014,2072801),(1016,3763527633344072458260),(1019,51682885386247)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2742652,get4 s2742652 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2742652 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x8dc09980510215 0x18e0a483e480a3 0xea034c36d0b21 0x5c436d403b86da) (w 0x1b7c01c868a80d7 0x1b60be81788073 0x13ba03ac2010c41 0x141a03bc4ed0f12)) (q (w 0x188203fc22d0712 0x96c0b4409d8252 0xbc11480a303f2 0x12e422a80c90d96) (w 0x21e1048086805f 0xc042438367037d 0x107c23940af84de 0x25600980948167))) (q (q (w 0xa432e40b78072 0x2f620986208173 0x62a067c5150809 0x4742c340d18896) (w 0x3ae0e3862081ab 0x1882077c40f0c41 0x80c31040f1880e 0x17e02f862081f3)) (q (w 0x1882032c0650c41 0xaec03540fb82c2 0x98c2da854301be 0x56a035c4c506da) (w 0x78a07fc7ab0f7a 0x3e05680e7001e 0x32429a83e30de9 0x4430e4107892e)))) (q (q (q (w 0x126436b87948223 0x4f439681cb087e 0x22c0ce86ea822b 0x1df43ba4119835e) (w 0x352094c419043e 0x35635786c7042a 0x4c619182b90641 0x4ce2128123079d)) (q (w 0xaca09cc09f0789 0xb9c155407380e6 0x44c28b8245076a 0x9140e787c8828f) (w 0x3ea089c113028e 0xd5417440fb8d4a 0x7041be83b7076a 0x52619a8336828f))) (q (q (w 0xd341a784dd0351 0x3960cd80e48297 0x1abc36082170ac1 0x96c08a415f8d8e) (w 0x12ec19583290952 0x55a08ac613017e 0x55e3e78777035e 0x15a0b0c1510d5d)) (q (w 0xe740fd4057823a 0x14c03186e3092a 0x160c2e081d503ee 0x83c09e84890bc2) (w 0x74c3ba40638192 0x65a0b4c1f903ee 0x6520b6c0530f56 0x76c2b74171839a))))) (q (q (q (q (w 0x2402f827a82f3 0xc3c0f3802d0d6e 0xa4c12783010386 0x57c1d18628805b) (w 0x1a2c2f883a70252 0x18b404f84f50c62 0x35c004800b04b6 0x2fc1808327084e)) (q (w 0x7a005c4bb0d9a 0x17435b84d50786 0xc9c00581c3005a 0xa41c7809f084e) (w 0x2e07083010976 0x135428582290d15 0xa8c19380bf037e 0x147404c80bd0d9a))) (q (q (w 0x2c18084bb01d6 0x7e27c86f48017 0x122016c30900f1 0x454315400b8016) (w 0x7f202fc0e10016 0xc9c02e80af0006 0xc0425d8319084e 0xb2005c05f0016)) (q (w 0xfd41fd81d90786 0x109c19386b700ba 0xc0425d80e10386 0x17c00584d9005b) (w 0xa402f802d0272 0xff4188400b8726 0x9fc13c8065054a 0x93c180826d065e)))) (q (q (q (w 0x1abc3eb86c6805b 0x196043816680bf 0x1e60f087d903c5 0x21e10a82170add) (w 0x3e4317409989f2 0x184c1b285c2815f 0xac3158633018e 0x31413040d7896e)) (q (w 0x18bc06b862c818b 0x1db405940d7815e 0x1e2a059c3690362 0x184a08ac4b70a32) (w 0x10e015866d0086 0xac31587110c51 0x27c31684f50086 0x18bc05780d7022a))) (q (q (w 0x1cca021c62f07de 0x176a04fc44706e6 0x7343e940af8f32 0x1a640a340d78192) (w 0x43c0a341158a3e 0x74410e410f8a3e 0x51e297835c8273 0x3e4064802b0259)) (q (w 0x10c31282050c16 0x83c371402b8c5e 0x7340648543001e 0x1b8a021c36d010a) (w 0x2161a7839d010a 0x3e63ae81dd09c9 0x1fc2096c36d0289 0x13f40c240238046)))))) (q (q (q (q (q (w 0x15bc24d801e828b 0x3cc27c8558803f 0x8ac10883690d16 0x1bbc00984cd029a) (w 0x3ce0e681e10156 0x2ac10e817b0105 0x73437781e10026 0x59e0ba87e68107)) (q (w 0x13fa059c0b30e75 0xd4a0bac44706de 0xefc336417b81e6 0x62e14f863082fb) (w 0x11a42b787750095 0x1942025c1cd04ba 0x1b040bc418d8fda 0x30e06181e082f3))) (q (q (w 0x66e33d800b0ca1 0x53421183330379 0x5363be825d0456 0x6763be81ad04b9) (w 0x19720d2c00b0c65 0x8320d4c6470016 0x6b63c386c30b66 0x1c8a0d8c21501e5)) (q (w 0x69431241bb839a 0x85c1dc80c2834b 0x1d4405b81f48187 0x4ca05bc1cd0456) (w 0x6343234133877a 0x2c3f6865c831b 0x8620dec19b031a 0xa4a0dfc0e1090e)))) (q (q (q (w 0x3841c8838b005a 0x38618c818a805b 0xaa016c0f10059 0x6fc31540f18316) (w 0x70617681ea837f 0x65a0dfc1bf0c61 0x58606486f502c2 0x192078c1bf01e1)) (q (w 0x11043b5808302ce 0x2c31981cd0326 0x1e40d640658056 0x17e0e686c700be) (w 0x17c0dd81dd01e5 0x1bc0588123024a 0x18a40e68193077a 0x194316801d0c66))) (q (q (w 0x1894078802b0016 0x63202fc02b0022 0xac02680658022 0x1e61d18654809b) (w 0x132041c00b0171 0x1892026c63100be 0x8c02fc62b005a 0x1dd401c801e8047)) (q (w 0x3a41ce804a803f 0x66435080330fee 0x32405680ab0dea 0x17c0e687f1089e) (w 0x5e2011c04d0046 0xef42ee806f00b2 0xce1c481cd0326 0x18b4019801d0c51))))) (q (q (q (q (w 0x151407280b30206 0x14f42b785750ae6 0xe240e681930376 0x8c01581a50362) (w 0x37c0214033809a 0x1f1a021c4c506da 0xdac1ce834f07ae 0x3c10781a30096)) (q (w 0x1bd40a08143039a 0x782021c0430192 0xe840a581910762 0xca02cc4450d82) (w 0x8e02680230086 0x3a412f849707d5 0x8dc3b9810b0f4a 0xc92019c0ab015a))) (q (q (w 0x10e107839d010a 0xf9c08585650dc5 0x83c05580ad0fb6 0x194a019c03301ba) (w 0x17e0418647021e 0xb632b802d0c8d 0xb4037c0290c49 0xe7c130402d8046)) (q (w 0x3c2d381f107da 0x64c0af807f0002 0xa6420c8513039a 0x6015805f0882) (w 0x5e427c804f01f5 0x2f407586550bba 0x1b042b781cd003a 0x7340c986af022e)))) (q (q (q (w 0x18b431280c30052 0x71432e404f8002 0x18b4312804f0016 0x1e2000c02b0002) (w 0x5340dd404f8052 0xa403c813301a2 0xb4000805f0c4a 0x6011804d0056)) (q (w 0x2b422781450fd5 0xb602680010fe2 0x49c20f81ed0ac5 0x1c3c06b86ef09c2) (w 0x12c2c583350926 0x1bd40cc86a10252 0xb40e6844f0192 0x43f880ab015a))) (q (q (w 0x189a016c04d0046 0xc40748101028e 0x8ac11686f50936 0x1e622780c90712) (w 0x1c40db80890209 0x172c2a5857d0aba 0xa8415a83510b8e 0x35c00f84e1033a)) (q (w 0xcd4249832505de 0x12c2c5803d01d2 0x6643508031006e 0x113c06480790dea) (w 0x2ac016862d039a 0x8c02687f1015a 0x3c09c401f8002 0x41c01283890456))))))) (q (q (q (q (q (q (w 0x13140e6844f0192 0x30c06b86c6804b 0xd44142819c805b 0x42c2c685cb045e) (w 0x12c0a4802d0462 0x3c37a81430282 0x73422780c9020e 0x134000801f004a)) (q (w 0x61c04340018046 0x5e40a88408801f 0xd2c08b8046803f 0x8e12e87510efa) (w 0x10440b980990ba5 0x6c40074025839a 0x7c357400f82f6 0x734208838909f6))) (q (q (w 0x3c0278646803f 0xe2427d8025003e 0x3e026806f0002 0x13ec1c4822b0685) (w 0x4007844f02c2 0x694015400f809a 0x2b414e824c803f 0x86c17f808701f2)) (q (w 0x1d5408f81190832 0x65424a870e804b 0x7e007801e805b 0xc611a821701ad) (w 0x18a401bc01d0c59 0x7c000804d0062 0x43c3194031801e 0xce42fb4047801e)))) (q (q (q (w 0xe74344404b8c66 0x7940ef84e301ba 0x10c23884e4809f 0x6bc05780dd0066) (w 0x144027811d005a 0x1c2c02c80ae8067 0x56a021c051005a 0x2ac0718023027e)) (q (w 0x18ac01980430152 0x13c08b811d0d7a 0xb4314825300a2 0x11c01880250c4e) (w 0x35c0268001003e 0xc400f800f005a 0x6305804d0002 0x44a007c07d0e59))) (q (q (w 0x84000401f8a5e 0x77c04a81e08047 0x334012c00101b6 0x36c04b402d839a) (w 0x7840ef80130002 0x1d40004013839a 0x18ac2cf86288063 0xcbc00080310042)) (q (w 0x1894019c00101a6 0xac019818a8087 0x36c05b86c08057 0xe401240338002) (w 0x6e2012c1cd0d16 0x7c41078325073e 0x15bc06a8539006a 0x16641b6803308be))))) (q (q (q (q (w 0x73431e817109f6 0x8c31440338062 0x6ac3d986328047 0x21c13e80ed0f56) (w 0x174c1fb82d50426 0x40848023023e 0xcc0188171039a 0xde2011c62d0086)) (q (w 0x2a4006815d0042 0x2fc065811d01aa 0x734043827d01da 0xcc018802302e2) (w 0xe1a006c0430002 0xdac264825d069e 0x184c107877505fa 0xb4012808f0026))) (q (q (w 0x5c400080db001a 0xcc01881cd0c7a 0x75402b400d8086 0x4dc16a815b05ba) (w 0x406d81af0342 0x4e01881cd0c7a 0x163c09484f70899 0x3408f83f705fe)) (q (w 0x73431e80230026 0x3602180330062 0x189c000801f0c59 0x84314400d801a) (w 0x340008031059a 0x3605380018056 0x94c1ff82230089 0x362009c0010782)))) (q (q (q (w 0x94c02e80ef0f9a 0x1944000809d0602 0x19c00780c6803f 0x58a007c6730882) (w 0x19b401482d702aa 0x2c0cd801d001e 0x5f2007c01f0ca2 0x12400e80270026)) (q (w 0x3430e800f0632 0x5b429b401f8002 0x5a411781b30b1a 0x7dc0fc844503a6) (w 0x63c09e801503aa 0x430e80490192 0x9cc18280088043 0x1aec15686070b72))) (q (q (w 0x4bc1ea82230dce 0x1af41ff811703d2 0x7c010817d0782 0x12400e867304a6) (w 0x3430e800f0632 0x4024400f8002 0x17425580c0803b 0x1894000800f05ae)) (q (w 0x7fc317800f0022 0x29c305400f8002 0x4dc3d4401f8002 0x1aa010c1f903ea) (w 0x1662011c0c9025a 0x27c1b6803b0302 0x4c400b40258192 0x14e417e81d50bca)))))) (q (q (q (q (q (w 0x1cea00bc0c90b4a 0x312015c05d050e 0x12642b581f70b46 0xfb41f48421073e) (w 0x1104115822d0532 0xb6325813d0a26 0x4007802b0c55 0x6940078037005a)) (q (w 0x11bc26c80128057 0x74015800f006e 0x37c3f4402b803e 0x1a42a1836d0036) (w 0x18aa016c4c50192 0x11bc26c80138026 0x740078027006e 0x1702018c01f0056))) (q (q (w 0x4f437e80150b42 0x18c0d981688067 0x32409e8015088a 0xfd41d58374806b) (w 0xf543738273055a 0x17dc12983ff0446 0xcf401a862b0782 0x7c015801d09b2)) (q (w 0xdc2378031001e 0x41cb40318002 0x41400b855a806b 0xd43e380e700a6) (w 0x4f424481d5057e 0x136400980178192 0xac018846f001e 0x3e00e8037003e)))) (q (q (q (w 0x4e2d683770041 0x7fa007c00f0c5d 0x7fc00740218002 0x184004400f8002) (w 0x405a402b80b6 0xd600080ba8063 0xa01bc00102dd 0x435640038002)) (q (w 0xee00083468073 0x69a021c00103f9 0x406740458002 0x600080fe808f) (w 0x22024c1a90cb5 0x7a004c031006a 0x189c00e800f0006 0xd6088861a8063))) (q (q (w 0x19aa013c0270cd9 0x3240138011025a 0x282008c00d006a 0xdb406480110806) (w 0x18b400e800d006a 0x8c00f40118062 0x460ac80110062 0x3c33183c70cc9)) (q (w 0x150c0ba81208047 0x125c17d82fd00d2 0x4ec0cc822b0926 0x8c2e0857b0642) (w 0xd41b680c90632 0xc400e8011001a 0x9400f400d8042 0x960188011001a))))) (q (q (q (q (w 0x6141a684470059 0x943ab836d0076 0xc4008800d003e 0x46014800d8c4e) (w 0x18c2012c3590019 0x9431640278fda 0x1892014c767004b 0x111c35340118022)) (q (w 0x482016c011004a 0xf4224849903a6 0x1a140fc81f5005a 0xdc400e87870146) (w 0x32425f8023004a 0xe6418c80650086 0x482016c011001a 0x117c1908325092e))) (q (q (w 0x111c00d84fd0276 0x440648371004a 0x12640eb401b8456 0x4c14b83cd07a6) (w 0x164423a81b306e6 0x94006839908ee 0x72009c01106e2 0x8c03280430036)) (q (w 0x8b425f80110632 0x6e0068399005a 0x164400983730839 0xb4116822b0036) (w 0x10c00e80c906e2 0x8c006839900ca 0x9425f80110632 0xe41c6806c8027)))) (q (q (q (w 0xe940068399072a 0x4c20c84c50e1a 0x3241b8820b004a 0x4c01284190e26) (w 0x3c31440118022 0x4c008801e8027 0x6e013800c8023 0xbcc03d805b0121)) (q (w 0x204052802a8047 0x1a1c149812b021a 0x5fc0118009033e 0xa02011c00d05e6) (w 0x93c34383b30696 0x9400886630496 0x1ca013c00f001a 0x1a1c1d7816b0872))) (q (q (w 0x10407b80fd01ea 0x5fc013827b007e 0x3411384d908de 0x3c0028007004a) (w 0x1e3768024800b 0xeca002c2710009 0x240cf86870536 0x6d400382d3000a)) (q (w 0x90c12380230c0a 0x198c0068025044e 0xe6434c800f0022 0x3400e80290cd6) (w 0x3c008801b0cc6 0x1eb2002c00d07e2 0x1704192813504b6 0x1e064802f06ca)))))))) (q (q (q (q (w 0xcfc036849904f9 0x26002841902ca 0x4f40fc853302d1 0xf7a006c01d000a) (w 0x1431940118a36 0x18a40bb800c8037 0x4f41fc801507c2 0xc06484030c56)) (q (w 0x18aa006c00f003a 0x724003848d0032 0x3242fb800d05ea 0x74001851d067a) (w 0x1e00f801b001e 0x26c32b85bd0065 0x2c00386470192 0x18b400e801f0036))) (q (q (w 0x6c0f7862e800f 0x18b2003c0070c5a 0x1e003801b0022 0x3c00280030091) (w 0x7c0708003803a 0xb44120850c8017 0xac0468093059e 0x11419e86050382)) (q (w 0x1dc15881890306 0xdc02384cf0f02 0x196c34d8677051e 0x11bc001800b0cf2) (w 0x74007801f000e 0xb642ce400b800a 0x106437682b702da 0x8ca006c01d000e)))) (q (q (q (w 0x65c2e781570e36 0x5a409d8153029e 0x2400681b3035e 0x1c064820f0832) (w 0x3600f8005003a 0x411e82fd0b6d 0x2409b811b0796 0x1aec0cb808b056e)) (q (w 0x32402a81b5057e 0x7400280070832 0xc00686268003 0xe0058013003e) (w 0xc1cc80e10379 0xe6402f4009800a 0x199a005c0050006 0x140078003021e))) (q (w 0x5c000804a801b 0x1c00f80030732 0x14006800b0012 0xe6408a4001803a) (w 0x1400080030cf2 0x42 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h27 h28 h44 h52 h58 h59 h64 h78 h79 h92 h96 h100 h106 h108 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u130 := (R Z3330 u207 207)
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
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2742652 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u96 (R u92 Z1437 92) 96),Z2678,Z3911⟩,⟨(R u79 Z335 79),(R (R u100 Z1869 100) u108 108),Z2899,(R u79 Z335 79)⟩,⟨Z777,(R u121 (R u106 Z2093 106) 121),(R (R (R Z3233 u59 59) u64 64) u191 191),Z777⟩,⟨(R u85 Z1105 85),Z2413,Z3551,(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z66 65),Z1533,Z2768,(R (R Z3943 u14 14) u78 78)⟩,⟨(R u65 Z434 65),(R u37 Z1913 37),(R u121 Z2936 121),(R u65 Z434 65)⟩,⟨Z899,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3301,Z899⟩,⟨(R u21 Z1144 21),Z2450,Z3641,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u96 (R u92 Z1638 92) 96),Z2811,Z4043⟩,⟨(R u27 Z515 27),(R u101 Z1985 101),(R (R Z3099 u108 108) u122 122),(R u27 Z515 27)⟩,⟨(R u27 Z954 27),(R u101 Z2304 101),Z3327,(R u27 Z954 27)⟩,⟨(R u96 Z1222 96),(R u121 Z2516 121),Z3703,(R u96 Z1222 96)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z1787 u33 33) u36 36),Z2850,Z4144⟩,⟨Z570,(R u100 Z2042 100),(R (R (R Z3180 u58 58) u64 64) u190 190),Z570⟩,⟨Z1038,(R u106 Z2372 106),Z3491,Z1038⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2606,Z3817,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1449 21),Z2684,Z3917⟩,⟨(R Z376 u136 136),(R u37 Z1879 37),Z2908,(R Z376 u136 136)⟩,⟨(R u96 (R u79 Z809 79) 96),(R u121 Z2109 121),Z3259,(R u96 (R u79 Z809 79) 96)⟩,⟨(R u85 Z1109 85),(R u79 Z2418 79),Z3602,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1553,Z2790,(R (R Z3953 u14 14) u78 78)⟩,⟨Z459,(R u101 Z1936 101),(R u121 Z2940 121),Z459⟩,⟨Z924,(R Z2218 u108 108),Z3307,Z924⟩,⟨(R u85 Z1171 85),(R (R Z2459 u64 64) u176 176),Z3651,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1656 96),Z2815,Z4125⟩,⟨(R u27 Z522 27),(R u101 Z1995 101),(R u57 Z3112 57),(R u27 Z522 27)⟩,⟨(R (R Z983 u81 81) u91 91),Z2325,Z3373,(R (R Z983 u81 81) u91 91)⟩,⟨(R u96 Z1228 96),Z2548,Z3747,(R u96 Z1228 96)⟩⟩,⟨⟨(R u100 Z186 100),(R u100 Z1797 100),(R Z2855 u117 117),Z4150⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u100 Z2048 100),Z3204,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1060 85),Z2385,Z3505,(R u85 Z1060 85)⟩,⟨(R u92 Z1328 92),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3823,(R u92 Z1328 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1470 u157 157),(R u100 Z2690 100),Z3930⟩,⟨Z404,(R u101 Z1895 101),(R u57 Z2923 57),Z404⟩,⟨(R u96 Z820 96),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3263,(R u96 Z820 96)⟩,⟨(R u21 Z1130 21),(R u79 Z2426 79),Z3610,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u96 (R u79 Z1582 79) 96),Z2794,(R (R Z3959 u14 14) u78 78)⟩,⟨(R (R Z484 u14 14) u42 42),(R u101 Z1941 101),(R (R u121 Z2945 121) u122 122),(R (R Z484 u14 14) u42 42)⟩,⟨(R Z930 u81 81),Z2222,Z3311,(R Z930 u81 81)⟩,⟨Z1194,Z2465,Z3666,Z1194⟩⟩,⟨⟨Z149,(R u100 Z1750 100),(R Z2829 u53 53),Z4131⟩,⟨(R u79 Z543 79),(R u101 Z2000 101),(R u121 Z3137 121),(R u79 Z543 79)⟩,⟨Z992,(R (R Z2351 u14 14) u42 42),Z3412,Z992⟩,⟨(R u57 Z1245 57),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3754,(R u57 Z1245 57)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u100 Z1801 100),Z2863,Z4162⟩,⟨(R Z613 u108 108),(R u100 Z2054 100),(R Z3209 u122 122),(R Z613 u108 108)⟩,⟨Z1076,Z2394,Z3522,Z1076⟩,⟨(R u27 Z1358 27),Z2642,Z3866,(R u27 Z1358 27)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R (R Z1521 u14 14) u32 32),Z2764,Z3936⟩,⟨(R u1 Z414 1),(R u37 Z1907 37),(R u57 Z2927 57),(R u1 Z414 1)⟩,⟨Z894,Z2170,(R u96 Z3297 96),Z894⟩,⟨(R u21 Z1140 21),Z2435,Z3632,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u96 (R u79 Z1589 79) 96),(R Z2801 u117 117),Z4031⟩,⟨(R u106 Z501 106),(R u37 Z1969 37),(R u121 Z3036 121),(R u106 Z501 106)⟩,⟨Z943,(R u37 Z2285 37),Z3321,Z943⟩,⟨(R Z1206 u32 32),(R Z2487 u108 108),Z3690,(R Z1206 u32 32)⟩⟩,⟨⟨(R Z164 u36 36),(R u106 Z1758 106),Z2840,Z4137⟩,⟨(R u79 Z556 79),Z2025,Z3158,(R u79 Z556 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u106 Z2361 106),Z3445,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1271 121),(R Z2591 u122 122),Z3810,(R u121 Z1271 121)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R u100 Z1865 100) u108 108),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4166⟩,⟨(R u79 Z772 79),Z2064,Z3226,(R u79 Z772 79)⟩,⟨(R u21 Z1081 21),(R Z2408 u15 15),Z3546,(R u21 Z1081 21)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2646,Z3900,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u96 (R u92 Z1438 92) 96),(R u100 Z2679 100),Z3914⟩,⟨Z336,(R (R u100 Z1870 100) u108 108),Z2901,Z336⟩,⟨Z795,(R u121 (R u106 Z2096 106) 121),(R (R (R Z3234 u59 59) u64 64) u191 191),Z795⟩,⟨(R u85 Z1106 85),(R u79 Z2415 79),Z3598,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z67 65),(R u96 Z1539 96),Z2770,(R (R Z3944 u14 14) u78 78)⟩,⟨(R u65 Z437 65),(R u37 Z1914 37),(R u121 Z2937 121),(R u65 Z437 65)⟩,⟨Z901,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u96 Z3303 96),Z901⟩,⟨(R Z1154 u151 151),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3644,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z117 65),(R u96 (R u92 Z1639 92) 96),Z2812,Z4046⟩,⟨Z516,(R u101 Z1986 101),Z3105,Z516⟩,⟨(R u27 Z956 27),(R u101 Z2310 101),Z3328,(R u27 Z956 27)⟩,⟨(R u96 Z1223 96),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3706,(R u96 Z1223 96)⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z1788 u33 33) u36 36),Z2851,Z4145⟩,⟨Z576,(R u100 Z2043 100),(R (R (R Z3181 u58 58) u64 64) u190 190),Z576⟩,⟨(R u21 Z1046 21),(R Z2379 u78 78),Z3495,(R u21 Z1046 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2610,Z3818,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1452 21),(R u100 Z2685 100),(R (R Z3918 u14 14) u78 78)⟩,⟨Z401,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2909,Z401⟩,⟨(R u96 (R u79 Z811 79) 96),(R u106 Z2150 106),Z3260,(R u96 (R u79 Z811 79) 96)⟩,⟨(R u85 Z1111 85),(R u79 Z2421 79),Z3604,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u27 Z1566 27),Z2791,(R (R Z3954 u14 14) u78 78)⟩,⟨Z462,(R u101 Z1937 101),(R u121 Z2941 121),Z462⟩,⟨Z927,(R Z2219 u108 108),(R u96 Z3308 96),Z927⟩,⟨Z1182,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3661,Z1182⟩⟩,⟨⟨(R u65 Z130 65),Z1712,Z2824,Z4126⟩,⟨(R u27 Z528 27),(R u101 Z1996 101),(R u57 Z3117 57),(R u27 Z528 27)⟩,⟨(R (R Z984 u81 81) u91 91),Z2329,Z3376,(R (R Z984 u81 81) u91 91)⟩,⟨Z1235,Z2551,Z3749,Z1235⟩⟩,⟨⟨(R u100 Z187 100),(R u100 Z1798 100),(R Z2856 u117 117),Z4151⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u100 Z2049 100),(R Z3205 u122 122),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1062 85),Z2387,Z3517,(R u85 Z1062 85)⟩,⟨(R Z1339 u122 122),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3824,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1500,(R u100 Z2692 100),Z3931⟩,⟨Z405,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2924 57),Z405⟩,⟨(R u96 Z822 96),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3292,(R u96 Z822 96)⟩,⟨(R u21 Z1131 21),(R u79 Z2427 79),Z3611,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1583 96),Z2795,(R (R Z3960 u14 14) u78 78)⟩,⟨(R u106 Z489 106),Z1957,(R u121 Z3026 121),(R u106 Z489 106)⟩,⟨(R Z932 u81 81),(R u37 Z2278 37),Z3317,(R Z932 u81 81)⟩,⟨Z1195,(R Z2483 u108 108),Z3668,Z1195⟩⟩,⟨⟨Z155,(R u106 (R u100 Z1752 100) 106),(R Z2832 u53 53),Z4132⟩,⟨(R u79 Z545 79),Z2011,(R u121 Z3138 121),(R u79 Z545 79)⟩,⟨Z995,(R (R Z2354 u14 14) u42 42),Z3415,Z995⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3756,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z1810,Z2869,Z4163⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u100 Z2055 100),(R Z3210 u122 122),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1077 21),Z2399,Z3524,(R u21 Z1077 21)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2643,Z3868,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1524 u14 14) u32 32),Z2765,Z3937⟩,⟨(R u1 Z415 1),(R u37 Z1908 37),(R u57 Z2928 57),(R u1 Z415 1)⟩,⟨Z896,Z2183,Z3298,Z896⟩,⟨(R u21 Z1141 21),Z2437,Z3633,(R u21 Z1141 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u79 Z1595 79),(R Z2802 u117 117),Z4033⟩,⟨(R u106 Z505 106),(R u37 Z1970 37),(R u121 Z3037 121),(R u106 Z505 106)⟩,⟨(R u27 Z944 27),(R u37 Z2287 37),Z3322,(R u27 Z944 27)⟩,⟨Z1214,Z2488,Z3694,Z1214⟩⟩,⟨⟨(R u100 Z174 100),Z1765,Z2841,Z4138⟩,⟨Z565,Z2026,Z3166,Z565⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u106 Z2366 106),Z3471,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1288,(R Z2592 u122 122),Z3811,Z1288⟩⟩,⟨⟨(R u79 Z331 79),(R (R u100 Z1866 100) u108 108),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4167⟩,⟨(R u79 Z774 79),(R u57 Z2076 57),Z3227,(R u79 Z774 79)⟩,⟨(R u21 Z1083 21),Z2409,Z3547,(R u21 Z1083 21)⟩,⟨(R u96 (R u92 Z1431 92) 96),Z2674,Z3901,(R u96 (R u92 Z1431 92) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 (R u92 Z1439 92) 96),(R u100 Z2681 100),Z3915⟩,⟨(R u79 Z343 79),(R u37 Z1873 37),Z2906,(R u79 Z343 79)⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u121 (R u106 Z2100 106) 121),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1107 85),Z2416,Z3599,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u96 Z1541 96),Z2771,(R (R Z3951 u14 14) u78 78)⟩,⟨(R u65 Z443 65),(R u101 Z1933 101),(R u121 Z2938 121),(R u65 Z443 65)⟩,⟨Z903,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u96 Z3305 96),Z903⟩,⟨(R u85 Z1158 85),(R (R Z2457 u44 44) u176 176),Z3645,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u96 (R u92 Z1643 92) 96),Z2813,Z4049⟩,⟨(R u27 Z520 27),(R u101 Z1987 101),(R u57 Z3106 57),(R u27 Z520 27)⟩,⟨(R Z959 u17 17),(R u101 Z2311 101),Z3351,(R Z959 u17 17)⟩,⟨(R u96 Z1225 96),Z2541,Z3742,(R u96 Z1225 96)⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z1789 u33 33) u36 36),Z2852,Z4146⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u100 Z2044 100),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1050 21),Z2382,Z3500,(R u21 Z1050 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2613,Z3820,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1456 21),(R u100 Z2687 100),Z3922⟩,⟨Z402,(R u101 Z1889 101),Z2910,Z402⟩,⟨(R u79 Z812 79),(R u106 Z2161 106),Z3261,(R u79 Z812 79)⟩,⟨(R u85 Z1112 85),(R u79 Z2424 79),Z3608,(R u85 Z1112 85)⟩⟩,⟨⟨Z87,(R u27 Z1571 27),Z2792,(R (R Z3957 u14 14) u78 78)⟩,⟨Z473,(R u101 Z1939 101),(R u121 Z2942 121),Z473⟩,⟨Z928,(R Z2220 u108 108),(R u96 Z3309 96),Z928⟩,⟨Z1188,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3663,Z1188⟩⟩,⟨⟨Z139,(R (R (R Z1734 u33 33) u36 36) u42 42),(R Z2827 u53 53),Z4129⟩,⟨(R u27 Z532 27),(R u101 Z1998 101),(R u57 Z3118 57),(R u27 Z532 27)⟩,⟨Z989,Z2332,Z3382,Z989⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3750,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z188,(R u100 Z1799 100),(R Z2858 u117 117),Z4152⟩,⟨(R u92 Z594 92),(R u100 Z2050 100),(R Z3206 u122 122),(R u92 Z594 92)⟩,⟨(R u85 Z1066 85),Z2388,Z3519,(R u85 Z1066 85)⟩,⟨(R u27 Z1353 27),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3825,(R u27 Z1353 27)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1507,Z2695,Z3932⟩,⟨(R u1 Z408 1),Z1905,(R u57 Z2925 57),(R u1 Z408 1)⟩,⟨(R u96 Z823 96),(R (R u106 Z2168 106) u122 122),(R u96 Z3294 96),(R u96 Z823 96)⟩,⟨(R u21 Z1132 21),(R u79 Z2428 79),Z3612,(R u21 Z1132 21)⟩⟩,⟨⟨(R u1 Z99 1),(R u96 (R u79 Z1587 79) 96),Z2796,Z4024⟩,⟨(R u106 Z495 106),(R u37 Z1960 37),(R u121 Z3027 121),(R u106 Z495 106)⟩,⟨Z936,(R u37 Z2281 37),Z3318,Z936⟩,⟨Z1201,(R Z2484 u108 108),Z3670,Z1201⟩⟩,⟨⟨Z158,(R u106 (R u100 Z1753 100) 106),Z2837,Z4133⟩,⟨Z547,Z2019,(R u121 Z3143 121),Z547⟩,⟨Z1001,(R u106 Z2356 106),Z3417,Z1001⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z2588 u122 122),Z3773,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z1817 u97 97),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4164⟩,⟨(R (R Z669 u69 69) u78 78),(R u100 Z2056 100),Z3211,(R (R Z669 u69 69) u78 78)⟩,⟨(R u21 Z1078 21),(R Z2404 u15 15),Z3525,(R u21 Z1078 21)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2644,Z3895,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1526 u14 14) u32 32),Z2766,Z3938⟩,⟨(R u1 Z421 1),(R u37 Z1910 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u1 Z421 1)⟩,⟨Z897,Z2188,(R u96 Z3299 96),Z897⟩,⟨(R u21 Z1142 21),Z2439,Z3635,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u79 Z1599 79),(R Z2803 u117 117),Z4041⟩,⟨(R Z506 u78 78),(R u37 Z1972 37),(R u121 Z3039 121),(R Z506 u78 78)⟩,⟨(R u27 Z945 27),(R u37 Z2290 37),Z3323,(R u27 Z945 27)⟩,⟨(R u96 Z1216 96),(R u57 Z2490 57),Z3697,(R u96 Z1216 96)⟩⟩,⟨⟨(R u100 Z176 100),Z1782,Z2842,Z4140⟩,⟨Z566,Z2031,Z3178,Z566⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u106 Z2367 106),Z3475,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1305,(R Z2593 u122 122),Z3813,Z1305⟩⟩,⟨⟨Z333,(R u100 Z1867 100),Z2893,Z333⟩,⟨(R u79 Z775 79),(R u57 Z2080 57),Z3231,(R u79 Z775 79)⟩,⟨(R u21 Z1085 21),Z2411,Z3548,(R u21 Z1085 21)⟩,⟨(R u96 (R u92 Z1432 92) 96),Z2675,Z3908,(R u96 (R u92 Z1432 92) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u92 (R Z1444 u91 91) 92),(R u100 Z2683 100),Z3916⟩,⟨(R Z375 u136 136),(R u37 Z1875 37),Z2907,(R Z375 u136 136)⟩,⟨(R u79 Z808 79),(R u121 Z2102 121),Z3258,(R u79 Z808 79)⟩,⟨(R u85 Z1108 85),(R u79 Z2417 79),Z3601,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1544,(R Z2777 u53 53),(R (R Z3952 u14 14) u78 78)⟩,⟨(R u65 Z450 65),(R u101 Z1934 101),(R u121 Z2939 121),(R u65 Z450 65)⟩,⟨(R Z906 u17 17),(R Z2217 u108 108),(R u96 Z3306 96),(R Z906 u17 17)⟩,⟨(R u85 Z1168 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3649,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u96 (R u92 Z1650 92) 96),Z2814,Z4124⟩,⟨Z521,(R u101 Z1988 101),(R u57 Z3111 57),Z521⟩,⟨Z981,(R u101 Z2317 101),Z3372,Z981⟩,⟨(R u96 Z1226 96),Z2547,Z3746,(R u96 Z1226 96)⟩⟩,⟨⟨(R u100 Z185 100),(R u100 Z1796 100),(R Z2853 u117 117),Z4147⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z2045,Z3187,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2383,Z3501,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u92 Z1317 92),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3821,(R u92 Z1317 92)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1458 21),(R u100 Z2689 100),Z3923⟩,⟨Z403,(R u101 Z1891 101),Z2911,Z403⟩,⟨(R u96 (R u79 Z813 79) 96),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3262,(R u96 (R u79 Z813 79) 96)⟩,⟨Z1129,Z2425,Z3609,Z1129⟩⟩,⟨⟨Z88,(R (R Z1577 u15 15) u32 32),Z2793,(R (R Z3958 u14 14) u78 78)⟩,⟨(R (R Z481 u14 14) u42 42),(R u101 Z1940 101),(R u121 Z2944 121),(R (R Z481 u14 14) u42 42)⟩,⟨Z929,(R Z2221 u108 108),(R u96 Z3310 96),Z929⟩,⟨Z1189,Z2464,Z3665,Z1189⟩⟩,⟨⟨Z141,(R u106 (R u100 Z1749 100) 106),(R Z2828 u53 53),Z4130⟩,⟨(R u79 Z539 79),(R u101 Z1999 101),(R u121 Z3132 121),(R u79 Z539 79)⟩,⟨Z990,Z2343,Z3384,Z990⟩,⟨(R u57 Z1242 57),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3752,(R u57 Z1242 57)⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),(R u100 Z1800 100),Z2859,Z4153⟩,⟨(R u92 Z603 92),Z2051,(R Z3207 u122 122),(R u92 Z603 92)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2390,Z3521,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u27 Z1355 27),Z2641,Z3854,(R u27 Z1355 27)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1518,Z2753,Z3933⟩,⟨(R u1 Z411 1),(R u37 Z1906 37),(R u57 Z2926 57),(R u1 Z411 1)⟩,⟨Z883,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3295,Z883⟩,⟨(R u21 Z1133 21),Z2429,Z3613,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z100 1),(R u96 Z1588 96),Z2797,Z4030⟩,⟨(R u106 Z500 106),(R u37 Z1961 37),(R u121 Z3028 121),(R u106 Z500 106)⟩,⟨(R u27 Z941 27),(R u37 Z2284 37),Z3319,(R u27 Z941 27)⟩,⟨(R Z1204 u32 32),(R Z2486 u108 108),Z3689,(R Z1204 u32 32)⟩⟩,⟨⟨(R Z163 u36 36),(R u100 Z1754 100),Z2839,Z4134⟩,⟨(R u79 Z551 79),Z2020,(R u121 Z3144 121),(R u79 Z551 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2358,Z3443,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1268 121),(R Z2589 u122 122),Z3774,(R u121 Z1268 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u15 15),(R u100 Z1851 100),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4165⟩,⟨(R u79 Z771 79),Z2061,Z3225,(R u79 Z771 79)⟩,⟨(R u21 Z1080 21),(R Z2406 u15 15),Z3545,(R u21 Z1080 21)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2645,(R (R Z3896 u14 14) u78 78),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u96 Z1530 96),Z2767,Z3939⟩,⟨(R Z429 u137 137),(R u37 Z1911 37),(R u121 Z2935 121),(R Z429 u137 137)⟩,⟨Z898,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u96 Z3300 96),Z898⟩,⟨(R u21 Z1143 21),Z2444,Z3637,(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z115 65),(R u96 (R u92 Z1637 92) 96),Z2806,Z4042⟩,⟨Z512,(R Z1983 u167 167),Z3052,Z512⟩,⟨Z946,(R Z2299 u173 173),Z3325,Z946⟩,⟨(R u96 Z1217 96),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3699,(R u96 Z1217 96)⟩⟩,⟨⟨(R u100 Z177 100),Z1785,Z2849,Z4141⟩,⟨Z567,(R Z2034 u36 36),(R (R (R Z3179 u58 58) u64 64) u190 190),Z567⟩,⟨(R u92 Z1029 92),Z2369,Z3488,(R u92 Z1029 92)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2594,Z3814,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z334 79),(R (R u100 Z1868 100) u108 108),Z2898,(R u79 Z334 79)⟩,⟨(R u79 Z776 79),(R (R Z2086 u33 33) u42 42),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u79 Z776 79)⟩,⟨(R u85 Z1103 85),(R u79 Z2412 79),Z3550,(R u85 Z1103 85)⟩,⟨(R u96 (R u92 Z1433 92) 96),(R u100 Z2676 100),Z3910,(R u96 (R u92 Z1433 92) 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
