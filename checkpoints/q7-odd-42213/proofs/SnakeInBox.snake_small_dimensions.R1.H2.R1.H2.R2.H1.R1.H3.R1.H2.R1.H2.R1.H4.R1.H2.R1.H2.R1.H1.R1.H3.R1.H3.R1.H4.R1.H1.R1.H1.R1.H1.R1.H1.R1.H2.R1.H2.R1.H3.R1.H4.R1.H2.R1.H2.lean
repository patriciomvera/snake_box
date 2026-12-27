import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s2632530 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879686309) (lf 1777817) (lf 141304224686305)) (node (lf 92918464454791) (lf 29140413874196) (lf 59930162274341) (lf 3293509)) (node (lf 10268893319) (lf 565315) (lf 139104396091621) (lf 13087473688)) (node (lf 6641602578041397330052) (lf 15906480269) (lf 2056419) (lf 15033983072))) (node (node (lf 2483101701) (lf 4228243471) (lf 68725987057755) (lf 3178761)) (node (lf 13892722831) (lf 2039977) (lf 61029808365607) (lf 3277139)) (node (lf 1532059) (lf 1630279) (lf 69826572574799) (lf 1335363)) (node (lf 127005338443943) (lf 16040845519) (lf 8523849851) (lf 15301640264))) (node (node (lf 1543577607) (lf 11216124826914660876304) (lf 15101321423) (lf 3178789)) (node (lf 936845489248239752) (lf 1423205656064114732) (lf 136905372803303) (lf 3309933)) (node (lf 14966841495) (lf 40136872591368) (lf 9372026984762365821102) (lf 16644333688)) (node (lf 15637749927) (lf 132506252353743) (lf 68726792364093) (lf 126459138850916))) (node (node (lf 7305658333200028598407) (lf 1466419) (lf 53332622835744) (lf 3178801)) (node (lf 10268876947) (lf 1432213954964701230) (lf 1941739) (lf 13087408144)) (node (lf 1466531) (lf 1794243) (lf 132506789224625) (lf 139649252048936)) (node (lf 1532077) (lf 1769620) (lf 69827176546366) (lf 16644923512)))) (node (node (node (lf 1106053) (lf 15906218149) (lf 15101272217) (lf 17249018081)) (node (lf 756688309946753156) (lf 846776247694688404) (lf 59380406452260) (lf 3227975)) (node (lf 18143619768341) (lf 1614019) (lf 139104396091565) (lf 126454038577176)) (node (lf 8412526040113556504708) (lf 7449747535) (lf 17114800375) (lf 1925187))) (node (node (lf 4630683653) (lf 11879702671) (lf 1567320846287716428) (lf 3244303)) (node (lf 1187857) (lf 4228358203) (lf 60480052543526) (lf 3342685)) (node (lf 12550627475) (lf 12027628456416746422278) (lf 110621361578709332567834702) (lf 15033172003)) (node (lf 1384489) (lf 53331750412361) (lf 8523833403) (lf 16107044936))) (node (node (lf 2617368583) (lf 16174686383) (lf 17114587355) (lf 3326245)) (node (lf 5570207763) (lf 16980091067) (lf 132506789388457) (lf 3244399)) (node (lf 122058542629006) (lf 745549) (lf 62129856946225) (lf 17046986878)) (node (lf 128104447385737) (lf 123709085556881) (lf 68726725247036) (lf 136354743648356))) (node (node (lf 22541666164743) (lf 417811) (lf 140752589668568) (lf 3309873)) (node (lf 1253525) (lf 17114325167) (lf 1941613) (lf 126453501706256)) (node (lf 29139809902597) (lf 5436448837) (lf 9445818464107209818288) (lf 123157382692916)) (node (lf 1925295) (lf 14967054535) (lf 9445881521099734106302) (lf 17047576702)))) (node (node (node (lf 1204359) (lf 1433647) (lf 8255152219) (lf 3187075)) (node (lf 13758505101) (lf 4161159206) (lf 130307497435301) (lf 3195211)) (node (lf 17593863946260) (lf 55530505183301) (lf 130307497500845) (lf 136349643374616)) (node (lf 2751782919) (lf 4058707078566841466894) (lf 2089207) (lf 16107724912))) (node (node (lf 11074117765) (lf 8781505959783715618958) (lf 69825498701903) (lf 3277077)) (node (lf 1771031555610981269512) (lf 4501284810151336230938) (lf 9076870068535266394278) (lf 3318163)) (node (lf 103364428988556) (lf 127007486173319) (lf 132507192058063) (lf 15435874339)) (node (lf 22542538801160) (lf 44535388905489) (lf 16980598971) (lf 125359358771296))) (node (node (lf 2582715319200744800263) (lf 132503030833321) (lf 17114587343) (lf 3309863)) (node (lf 12013723795) (lf 16980091053) (lf 1117020816129425576) (lf 3252619)) (node (lf 158336117121040) (lf 12175328519692063703106) (lf 62129789829168) (lf 11274879016)) (node (lf 385069) (lf 1008921229322190992) (lf 140754468946108) (lf 15772467302))) (node (node (lf 22541666164741) (lf 837768498751226002) (lf 6913040483) (lf 3309885)) (node (lf 1482901) (lf 1564861) (lf 68727060930637) (lf 136349106503696)) (node (lf 88255274378863047984037892) (lf 7315497029) (lf 1007699) (lf 15772057652)) (node (lf 1417261) (lf 16577716423) (lf 9408965512754617893054) (lf 138555109113976)))) (node (node (node (lf 1597587) (lf 7449485359) (lf 6376087579) (lf 3260675)) (node (lf 1216014781417381894) (lf 1482921) (lf 1062975421309026468) (lf 3342667)) (node (lf 972861642219094152) (lf 15369609413) (lf 1957999) (lf 11275624488)) (node (lf 6912598055) (lf 14027448463) (lf 17249018089) (lf 16913031292))) (node (node (lf 13221798021) (lf 62125695672361) (lf 15101321435) (lf 3293467)) (node (lf 792713258540826760) (lf 1548349) (lf 9076870067985174806694) (lf 3309923)) (node (lf 12617678988) (lf 40136939708425) (lf 132507191861423) (lf 1335403)) (node (lf 92919941079177) (lf 53331750363153) (lf 9372081034554964132026) (lf 131956428636256))) (node (node (lf 13355835527) (lf 11879653521) (lf 53332689952801) (lf 3244331)) (node (lf 29138736029715) (lf 16980091053) (lf 893035) (lf 83572547584016)) (node (lf 417827) (lf 1925325) (lf 132507192074417) (lf 15771959336)) (node (lf 876591) (lf 6107586579) (lf 69827243663423) (lf 139653412798566))) (node (node (lf 40133852274697) (lf 29140480991253) (lf 1876069) (lf 3350935)) (node (lf 1677910023) (lf 2105533) (lf 68726792429613) (lf 10939990040)) (node (lf 125906229469349) (lf 15906513101) (lf 67076786634802) (lf 139650057355316)) (node (lf 4094009381) (lf 135254427353238) (lf 17249067249) (lf 4094009381))))) (node (node (node (node (lf 155653) (lf 15906250925) (lf 16711950553) (lf 17249050865)) (node (lf 92918464454789) (lf 32988905898004) (lf 59380406698052) (lf 3342661)) (node (lf 1237139) (lf 581699) (lf 132507057823949) (lf 10201137176)) (node (lf 8412526040113757855906) (lf 1695823) (lf 2056371) (lf 15301640259))) (node (node (lf 4630585349) (lf 7449600047) (lf 68725987057741) (lf 3227913)) (node (lf 113811198713999) (lf 2039961) (lf 56631493189671) (lf 3293523)) (node (lf 1794203) (lf 56630151028807) (lf 69826572574767) (lf 1597603)) (node (lf 127004935774343) (lf 14966972559) (lf 8389615707) (lf 15435874376))) (node (node (lf 2617319431) (lf 11879702697) (lf 17114603743) (lf 3195173)) (node (lf 1204243) (lf 12685107381) (lf 132506789404841) (lf 3342701)) (node (lf 104463940632718) (lf 43985364631560) (lf 9372022478413690945710) (lf 16912449571)) (node (lf 128104984289445) (lf 123709085573265) (lf 68727664902236) (lf 15301697636))) (node (node (lf 1122313) (lf 434227) (lf 53332488618016) (lf 3211569)) (node (lf 12147925139) (lf 1564859) (lf 1958123) (lf 9664266256)) (node (lf 1859747) (lf 1925339) (lf 9445818464107210014928) (lf 12080144436)) (node (lf 1925293) (lf 14497120404) (lf 69827176415294) (lf 16912449643)))) (node (node (node (lf 1204357) (lf 15906349229) (lf 1794139) (lf 17248952545)) (node (lf 1207006484530044932) (lf 4228276247) (lf 125909316706469) (lf 3293511)) (node (lf 13745439023113) (lf 1630403) (lf 132507057627309) (lf 10201423896)) (node (lf 1368103) (lf 6375989319) (lf 16712130791) (lf 1597547))) (node (node (lf 4630814725) (lf 16040468655) (lf 1567320846489067596) (lf 3293455)) (node (lf 26940249612301) (lf 4094124083) (lf 56631426072614) (lf 3211615)) (node (lf 14698111123) (lf 12027736546106338197510) (lf 110620845065368920025317422) (lf 15033720928)) (node (lf 26940786663461) (lf 62128917192783) (lf 114248139091603012690067514) (lf 16643981384))) (node (node (lf 2617434119) (lf 132503030849681) (lf 17114587343) (lf 3211559)) (node (lf 5570224147) (lf 1548469) (lf 136904835899561) (lf 3260783)) (node (lf 122058542596238) (lf 745551) (lf 62129856716849) (lf 98967321215016)) (node (lf 15637815465) (lf 132505178579089) (lf 141304224768237) (lf 138553766936676))) (node (node (lf 40133852209159) (lf 12550840499) (lf 1153045214564909264) (lf 3326257)) (node (lf 12147957909) (lf 2089151) (lf 68727060930661) (lf 9664552976)) (node (lf 55528894308389) (lf 6241787981) (lf 9445818464106941382832) (lf 125356405981236)) (node (lf 1532067) (lf 16577716441) (lf 9445881521099733975230) (lf 136355548954736)))) (node (node (node (lf 1335431) (lf 3288719399) (lf 6241869851) (lf 3195139)) (node (lf 13758472325) (lf 4161159190) (lf 1062977070778040516) (lf 3244363)) (node (lf 13745371906056) (lf 55530236715013) (lf 8855504637150434525356) (lf 138548666662936)) (node (lf 6912548903) (lf 14027448519) (lf 2023655) (lf 16643981379))) (node (node (lf 13221601413) (lf 1450033) (lf 1576312652513886286) (lf 3293461)) (node (lf 2951695233922430500872) (lf 12550824091) (lf 8781695141208057757862) (lf 3162467)) (node (lf 10335977612) (lf 15503777927) (lf 132507192058031) (lf 15436374118)) (node (lf 26391030841352) (lf 62128917192781) (lf 17114816731) (lf 126458870415456))) (node (node (lf 10134560903) (lf 11879686289) (lf 1843297) (lf 3326247)) (node (lf 12013756563) (lf 2072765) (lf 1117024664621465768) (lf 3187075)) (node (lf 1335331) (lf 1695949) (lf 62129789599792) (lf 123156577386536)) (node (lf 483373) (lf 1080978823360118928) (lf 139105000063164) (lf 131956831289446))) (node (node (lf 40133852209157) (lf 1482805) (lf 106993846205060452603936802) (lf 3326269)) (node (lf 12147925125) (lf 1564849) (lf 68727060930605) (lf 138548129792016)) (node (lf 88255274414894044026257412) (lf 7315628109) (lf 1007667) (lf 131953475846196)) (node (lf 3288703013) (lf 135254830153926) (lf 17249067261) (lf 139654620758136)))) (node (node (node (lf 873787397950718084) (lf 4228243495) (lf 4501428942933745877018) (lf 3293443)) (node (lf 1216014783430647814) (lf 1482905) (lf 1062977070777794724) (lf 3342673)) (node (lf 155035032051730) (lf 13758931077) (lf 69826572574823) (lf 12080021539)) (node (lf 6912532487) (lf 14966972615) (lf 16712016089) (lf 17046683715))) (node (node (lf 7231862348606289805445) (lf 62125695639569) (lf 15101321423) (lf 3178785)) (node (lf 936828446616682632) (lf 68723570860085) (lf 132506789404901) (lf 3342691)) (node (lf 10403111055) (lf 44535120453641) (lf 140203773452495) (lf 1925283)) (node (lf 11879653543) (lf 62127843385361) (lf 2072701) (lf 136354475212896))) (node (node (lf 11208417415) (lf 16174686377) (lf 53332555735073) (lf 3260715)) (node (lf 29138736029701) (lf 1564735) (lf 909419) (lf 10939924496)) (node (lf 811043) (lf 1695939) (lf 141303419363537) (lf 131952670539816)) (node (lf 10994736881380318609442) (lf 1522266157645053970) (lf 69827243532351) (lf 16107044971))) (node (node (lf 40134926016521) (lf 33538661720085) (lf 59930162520133) (lf 3178821)) (node (lf 1252013892092182534) (lf 2105521) (lf 110016382146554406048989228) (lf 92369177608216)) (node (lf 125905424130181) (lf 14027432077) (lf 2056439) (lf 589891)) (node (lf 3020201997) (lf 135254830006422) (lf 17249067233) (lf 3020201997))))) (node (node (node (node (lf 286739) (lf 12684992677) (lf 15101272217) (lf 17249050849)) (node (lf 684626317392527492) (lf 103915996995749) (lf 59380406698020) (lf 3162439)) (node (lf 1237127) (lf 680003) (lf 132507057823917) (lf 123155503644696)) (node (lf 8412490009117514285188) (lf 5436465223) (lf 1859763) (lf 15302418532))) (node (node (lf 2483134469) (lf 4058562945784431820814) (lf 1567305453124927564) (lf 3244301)) (node (lf 11745222791) (lf 136351522816152) (lf 61029808136231) (lf 3342675)) (node (lf 14698111123) (lf 56629748359175) (lf 69826438291535) (lf 589859)) (node (lf 127005338427527) (lf 8781650092566125265038) (lf 8389615675) (lf 876616))) (node (node (lf 4764803079) (lf 97318524493969) (lf 17114587355) (lf 3227941)) (node (lf 1543675923) (lf 1548475) (lf 136904835915945) (lf 3162479)) (node (lf 122056126677134) (lf 43985364615176) (lf 1974385) (lf 16912769148)) (node (lf 11342749833) (lf 132505178595473) (lf 68727664902204) (lf 15772450916))) (node (node (lf 13745036271623) (lf 3959857203) (lf 1153045214564909264) (lf 3244337)) (node (lf 1220755) (lf 17114325179) (lf 1925347) (lf 123154966773776)) (node (lf 1351717) (lf 1053962173398220994) (lf 9445818464107210014896) (lf 13087703092)) (node (lf 1433763) (lf 1605780) (lf 69826371108926) (lf 16913358972)))) (node (node (node (lf 1335429) (lf 15906218125) (lf 6376104027) (lf 9482770506747171700960)) (node (lf 9731940485) (lf 3422871575) (lf 130307766132933) (lf 3342663)) (node (lf 18143619768329) (lf 1859779) (lf 139104127590605) (lf 15771828248)) (node (lf 3154452519) (lf 7449731143) (lf 2040055) (lf 1925315))) (node (node (lf 9463472261) (lf 16040452263) (lf 1826911) (lf 3178773)) (node (lf 26940249612297) (lf 8254890043) (lf 60480052314150) (lf 3244383)) (node (lf 10403094669) (lf 15503843527) (lf 110621361574202983892762670) (lf 15301640227)) (node (lf 22542605918217) (lf 62127843434513) (lf 17114833147) (lf 16912449608))) (node (node (lf 4764917767) (lf 11879686313) (lf 1827023) (lf 3227943)) (node (lf 10134659219) (lf 16980091061) (lf 136905372803241) (lf 3285391)) (node (lf 53328528744465) (lf 876623) (lf 62129722499121) (lf 11274838056)) (node (lf 15637749897) (lf 132506252353681) (lf 140754468946156) (lf 139653278580836))) (node (node (lf 40134925950983) (lf 12148170899) (lf 140752589619408) (lf 3178813)) (node (lf 12147925125) (lf 17114325179) (lf 62129722662989) (lf 15771762704)) (node (lf 55528894341157) (lf 7315529805) (lf 9445818463007429755056) (lf 126455917625396)) (node (lf 1925307) (lf 14564253847) (lf 9445881521099197104318) (lf 138554572243056)))) (node (node (node (lf 1597575) (lf 4228259887) (lf 6376087635) (lf 3227907)) (node (lf 918828891648401540) (lf 3355754518) (lf 1062977070778040484) (lf 3260747)) (node (lf 17593863946248) (lf 11953832472922519257092) (lf 9298240007368015970476) (lf 139648178307096)) (node (lf 56627600613383) (lf 14966989007) (lf 2039929) (lf 16644595832))) (node (node (lf 11074183301) (lf 62125695688745) (lf 1576329145188302926) (lf 3211543)) (node (lf 2951695242168969052168) (lf 16845856923) (lf 9076843046387410583718) (lf 3195235)) (node (lf 12617728148) (lf 1035941177349128326) (lf 140203907735759) (lf 876579)) (node (lf 26391030824968) (lf 62127843418129) (lf 17114816699) (lf 15033262176))) (node (node (lf 13355786375) (lf 16174686381) (lf 53332690051153) (lf 3162411)) (node (lf 801725406134829203) (lf 12685058221) (lf 1117024664621449384) (lf 3219847)) (node (lf 303139) (lf 1679555) (lf 62129655382064) (lf 125355600674856)) (node (lf 876589) (lf 1080987069898670224) (lf 140754468831420) (lf 136354877866086))) (node (node (lf 40134925950981) (lf 33538661834789) (lf 15504023779) (lf 3211583)) (node (lf 1237015) (lf 2105535) (lf 62129722466349) (lf 139647641436176)) (node (lf 95119098552453) (lf 3984911095072614285324) (lf 811091) (lf 136351522422836)) (node (lf 4094042157) (lf 122060287819926) (lf 141304358969569) (lf 139654889193596)))) (node (node (node (lf 1089541) (lf 3154436111) (lf 16846151899) (lf 3326211)) (node (lf 9731956871) (lf 2039989) (lf 1892455) (lf 3162451)) (node (lf 155037179535378) (lf 15369543813) (lf 62129856897103) (lf 12080930868)) (node (lf 88859811084653856798556166) (lf 16040714439) (lf 1153058410315186392) (lf 17047249022))) (node (node (lf 1105927) (lf 11215841098488869093392) (lf 17114603743) (lf 3211553)) (node (lf 936845489248256140) (lf 68723570810925) (lf 136904835916005) (lf 3178861)) (node (lf 12819062927) (lf 44535120437257) (lf 131407143362735) (lf 16107044899)) (node (lf 128104984289447) (lf 62128917192721) (lf 68727732019293) (lf 138553498501216))) (node (node (lf 13355901063) (lf 132503030800529) (lf 53332622934096) (lf 3309867)) (node (lf 1243006692703223812) (lf 8523341883) (lf 876643) (lf 92368640737296)) (node (lf 1351843) (lf 1794255) (lf 132507057856721) (lf 136350717116456)) (node (lf 1433773) (lf 14564237461) (lf 69826438225983) (lf 16108052592))) (node (node (lf 40134926082057) (lf 32988906012708) (lf 59930162520101) (lf 3195205)) (node (lf 10268893331) (lf 140750240579760) (lf 110016824881924623630434348) (lf 98966247473176)) (node (lf 125906229502117) (lf 15906480325) (lf 2023651) (lf 1597512)) (node (lf 7315234853) (lf 1843417) (lf 141304224751857) (lf 7315234853))))) (node (node (node (node (lf 9518817198302440767492) (lf 11611185293) (lf 16711950553) (lf 17249018097)) (node (lf 756688309946753158) (lf 12685058213) (lf 55531914428452) (lf 3211591)) (node (lf 1253401) (lf 811075) (lf 139104396091597) (lf 125354526933016)) (node (lf 8412526037914533249156) (lf 6376005711) (lf 137455464104114) (lf 15436636262))) (node (node (lf 2483200005) (lf 11879702695) (lf 1567320846489067610) (lf 3293453)) (node (lf 13892706439) (lf 1531963) (lf 60480052543558) (lf 3178845)) (node (lf 14698373275) (lf 12027736546106405347394) (lf 69826438291503) (lf 1335368)) (node (lf 783718705347707014) (lf 1712209) (lf 8523833435) (lf 1925192))) (node (node (lf 1543626759) (lf 11879702673) (lf 1827035) (lf 3309861)) (node (lf 1812111379) (lf 16980091067) (lf 136905372803301) (lf 3211631)) (node (lf 122058542629014) (lf 647245) (lf 62129856946257) (lf 17046683683)) (node (lf 15637749925) (lf 132506252353741) (lf 68727664771132) (lf 131956697071716))) (node (node (lf 40133315338247) (lf 483379) (lf 123709958062288) (lf 3260721)) (node (lf 12147925139) (lf 1564847) (lf 2056427) (lf 125353990062096)) (node (lf 29140078370853) (lf 1679437) (lf 8892402629997261095088) (lf 12080185396)) (node (lf 1532079) (lf 14497120404) (lf 9445881521099734106334) (lf 17046683755)))) (node (node (node (lf 1597573) (lf 8707709976289488437388) (lf 6241869907) (lf 3162371)) (node (lf 11611021453) (lf 4228177943) (lf 128108474179749) (lf 3162443)) (node (lf 18143619751945) (lf 1613893) (lf 139104127590573) (lf 131951596797976)) (node (lf 56628003282983) (lf 7449862223) (lf 17114783975) (lf 16107044931))) (node (node (lf 13221568645) (lf 16040583343) (lf 69825498701915) (lf 3227925)) (node (lf 44533509529617) (lf 8254906427) (lf 9076870068535266394310) (lf 3277151)) (node (lf 12684845197) (lf 13893165191) (lf 140203907735783) (lf 15302156388)) (node (lf 26391030841380) (lf 53331750395977) (lf 16980599003) (lf 17046683720))) (node (node (lf 4765048839) (lf 97318390276241) (lf 2089183) (lf 3260711)) (node (lf 12013707411) (lf 1548461) (lf 1080992019110461608) (lf 3342703)) (node (lf 158331889188880) (lf 876635) (lf 62129789829200) (lf 13087604776)) (node (lf 8560081976655523119240) (lf 1080987069898670284) (lf 1153060609606910140) (lf 15435915366))) (node (node (lf 40133315338245) (lf 12550824083) (lf 1859683) (lf 3277117)) (node (lf 1220741) (lf 17114325167) (lf 62129722662957) (lf 131951059927056)) (node (lf 55528894275589) (lf 6241755205) (lf 1007715) (lf 12080472116)) (node (lf 1053944579064430754) (lf 16577667223) (lf 9445881518900173848766) (lf 139654083887216)))) (node (node (node (lf 1335443) (lf 3288719375) (lf 8255168603) (lf 3252619)) (node (lf 1171471) (lf 4161060886) (lf 1044961022799544484) (lf 3293515)) (node (lf 17593863929864) (lf 11953940561512599404548) (lf 9298226494919463764140) (lf 11274616867)) (node (lf 3154436103) (lf 16040730831) (lf 16712130793) (lf 16912449603))) (node (node (lf 13221666949) (lf 62125695688721) (lf 15101321435) (lf 3244315)) (node (lf 2951695242168969035784) (lf 9224227824150620029082) (lf 9076870068535266164902) (lf 3228003)) (node (lf 12617728140) (lf 44535120453701) (lf 140203907735727) (lf 1925155)) (node (lf 11342766245) (lf 62128917192777) (lf 16846119099) (lf 15772418144))) (node (node (lf 10134610055) (lf 132503030833297) (lf 53332690051105) (lf 3195179)) (node (lf 1220629) (lf 16980091061) (lf 1925227) (lf 3342715)) (node (lf 319523) (lf 1794253) (lf 132507192107217) (lf 126455112319016)) (node (lf 483375) (lf 1080987069898653840) (lf 2089087) (lf 138553901154406))) (node (node (lf 22541666230281) (lf 33538661834773) (lf 8634112179769926238370) (lf 3277119)) (node (lf 1677910035) (lf 1548465) (lf 68726792429645) (lf 10200834072)) (node (lf 125905692598437) (lf 14027432133) (lf 811059) (lf 138550545711156)) (node (lf 7315267629) (lf 135254830153878) (lf 17249067257) (lf 7315267629)))) (node (node (node (lf 1409359877) (lf 7449468967) (lf 137453853434010) (lf 3350935)) (node (lf 11745239183) (lf 1384601) (lf 61029808365639) (lf 3227987)) (node (lf 1269907) (lf 1026932878448541828) (lf 62129856897071) (lf 548899)) (node (lf 96218610196615) (lf 13893165199) (lf 2056315) (lf 15033172040))) (node (node (lf 1006706695) (lf 11216124826914795126800) (lf 1843423) (lf 3293473)) (node (lf 936845489248256136) (lf 1423171021246464044) (lf 128108608659625) (lf 3244397)) (node (lf 14966546575) (lf 43985364631620) (lf 9372026984762366017710) (lf 16107462768)) (node (lf 11342766217) (lf 101553310987325458780586000) (lf 68727731888189) (lf 139653010145376))) (node (node (lf 13356032135) (lf 16174686353) (lf 53332622934048) (lf 3326251)) (node (lf 1243022085866012676) (lf 8523341871) (lf 1007723) (lf 98965710602256)) (node (lf 1368227) (lf 1925327) (lf 141303419314385) (lf 138549740404776)) (node (lf 1417379) (lf 1769668) (lf 69827176546398) (lf 16643981419))) (node (node (lf 79791760605864921497911300) (lf 32988906012692) (lf 55531981545509) (lf 3227973)) (node (lf 1253527) (lf 1597507) (lf 110016824868412175078228012) (lf 10201096216)) (node (lf 125906229436549) (lf 13758931085) (lf 2023603) (lf 15033172035)) (node (lf 7315365933) (lf 2040025) (lf 17249050873) (lf 7315365933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178a2d5c4df0b55 0x81c09847f78b42 0xba40f747f9840a 0x15c42f142e985ca) (w 0x2561bf80948ff7 0x1ff625585770529 0x76c16f818d0521 0x185c320865902e2)) (q (w 0x1c30786150c22 0x200628d85e08fff 0xa4a401c0790229 0x98c14948058ae6) (w 0x20262d685cc900f 0x202e07f859107ed 0x1ef2327c6cd0c9d 0x1732406c5ff0c12))) (q (q (w 0xb9c0f7480f8af6 0x11c4253481185c6 0x16b42f985d09027 0x17dc2ff87f4902b) (w 0x206636a8690902f 0x206e151829f0eb9 0x11a240ac2cd1029 0x110e221881d8bf6)) (q (w 0x1fca40fc2eb0bd5 0x205e40b87f10be6 0x206c37d82a10e21 0x208621f83f69037) (w 0x7ba411c1a300c1 0x874148424d849a 0x98c140421d8442 0x209e28085d4904b)))) (q (q (q (w 0xd4432e86b10d2d 0x39c00d482983b6 0x76c30f865e9057 0x20b6175814a8cbf) (w 0x7ba417c577090d 0x113c40548318b62 0x1d043ca801a9017 0x20ce28385d48f2b)) (q (w 0x1c1a41ac11f0035 0x169c2f1483789d6 0x197632e81da9073 0x107a41dc51b0bc9) (w 0x113c3d7483d824a 0x3ce079882a907f 0x171a415c26304fd 0x5ac13e48418b42))) (q (q (w 0x21162db85869087 0x1182423c5730b8d 0x20643634849876e 0xcfa425c52b06a2) (w 0x98c148484d861e 0x21462d685e6909f 0x1852429c0f50295 0x215600386590da2)) (q (w 0x6c242bc16b035d 0x62c14a48598056 0x2176275855490b7 0x121242fc26304f9) (w 0x48c20f48618ade 0x219604880ba90c7 0xb2616482d903dd 0x1872433c16b090d))))) (q (q (q (q (w 0x16bc2c3461d8c3e 0x21a61db84628c3f 0x69a435c3ff0b39 0x7ba0ddc2270376) (w 0xedc1a142278b6a 0xd0a437c07d10db 0xc84437487180fa 0x21ce131829490df)) (q (w 0x45243ac4f30b89 0xef4230487781ea 0x185c30a800690f3 0x15ac1bc85168c2b) (w 0x1f41a045178aca 0x21ee1b885c28c2f 0x7ba43ec3a70acd 0x48409b487f8342))) (q (q (w 0x215642a81da9103 0x220e0b2830f092d 0x76a442c3b7067d 0x15dc14846598cb2) (w 0x22262b78482910f 0x7ba349c69306a1 0x218a161c2d50586 0x9c2445c5b30892)) (q (w 0x23c10740d381a6 0xedc1de86e2911b 0x1f403c86dc911f 0x224e2b985e29123) (w 0x183e308860f000d 0x89a308c11f028d 0x3e408a422789ce 0x6ee0af81ba912b)))) (q (q (q (w 0xf8244bc0db022d 0xc7424b489981ae 0x227603e81149137 0x4d244fc16b0361) (w 0x23c05e48a1823e 0x211e423827e9147 0x4e409a808d1069 0x95c05e483587ba)) (q (w 0x229e1dc8460914b 0x45a454c31d07cd 0x35c1f248ab80fa 0x227a457c27f115b) (w 0x48c09a48b180fa 0x22d627585c29167 0xad615a82b30b0d 0x22de27982bd0b89))) (q (q (w 0x10d41a888190d55 0x22e62c5859c9033 0x6ca45dc4070b39 0xc3c1f348bd80fa) (w 0x23062748494917f 0x230e14085770909 0x177a462c3bb0685 0x10ec1f948c78a36)) (q (w 0x232e21b83f29193 0xb1616282cf03dd 0x12a2466c30f0931 0x1b5433e48cf88e2) (w 0x23461ce85408cfb 0x234e29285271051 0x12b2079c30b01e5 0x146c46748d58326)))))) (q (q (q (q (q (w 0x23662d085de91af 0x171246dc43f08d5 0xeec1a248dd89d6 0x238604f823091bf) (w 0xfda471c121056d 0x48409a48e587fa 0x23a628d88d891cf 0x1a475c30f0689)) (q (w 0x163c258461d8c3a 0x23be2d085c291db 0x11d425d85930969 0x23ce03d834491e3) (w 0x154247ac09d017d 0xeec2aa48f78a36 0x23ee018813891f3 0x174a47ec4710955))) (q (q (w 0x17a247fc4e90b3e 0x11d42574901844e 0x123624685cc9207 0x89a482c5a10bc1) (w 0x241e2f785eb0a6e 0x17ba484c5810931 0x6122f6c5ed0af6 0x2520c2c031040e)) (q (w 0x5740c240958066 0x9c60b08270830b 0x150a2dcc4e70b71 0x138c29f454389c6) (w 0xcd618583348a7f 0xc7a23bc30d08ed 0x57c0d3431f8612 0x15062718540834f)))) (q (q (q (w 0x1452289c4e10a25 0x5740c0451589c2 0x61e0ae81868303 0x60a0c4c15d0311) (w 0x1634435418382ba 0x34e15980d28bdf 0x13fa159c4e311a1 0x136427e44ff89b2)) (q (w 0x13ee26c84fa89fb 0xf6a0cec1570339 0xc0418b43db860a 0xca61818328862f) (w 0xc9a195c3030655 0xc0418a43278606 0x14b626d852c862b 0x14aa294c4db0a51))) (q (q (w 0x1374239452b89b6 0x5c60aa817088e7 0x234a0b9c15502e5 0xc2441a486b89b6) (w 0x1ffe0aa87fe906b 0x1a30dc61b000d 0x186400346138c26 0x186632a81da800f)) (q (w 0x76a32ac65703b5 0x1a3c1a841db8cb6 0x196e34883508caf 0xd42347c69506a1) (w 0x1a641a846918d2e 0x1a5635183da86a3 0xf6a34bc69f07b5 0x1a941ed46998d42))))) (q (q (q (q (w 0xf6e34e83da8d3f 0x11ca34ec6b708e5 0x1ad423946a18d76 0x1a9635c84728d47) (w 0x16aa239c6b308e5 0x1b4c34245ab8dae 0x1ace36986c48d0b 0x195a30cc6d30c31)) (q (w 0x1b4c1ed46578da6 0x11ce369847287b7 0x184a321c6d50c85 0x1b5432a46138daa) (w 0x196e36a865a8cab 0x188a351c6d50d45 0x1b4431746238da2 0x191636886448c5f))) (q (q (w 0x19fa326c6d10c99 0x1b44344467f8da2 0x1a5e36886968d13 0x1b2a34ec6d10d39) (w 0x1b3433346b58d9a 0x1e36680068ccf 0x1a3a0edc6cd03b5 0x1ac4313468f8d9a)) (q (w 0x18ae358862a8c4f 0x18e2319c6b10c65 0x1ac431f46398d62 0x1a0635886808c7f) (w 0x186a345c6b10d15 0x1ac4348461b8d62 0x1a5635886948d23 0x194a324c6790c91)))) (q (q (q (w 0x19e433946538cf2 0x19ae33c866a8ce7 0x6a33cc78d0035 0xc2400d435b86b6) (w 0x1ac63c5801a8613 0x6a17fc2ff0035 0xc3400d430b8616 0xd561aa801a861b)) (q (w 0x6a1b0c3610035 0x1e1400d46b78e9e 0x1aee3be801a8d73 0x6a362c7990035) (w 0x1e4400d46cb8f3a 0x1b463c3801a8d9b 0x6a369c7010035 0x1d9400d46d58f02))) (q (q (w 0x6e370801a8daf 0xd9200cc01906c9 0x3c1b246e18e46 0x5600a8364801f) (w 0x19e21b2c73b0dc1 0x58c23b46798e76 0x34e0b080d288ef 0xbfa358c7390d61)) (q (w 0x58c18642ff8e42 0x1a860ad86a0861b 0x11ca352c15b0d49 0x56c351447382b6) (w 0x1a760ad869c8d47 0x1ae235bc7190d6d 0x1c9c35d46b98e5e 0x1b163a286c48dc3))))))) (q (q (q (q (q (q (w 0x1b32365c7490d95 0x1ccc36846cd8e7e 0x1b4e37c86d28da3 0x1b5a36ac72b0da9) (w 0x1b6c00d46d78e3a 0x1b6e0b588c28037 0x1222380c4e90931 0x20bc13e472382d6)) (q (w 0x643ca474f82d6 0x1d963f0800f002a 0x1df63b9851b0ed9 0x1e0611d80770369) (w 0x1e1646e85731085 0x170a3c3c2610525 0xd123c5c4850ade 0xecc231478d876e))) (q (q (w 0x174410188308f23 0x65442a42038baa 0x16b42f54799831e 0x94c12381ee8f3b) (w 0x230e07b86149063 0x20e2468c3a70179 0xecc1a84839885e 0x169c2ef48d38756)) (q (w 0x153a486c8d31217 0x10bc485490f89da 0x24460c988ce9217 0x6ca489c26b11c5) (w 0x154248ac115051e 0x6ba48bc4d909b6 0x218a48cc15702aa 0x35248dc5af088e)))) (q (q (q (w 0x47c136891d8206 0x20c4378491f81c6 0xa223f0c7410fc2 0x1e1e06b81090f0e) (w 0x13fe34886c109fd 0x248607b82690525 0x52a491c5910f39 0xbac4914925813a)) (q (w 0x10a2491c5f3089e 0x1034214c6570d4e 0x24a60c984aa924f 0x24ae22684470ec9) (w 0x23fe2a788ff0bbd 0x1b2a496c5730521 0x24be3f4800f002a 0x153a498c5f30f39))) (q (q (w 0xbac17e493389d2 0x24de0828924926b 0x27449cc08f0171 0x136426d854e9277) (w 0x56c242872c927b 0x3e4461493f82aa 0x250628d854e9187 0x1f8a4a1c4eb0905)) (q (w 0x251626c84df0b8a 0x19da4a3c5a111b9 0x19de15482e103b6 0xc7a4a4c2db05f9) (w 0x4e41f2837f0066 0x170a4a6c0f11297 0xb2c4a6494f89be 0x254e133857892a3))))) (q (q (q (q (w 0x17c24aac5a50b8d 0xbac2f849578b22 0x40c082879492b3 0x85410c85e092b7) (w 0x257e06b811692bb 0x25724b0c3210685 0x24b610a8213125a 0x198249ac5f91269)) (q (w 0xa424b1c23f0c32 0x7dc27e496585ba 0x2596133896492cf 0x25a6307862d01bd) (w 0x25ae18183010c2d 0xd424b6c4dd0909 0x84c14b496f8cd6 0x8541484971842a))) (q (q (w 0x253e26c894e92e7 0x25d60ab81550361 0x13dc1b488890b85 0x25de23e85789113) (w 0x12124bcc04d0955 0xe3c253497b88e2 0x12c4bc497d8716 0x25fe1b4831492f3)) (q (w 0x120a4b3c36d12cd 0xdcc244498188e2 0x180c3c7498386de 0x160c2e849858f2e) (w 0x136c2ef49878512 0x180c3f7498989be 0x17e43fa498b8be6 0x120a4c5c98b0fda)))) (q (q (q (w 0x11c44bc498d86e6 0x264622785f0931f 0x177a4c9c30f07c9 0x265621884610712) (w 0x17124b6c4d912d9 0x1dea4cbc4f903ea 0x16f44bb496b92d6 0x266e06289689333)) (q (w 0xd124cec0390611 0x21844cb499f8772 0x1a444a44f989f2 0x265e01381b090c3) (w 0x3c00c80150d71 0x268e27d85c29343 0x26724d2c0f107c9 0x97c3f7499d82ba))) (q (q (w 0x16a42f049a78dea 0x2841e280bc9353 0x14c419683a49357 0x26b622680a1078a) (w 0xbac483825505f9 0x1b0427d49af8bf2 0x1b3c29549b18d22 0x23c284820e9367)) (q (w 0x26de03e8344936b 0x16042f849b9861e 0x26f62d885d29377 0x26fe4ad892b07e9) (w 0x27062fc82e9120d 0x95412482e91201 0x11c424349018bf2 0x27160c981b09387)))))) (q (q (q (q (q (w 0xbf24e3c3670ec9 0x39c1f049c984be 0x273618783409397 0xc7a4e7c0151339) (w 0x10bc34849d1801e 0x10bc34949d38862 0x20e434949d58862 0x27661d4846093af)) (q (w 0x24be3f48019125d 0x1e6a4edc3ff07c1 0x10b423049dd889e 0x95412481ee93bf) (w 0x278e19083fa93c3 0xccc1fc49e581ea 0xa224f4c10513cf 0x168c2e149eb81e2))) (q (q (w 0x27be22683f293db 0xc2c0b0861f06c9 0x139423b461f861a 0x27c60c981ae88ef) (w 0x4e24f9c1050d95 0x27c05e49f58122 0x27405c424b8496 0x27e61cb854093ef)) (q (w 0x11824cfc079133d 0xea419f89fb8716 0xc4427b848293fb 0x28061be831e93ff) (w 0xea4501c323067d 0x25f64be8460940b 0xa52503c04f0651 0x186c4618a098336)))) (q (q (q (w 0x129a505c65d0cb2 0x25f4506c389070a 0x2fc01680bc92fb 0x283e1ce8334805b) (w 0xf92508c14d114d 0x14042e64a138922 0x101407f8820942b 0x285e27484829043)) (q (w 0x118a50cc09f0285 0xe6c19a4a1b877a 0x163450ec3f907ee 0x288619184a6943f) (w 0x5f424a4a238a3a 0x13ac4774a258a0a 0x28a623a8494944f 0xf824b7c96f0479))) (q (q (w 0x1e446f4a2b87fa 0x55c0ac8290945b 0x1e6c2d08796945f 0x28c623485fb0c0a) (w 0x11a2519c3ff07ed 0xdc1f04a358c12 0x98c2bc403787be 0x15e251bc307060a)) (q (w 0x28c618383051462 0x28e618083031109 0x1dea51dc2d30ba1 0x254a51cc78f1472) (w 0x100440542ad855a 0x28f62c983f89017 0x1d3251fc2d30ba9 0x17b24b5c29912d6))))) (q (q (q (q (w 0x173a520c53508a2 0xb4628785ad05a2 0xe6e1fb839b07f1 0x129a519c58d1465) (w 0x13042ce4a438a32 0x1741fb4a458b16 0xcbc1fa4a4787e6 0xffc5234a49820a)) (q (w 0x9740e74a4b8b1a 0x4141fd4a4d80c6 0x29462808494949f 0x1252529c05b07f1) (w 0x141c18f4287850e 0x53443c4a558a02 0x295e19783fa90f3 0x100452cc0e907c1))) (q (q (w 0x14d629a85ec94b7 0x161a4b5c96b0ec5 0x29c0a54a5d84c2 0x29862bd8a4694bf) (w 0x125a220c44108d5 0x3c4515446b88ea 0x98c21f8a3094c7 0x28c6531876307fa)) (q (w 0x129a532c37707bd 0xc0e28d83070606 0x302533c0e913b5 0x29ae1e58a698122) (w 0x209c2ea8a170f05 0x261416983070602 0x27023c1c5450f2e 0x1e2439081dd13ba)))) (q (q (q (w 0x1c84162879b0b22 0x27744d747978f12 0x1e5c3cd85910e42 0x168451b896a8f2f) (w 0x1dfc51c87830f2e 0xcd41f9477f9462 0x1e5e0d384b08f07 0x1bfe3bf8a5b0dfd)) (q (w 0x179a3bfc0e907c5 0x4a415b45e7887a 0xbb61768912856f 0x208a489c59307ed) (w 0x932411c333013a 0x163c257424d8486 0x26162c984b092d7 0x27761b9840d06a1))) (q (q (w 0x28c616e82df1051 0x81451cc0390301 0x17342c084950926 0x8162fe8501104e) (w 0x17f616986030ba9 0x26f60f782c91379 0x3c00a80190da5 0xaf42e34a6d8e1a)) (q (w 0x1446288849894df 0x1722538c4170b55 0x29ce15e827d03fa 0x3d40ac81570529) (w 0x25d603e897494eb 0x29e638b8a778e4a 0x24fa53dc5a30af1 0x29f639e872d09d6)))))))) (q (q (q (q (q (q (q (w 0x45a53fc14d08c1 0x8cc17e4a8180ee 0x208e04088229507 0xa6c37b829914f1) (w 0x2a161b8833e94f3 0x231a347c68f0d31 0xcdc22e4a87885a 0x2a2e28c854e9513)) (q (w 0x29f626184bf14f9 0xe061c0820d0a25 0x1c6c0aa81590501 0x35c45f451394f2) (w 0x2a3615c827c917f 0x150a547c39508d9 0x2a462b2856d072e 0x2a0e16d82b91505))) (q (q (w 0x2a4e196853d095d 0xc7a419c2d31065 0xb6c5174a9586fe 0x246254bc25b05fa) (w 0x2a5c38b8a2f1506 0x5540ac827d0572 0x93248cca790e36 0x28bc16d82fd11ce)) (q (w 0x29dc38b827d0572 0x54c0ac851301ae 0x29e438d81550e6e 0x464031834482a7) (w 0x3a41db83e3061e 0x246439e8a750e4a 0x4660a986f70802 0xff40a9c8990a25)))) (q (q (q (w 0x180c08cc1190e52 0x48c2dc8586849b 0x1cde15a80d30a27 0x164c53c8475026a) (w 0x10bc34b89d49233 0x28be39a871f000a 0x177c22e851910f9 0x27fc27485c1145e)) (q (w 0x29f448c872d127e 0xa0406b827d0572 0xff412d872902aa 0x5643a185a10af2) (w 0x1c6c4ba871702b6 0x2a2243ec74714f2 0x25ec2438a2f0b82 0x24660ad815513fe))) (q (q (w 0x28bc08783710689 0x159c1d3845d08c6 0x24fe2d085c309d2 0x24fc21184210d1d) (w 0x146448c872d0992 0x1cc425584a9071a 0x168412d857910fa 0x56c00281570e86)) (q (w 0xa0413e87350e3e 0xff4394815502b2 0x29e438d89750e2e 0x4642fc824d0e8e) (w 0xd140858294800b 0x5540ac828102ae 0x1cf41db8a790e36 0xa0406b89930e52))))) (q (q (q (q (w 0x29e438d815502b2 0x5560a688688233 0x161fe80050231 0x1c9400284010ded) (w 0xc1c352400582a6 0x54e183869c8233 0x11ca0abc3070d41 0xc1c3514159860e)) (q (w 0x9362a6896682b7 0x20ca168c5f305a1 0x97c49a43078c06 0x1a76082882288e7) (w 0x287a350c4d913b9 0x136427f40118022 0x13e60f984f889ff 0x21e04380090111))) (q (q (w 0x2261eb835307a9 0xf56259857d096d 0x2222102c4c70409 0x5ac41243d786d6) (w 0x12de23888668967 0x1415d82bd12c5 0x175450989868d47 0x273a352c0f105ae)) (q (w 0xe450046f78032 0xb5c4c385d507ca 0xe0409c42d781e2 0x25e442a47178baa) (w 0x9f410a82a9018a 0x213c14a81af0502 0x1c6e002819304c6 0x1c6c0d781f504f9)))) (q (q (q (w 0xa0238dc19304c6 0x1bfc131871b003e 0x5ac23881930362 0x1c7e48884db0e37) (w 0x1c96349867f0629 0x6c2394c16f0501 0x17520cac19500d2 0xaa4505437d86fa)) (q (w 0x1414a82930332 0xaa415582908e5b 0x1cd644384a88e63 0x268239ec219042a) (w 0x7cc0b947438f8a 0x1e9c41886e282e7 0x1ea23a3c3b7077a 0x6a411c3bd0772))) (q (q (w 0x1bb400a800f0032 0x215654784689067 0x219e207841508b9 0x21f6109821f0aa5) (w 0x13fa444c3fd07bd 0x24462a7855303ee 0x244a48cc4150d31 0x178249fc43f0206)) (q (w 0xdac22f4805900a 0x14435496788c2 0x1e66002879890d7 0x1a307c0050c1d) (w 0x143094007800a 0x1876002861c8c27 0x186a30ac0050c29 0x1432e461b800a)))))) (q (q (q (q (q (w 0x197e002865e8cbb 0x186232cc0050cb1 0x1432a4619800a 0x76e00281da8cab) (w 0x258a414c0051051 0x144b44963800a 0x25d6002899a92d3 0x230a33bc0050ced)) (q (w 0x1450548c3800a 0x160028a30930f 0x266e1ff84010e21 0x268630d86510339) (w 0x1bca4e7c61b0cb9 0x191a4eec7ad0772 0x154a505c1710c36 0x5436a4a13876e))) (q (q (w 0x287e3db8019001e 0x12a2517c61d06a1 0x213a518c2950aee 0xa0253ac19905be) (w 0x57c43f4a7782d6 0x195c353842490ff 0x282a209c413084b 0x195e13e827f004e)) (q (w 0x14842ef83870a9d 0x282e0b6827c8d4f 0x164c0d183330969 0x20062d0880094f3) (w 0x173a53ec16b0369 0x1f72541c4e109ce 0xedc544c6ed04be 0x186433d4a8f8772)))) (q (q (q (w 0x1544011897f043e 0x215c0da84890aaa 0x13ac3c282bd0576 0x12ec258497f82d6) (w 0x12c402f84ae952f 0x293a54cc4e509c6 0x64c1484a4f8666 0x2a0c3f24a9b84c6)) (q (w 0x2a7e24a87c4953b 0x1e9a550c1930365 0x2a960c98aa3917a 0xd14466c1651199) (w 0x2a9e27284e1036a 0x8cc3d3807b1541 0xd7c12f88330eb2 0x161a554c35906c6))) (q (q (w 0x292c3c14aab84e2 0x134c24a47838b1a 0x2a0a556c4e509c2 0x5944f84aaf85a6) (w 0x2aa424e8233155a 0x20a24f8c7590f8a 0x2a945364aa989e6 0xd7c1ac82330546)) (q (w 0x27c64f8875906c6 0x1e9a552c19310e5 0xa6c3b84ab19426 0x2ad62c885e89567) (w 0x2ade27384e305e6 0x7b439d87470aa9 0x1f742f987e509d6 0xd7c2fd8a1f0bf2))))) (q (q (q (q (w 0x27c455b836306b2 0x64c42b473b8466 0x64c03b81b28e8f 0x1d64119874690af) (w 0x235c5444ab793e2 0xa6c53688570326 0x1cec3f48ab70ee2 0xd64119875913e2)) (q (w 0x1e9a39dc36306be 0x215e28d85530776 0xbec42b8ab50fd1 0xbcc27184e70466) (w 0xd8c1af82591066 0x1cec12d87dd06b2 0x215e15d882a8e77 0x139c46bc5911321))) (q (q (w 0x29f43b8499189c6 0x12f43a18233053a 0x1f41af835906c6 0x1cec3e884c50eb2) (w 0x2a640dd44c58f4e 0x139427184c50962 0x6ee39d87d10b16 0x12ba262c58f0bd1)) (q (w 0x139427189f18b26 0x1e412c86ec9513 0x2ade43883430eb2 0x261255cc8bd0eb1) (w 0x9643ac88bd0316 0x158c3ee83bb0dda 0x8cc3d38ab7074e 0x1cec3e884e509c2)))) (q (q (q (w 0x13944f8832109c6 0x29b4271873b0fa2 0x158e1ac835f06c6 0x1e9c0c581bd1571) (w 0x8cc2c984b9037b 0x138c39d87d109ca 0xd7c1b18a6d0ac6 0x8cc0de49f186b2)) (q (w 0x2ae62c984b8837b 0xd02547ca8f0f4d 0x135403e81b5119a 0x2a3c1fe87b6919b) (w 0x27c419087a7156e 0xd641af836314da 0x2a9e03e8aa693e3 0xf4c12c875909aa))) (q (q (w 0x8cc23683a70ac2 0x1e9c0dd835f06b2 0xd7c1b18a6d0ac6 0x2ada0ddc9f106b2) (w 0x12e419087a7151e 0x1f4427284e30b26 0x6ec50f81bd0e76 0xd641af836314da)) (q (w 0xae44a341bb8ac6 0x138446687a6837b 0x6ea2b0c75909ca 0x5ac3b841bb85f6) (w 0x139427084928ac7 0x1d0c03d8a7c919b 0xd7c1ac84bb0f4e 0x5ac54f49f186c6))))))) (q (q (q (q (q (q (w 0x1ec547c1b502ca 0x97c41984e10466 0xd8c272825b0eb2 0x2a3a54fc35906be) (w 0x124a547c4e509c2 0x78c51cc4951472 0x1e9a0f1c4e509c2 0xa7c0dd4a9f953e)) (q (w 0x155419e8722956f 0x173c3f2897f09d6 0x5ac13e82b905f6 0x2a3c0f1874304c6) (w 0x2a7c3ee8ab70eb2 0xd7c1ac84e70466 0x9cc27084d706c6 0x32c0a985788b9f))) (q (q (w 0xb7c16e87ff0cb2 0xa440b3816900da 0x98c0d781b3052a 0x1edc20288da92ff) (w 0x21b61a1886d074e 0x186c0a980c90af1 0xaf415d865d0cb2 0x6b403a882504fa)) (q (w 0x25fc0c6819110da 0x11e454187e50b42 0x12e419087a709aa 0x138c11985450b26) (w 0x1f443c484e509ae 0x20ca03ac2630eb2 0x1d43ee825f13e2 0xbdc15184c50fd2)))) (q (q (q (w 0x138c273823305f6 0xbcc1b1835f06b2 0x173c0dd873b0fa2 0x16844bf40758eb2) (w 0x131454187e90fca 0x5ac3d382fb05ee 0x1d6403a818b035e 0x135c27184e70466)) (q (w 0x1cec3e882f30f12 0x52a03ac5cf0396 0x1d455941ad80b2 0xccc3cb40758376) (w 0xbee44982908377 0x138c273843d0be1 0x7e40ff848486c7 0x139c2c885e6898b))) (q (q (w 0x191432c45cf89c6 0x1cee03e81b48bcf 0x1b3a3cbc05f14a5 0x147c41448338cbe) (w 0x12c454c81a690db 0x2abc3f2458b8b16 0x25fe0b5897a9127 0x13940f484e30b15)) (q (w 0x1f14275897e8b17 0x1d642c587d103c6 0x78e14e82a10ee2 0x1d42b287dd1126) (w 0x17122c5c4e109c6 0x78c3ee48938b42 0x162c2ff87e50c0e 0x162e469855483c7))))) (q (q (q (q (w 0x284a4f8c31f07bd 0x13b44144a538a36 0x22fc3914a8f89de 0x2a660b584eb0502) (w 0xa743b88193113d 0x1d643e887c500fa 0x1e9c26684c1098e 0x2a7e38681e30fba)) (q (w 0x78c2cc8a8d1505 0xa843ac816b04c6 0x1f922ccc29d0ee2 0x78c2cd85991532) (w 0x98c1508759153e 0x422ccc29d0ee2 0x139c2c3827101a2 0x165c2cd84e503da))) (q (q (w 0x16643e284bd053a 0x16419a41e383c6 0x78e15181e283db 0x138c27382eb1569) (w 0x1a8c54e45998bf2 0x9f40da818d0572 0x1dc40b58263113e 0x1e9c03e84d712a2)) (q (w 0x12ec3e284c30eb2 0x15a41af83d10152 0x138c03a856506b2 0xfd2541c7dd09c2) (w 0x3d421f8a8d87fa 0xb6c0c287869533 0x35c16582fd0272 0x2a640898115054a)))) (q (q (q (w 0xe9c0f188710642 0x15a43ac870d00fa 0x2a0c03a84e109c6 0x1c3425d84c30f4e) (w 0x13843ee84e30aca 0x1cc461418580ea 0xa4c25289d50686 0x135c42789050ff6)) (q (w 0x261a3c3c2630f12 0x282c541c0db01b2 0xb7417e82b904fe 0x29d42bc878705b6) (w 0x2abc3f285a113fe 0x11c414c877104c6 0x1e2426b84c90f8a 0x16643f487a7074e))) (q (q (w 0x15a42b287d10f6e 0x2a6603a84e109c6 0x198c16e89210c25 0x1cf411f802b12c6) (w 0x6c41a2832503e6 0x64c03e88710366 0xf440548a990eb2 0x135c1af83590f4e)) (q (w 0x1f442b483a70f12 0x1fa427084e300ea 0x222254cc7dd0b32 0x230c32c4a9d861e) (w 0xe9c54e8344953f 0x1e9c1e686ed00f2 0x1d427084e30ad2 0x2abe01a8180953b)))))) (q (q (q (q (q (w 0x1f740c28a9d1531 0x7e432c41858e1a 0x42c461882504fe 0x98c3c484d700e6) (w 0xb7c16e83431533 0x26140c5884f052a 0x138c14c877104c6 0x1e9c19083a709ca)) (q (w 0x7a454485930376 0x138c03a856709ca 0x6ee2cc87e909c2 0x28820f4c2bd1415) (w 0xb740f4882910d6 0x15e44ff88670f0e 0x98c3c484d708e2 0x2a623c3c5a114ea))) (q (q (w 0x1cb2505c10b10ae 0x9f4396c0d9057a 0x62c0e78165104a 0x18c0398a0b052a) (w 0x1f14466830f068a 0x98c53a87a70f0e 0x1e2426b82990ee2 0x138c03a8567074e)) (q (w 0x1f442cc87e909c2 0x25442b148cd8376 0xc3c0b2849b0f8a 0x1e9c03e83450362) (w 0x1f4446687590326 0x1d42b383a70376 0x182c3db84e109c6 0x6ee3ee86030fca)))) (q (q (q (w 0x1ca22b1c61d0d3d 0x1fdc16e898701b6 0x40c08f8147085a 0x23404e86790186) (w 0x73417a80c1017e 0x29d41dc81e90dda 0x1e2426b878704c6 0x7a63e887e900ea)) (q (w 0x1e1e061809d0cf1 0x1f140f482990ee1 0x1f942af84c30992 0x182c3db85990c06) (w 0x157e06c8a2e83d3 0x5a407c80f70ffd 0xb740d8829502ce 0x11e41318a9b0326))) (q (q (w 0x1e2426b849d09a2 0x1f40f185990fd2 0x1dc43ee81e90eb2 0x2886132827c919b) (w 0xcaa351c6a312c6 0xc444ea804d0d12 0x28444388995022a 0x1a8c1dc814d133e)) (q (w 0x5ac0da895d09f2 0x23343e884bb0f8a 0x16843c484d70ee2 0x16643f486030fca) (w 0x1d6403e860b0f6e 0x1a8e3ee81bb03d2 0x258a466c2670521 0xc3c4cf896592ca))))) (q (q (q (q (w 0x6c40b281f30932 0x13440c98aa10e7a 0x139427084d7093a 0x78c3ee85990fd2) (w 0x2542268c75900fa 0x1a8c26887d10976 0x182c3db81bb03d2 0x14942ef41bb8fba)) (q (w 0x6ec3d341e98862 0x25d20c2c70d030a 0xff423341bb8052 0x13e44e744d1887e) (w 0x1a8e30c86bc8b33 0x1a405f87870c39 0x1d43c4806300e2 0xd141b7846280d3))) (q (q (w 0x26342314787875e 0x17323eec3af0622 0x173627084e70c0a 0x13424c6c2730549) (w 0x13ac2aa8a89874e 0x6143db85cd0fca 0x2a7620684249533 0x1974559c63f02a1)) (q (w 0x237426b87f70552 0x1edc2e687e50b42 0x2a6411c82350476 0x109255ac1850eb2) (w 0x221a55bc78909ae 0xdbc4c189430356 0x1a9c2a785dd156e 0x168427585c3081a)))) (q (q (q (w 0x6143db85cd0fca 0x20a41548904910f 0x103444383d70a96 0x2a6411a8239156a) (w 0x1a9c46e878909ae 0x1f942d084eb0b86 0x1d640c287b70b9a 0x221e55387a687af)) (q (w 0x12542b083211571 0x1f40c581b502ca 0x138c3e887a7117a 0x78c2a284e509c2) (w 0x1f143868759030a 0xc4034456187ae 0x1bb41df80c10d36 0x6d4031807d00ee))) (q (q (w 0xe9c1c38aad02ca 0x23dc463855309e2 0x1d42b0849d0a36 0x17343f285a10a8a) (w 0x1d640c281e30f6e 0x1a61eb87c50e1a 0x15861c588710f4d 0x5940d8818b1571)) (q (w 0xd14190830f0932 0x1f443d3807d10e2 0x139427084e30ddb 0x21024a1c7c50e1a) (w 0x260e3c484d7153a 0x12b40d8807d0651 0xaa432f868d0326 0x5940ca84d71306))))))))) (q (q (q (q (q (q (q (q (w 0x13c455685610eb2 0x146c46388010a9e 0x16842a28943093a 0x78c3db85cd0fca) (w 0x8d41eb87c50e1a 0x6143ac80690472 0xf5e1b58a9c832b 0x15342ef86a70b86)) (q (w 0x135c03481950a96 0x17343f285a10f12 0xefa034c1850f6e 0x14842a9419580ee) (w 0x221c3e243bf870e 0x61438684eb0a8e 0x9c13d89748a97 0x45408b81b50096))) (q (q (w 0x17143d388bd00fa 0x16843c485df0a96 0x1c343ac85cd0fca 0x65603e81948d1b) (w 0x1f163c484d71539 0x197c34d81951229 0x86c551419589ae 0x1f1442082a9032a)) (q (w 0x13c42a589050aa6 0xefc2e687e509e6 0x1c343db80690d1a 0x15520cac1850eb2) (w 0xefc0ca85c307ae 0x16843c484d70d1a 0x6143db85cd0fca 0x1aac219406980d2)))) (q (q (q (w 0x13c44c141958cb6 0x168403485490bbe 0x6143db85cd0fca 0xa9413982be877f) (w 0xf5e15486190cda 0x8e411a84d7077e 0x1f940348549120a 0x1d640c287b70b9a)) (q (w 0x15342ef856103c6 0x17343f285a10a92 0x1a438681850f6e 0xf5c2e243bf8eb2) (w 0x78c2e687e50b42 0x8e411a87f709ae 0x1d640c285cd0fca 0xdac4db87a687af))) (q (q (w 0xf5c2068ab706de 0x1a41df86a70b86 0x1d642e687e50b42 0x1a63db81850e1a) (w 0x18521dfc21b0365 0x174a1ebc6590322 0x1f9427084e705a6 0x153c28d86ec8a9b)) (q (w 0x1c3427284e109c6 0x15242a544e1830a 0x15862d081850bbe 0x152e0c2854b1561) (w 0x152441482dd1209 0x10bc218854b046a 0x135c27984f10ac2 0x1fda2a5c1850f12))))) (q (q (q (q (w 0x16ec30680751292 0xae42a284530bae 0x16840c2854b0b8a 0x13844a6456183c6) (w 0x8e441482bb0ee2 0x158422a8555046a 0x171421084230572 0x16842a585c30d4e)) (q (w 0x1e2426b80690a9a 0xd8a034c759030a 0x17ec2e743638b22 0x10342e144e18fd2) (w 0xbac4c8454b8b46 0x1a603485618fd2 0x17122e7c59112b1 0x20a4346c5a50576))) (q (q (w 0x1f942e687b68d37 0x1aae0fa88288b9b 0x24fc52380370cf1 0x1f442c9843f07fa) (w 0x6143db85a1118e 0xb6c1b187e90b9a 0x297414943638f6e 0x139427388e501ea)) (q (w 0x1fa42c8843d0cf3 0xd8c2e687b70fee 0x154c0fb854e86c7 0x1415c88748b9b) (w 0x1174210842305fa 0x177c29087a7076e 0x135c2eb85a10c1a 0x114c2a280750f12)))) (q (q (q (w 0x6141b1854d0b76 0x1fa203ac2db03c6 0x139c16d807511ae 0x1fdc2b0407589c6) (w 0x192a03ac54d00ea 0xa6403441e38caa 0x170c1b5854e86c7 0x22dc002456189e2)) (q (w 0x1f42376c5dd0ac2 0x19e640086790b26 0x9fa0f1c1e30339 0x2a41e947599132) (w 0x18642a98661047a 0xd7c1ac82df0bba 0x1a40d4854509ae 0x19e41d3818500ea))) (q (q (w 0x98c3ac82bb08ce 0x10b42d083fd116e 0x1edc0c2854d00ea 0x1edc27083630ee2) (w 0x10bc21886ec80d3 0x1d43c484d70b42 0x1fa21acc1850a9a 0x139c16d835912ae)) (q (w 0x1a403a842d09c6 0x12e21acc3630ee2 0xa4c0c58a0b12c2 0x1e9c1db8263109e) (w 0x200429187d10b26 0x139427185a10bc2 0x15341b1877106b2 0x1a63868069030a)))))) (q (q (q (q (q (w 0x139c03485cf0fd1 0x1a603a842d09c6 0x3bc454407581d2 0xd660198138830b) (w 0x231c1afc56f0951 0x19b416043638a36 0x88c2a944d78c32 0x183c31680dc89c3)) (q (w 0x86c11184a889c7 0x139e0ff855489cb 0xf822a6c3b708b9 0x1a6034840100ea) (w 0x1d61c783870aa5 0x2362208c4110af1 0x19d417045cf871a 0x174c2cf85de8c5b))) (q (q (w 0x1bb625085788cf3 0x1552386c54f0fb5 0x5cc0d9475983ea 0x74417041738362) (w 0x186c33a8671057e 0xb3c48341d18c26 0x205438a42bf935e 0x265a170c6fd0e26)) (q (w 0x13742bc4675803e 0xe342a7477189be 0x7dc0da4789870a 0x98c0b387fe8f4f) (w 0x27403047b782d6 0x16a415485e28f8b 0x14bc23a896a8fa3 0x1a4408c47e58976)))) (q (q (q (w 0x8e411a86588233 0x205615d8a208fd3 0x196204dc2210135 0x99c145828d044a) (w 0xa44157857890eb 0x17f628085fc910f 0x163c23a852f152d 0x191e34086468b1f)) (q (w 0x1dca340c4bb0925 0x1dac3bc876d0b1e 0x1a0623a868091af 0x7ba174c06905d1) (w 0x1a440841ef80d2 0x145e03485169023 0xb0a164c0690591 0x1a416242c380d2))) (q (q (w 0x3e034800e858b 0x20c2101c0690405 0x1a400a483180d2 0x660348018802b) (w 0x2702480c0691201 0x1a44e8490780d2 0x250e03489e0922b 0x1bda4acc0691379)) (q (w 0x1a443f46f780d2 0x21fe133888680d3 0x1d2439f858f0e65 0x15522c7c15f0e5e) (w 0x221e2a7852d046a 0x1b5a4a9c5a512a5 0xb4c38b496b801e 0x260e00c86c48e2f))))) (q (q (q (q (w 0x25aa2b5c5190ad5 0xd0a4b5c019002a 0x6435b499180ce 0x15cc13e4997801e) (w 0x11ae25f846a935f 0x260e00780151305 0x171a4dec4810cad 0x27c05c49c1935e)) (q (w 0x196032811493a3 0x23c4f0c12103dd 0x282e1648139026a 0x1860cf80a500c1) (w 0x38e07180ed0da5 0x130c29782510ac9 0xf0c1e4898281db 0x260e00a8996833f))) (q (q (w 0x7ba4cbc51f0aa5 0x672510c2c911ce 0x148c2f04a5d8436 0x2a661038188952f) (w 0xcfa54ec1fd04f9 0x98c3b8436b86d6 0x2a9e29984b09547 0xbb60f7822705d9)) (q (w 0x7ba49dc0811275 0x93c49d4aad8a1e 0x147c0cc84a89277 0x2aa62788aa88a3f) (w 0x2fa558c87d1341 0x121a0e5c1cd0396 0x1ac089427984f2 0x2ade28c83d4956b)))) (q (q (q (w 0xa5455cc21b0ced 0x1a8e35184fa9577 0x11b250dc14d1435 0x48c09943c7878e) (w 0x2afe0fc8676957b 0x2ada560c19b139d 0x9140f74ab78642 0x179c0b84ac3849e)) (q (w 0x2b160fc84d68bcf 0xee41a14ac78552 0x1ede0b487b69593 0x17ac168c2d105d1) (w 0x15662ac89009597 0x16b42f483a10f39 0xbf412382028bd3 0x1e760a68a808407))) (q (q (w 0x7ba480c5091021 0x141c2b64a81814a 0x142628481ee8a0f 0x107a260c4c10f55) (w 0x16bc2e94acd824e 0x2ade0c58ab6959f 0x4c2514c4bb1451 0x16c4556420d841a)) (q (w 0x2ab616485d10baa 0x9f228ec51d10d9 0xff401b486d82ce 0x1e0e1ff878295a3) (w 0x2aa2176c2c305d9 0x13645474aa989b2 0x147626d851c951f 0xafa39ec1990e79))))))) (q (q (q (q (q (q (w 0xaa40e842bf85d6 0xb5e35282d683a3 0x142215fc5f9057d 0xb242e885d50b62) (w 0x142603c81168593 0x15422e8c2db1535 0x20cc29646a583fe 0x20ce09181468a5b)) (q (w 0x11a2569c1690501 0x14bc4764ad58872 0x23b60af81630e92 0xf9a56bc0e507c1) (w 0x92417e4ad9806a 0x4e256dc2d30592 0x52a56ec08d01de 0xe5405f4adf8142))) (q (q (w 0x12621cac0a10296 0x1552570c50d0632 0x12e2571c1fd03e6 0x2e2572c9f90726) (w 0x1cc44b4ae78106 0x11d40bd889a95d3 0x1ca4189882e95d7 0xddc18f482f82de)) (q (w 0x2bbe011848695db 0x2b6a578c5af1475 0x180c480ca3f1202 0x2bce07286d695b7) (w 0xc22450c0e51141 0xc641b280150032 0x24541f24af5863a 0x2bde1b2830a922b)))) (q (q (q (w 0x228e17988a31021 0x264242dc26310b5 0x1bfc27149918776 0x213a57cc0c509c7) (w 0x2ea57dc2df031a 0xc241ef4afd813a 0x1d3c45f828295ff 0x197c4d948bf82d6)) (q (w 0x2c062808a289367 0x98c4214b038f62 0x2c1e14d871c960b 0x2c2637880790f55) (w 0x161c1f280cf04e1 0x2c3610989629617 0xf92391c30f0e45 0x1cac4804aaf955e))) (q (q (w 0x29061758a409203 0x27c221cc43910c5 0x99c4e749f1806e 0x69419884b8961f) (w 0xa643bc43318a7a 0x8142c082868a7b 0x131c2808a15104e 0x27c4532846c840b)) (q (w 0x209e2a18568850f 0x12362d7848d07bd 0x11024f8caf507bd 0xb7432e43c18782) (w 0x25ec2748a3e8883 0x3a41f24b1182d6 0x2c4e1db88ea81d3 0x2522411c8230ddd))))) (q (q (q (q (w 0x64c1b149498466 0x28c60c98a30962b 0x28c24a4c9490bc1 0x1c444b4a318a36) (w 0x13a406b86da80e3 0x177c111852a962f 0x15c62b887fb1633 0x126424d847509a5)) (q (w 0x6d418784e902ca 0x8ec03d88f30aaa 0x136426d870c8ff7 0xcfc01183168e1b) (w 0x160425c40238686 0x36c06c861c91e7 0x225c0b78aee9637 0xde41bb849295df))) (q (q (w 0x2c7e2ca82a4963b 0x2402590c3b50a9d 0xa6438e49018c06 0x2c960f988f69647) (w 0x1982593c0290681 0xb742f14b298c32 0xedc3d24b2b8b52 0xfca386c7db0e1a)) (q (w 0x136c2544b2d87fa 0x14c44814b2f89ba 0x2cc606d86149207 0x7ba1ebc18d07ad) (w 0x230c14a425784ae 0x98c06c80db07ae 0x2cd60cc88ce9667 0x2cde2bd857f11c5)))) (q (q (q (w 0x279608a89e50685 0x161a59cc0f50225 0x6d259dc16102c6 0x5ac03e889f0426) (w 0x2cfe1ce8230967b 0xe4e1c980150669 0x2d0621885210bc9 0x17ac1cb855b079d)) (q (w 0x13ac32b4b438be2 0x7c0884b4589e6 0xb1c15b4b47822a 0xaf443642b78b62) (w 0x21b62108350858f 0x45402180450955 0xc2c1f9498f931e 0x1fee1dd87fa9693))) (q (q (w 0x153a487c3b3121d 0x58c25a451d8a3a 0x11144b54b4b82be 0x227435b444b8896) (w 0x132e265872e969b 0xdaa5a7c5ad1675 0x57424a436b86de 0x28345014b5182c6)) (q (w 0x28362c88b4e9407 0x58c0ae85010931 0x2d4e1c58828969f 0x52c2c8839f07f5) (w 0x66c19284ac96ab 0x19ce33982c096af 0xcd41f8839f0295 0xfc624e8013143a)))))) (q (q (q (q (q (w 0xfd4223844d13e1 0x1adc54d82db07e2 0x3437c8401053e 0x1c621f8c013002e) (w 0xfc435c871f053e 0x4c00b800d0df2 0x1be207fc6f901fe 0x2aa42a743f1853e)) (q (w 0x1be407f8b0696b3 0x204c265871881ff 0x27ac38e44cb91aa 0x58c0ae870096b7) (w 0x12e4196861e8e03 0x57c009800d002e 0x24cc24c461f82c6 0x19dc16e86189267))) (q (q (w 0xa5414986410436 0x1e34039810d02e2 0x2d760fc83b7136e 0x192439881ab02e1) (w 0x19ec34182190c32 0x1c0418b85550a9e 0x2d74187836f0056 0x1ce4415882503f2)) (q (w 0x6ae1318479076e 0x35c08788eb07c9 0x1c0616589ea8c93 0x117432481ab0e3a) (w 0x58452d86d31092 0x5c00683b702ba 0x213424c41ab8026 0x2ca411e484d8642)))) (q (q (q (w 0x15542a7821911d7 0x135a4f5c4eb0576 0x1d2459588ff0a46 0x5b44f58745141a) (w 0x12cc41588250572 0x254438e48ff8e72 0x1b4c0a6864911fe 0x6ac35c884914b6)) (q (w 0x4c00b800d076e 0x1f458983de8357 0x17fc169837c91ff 0xa8453b86b69627) (w 0x5c35c89db01ae 0x8f2594c013001a 0xd4403e80790cd6 0x1c8422b842313ca))) (q (q (w 0x2062335c42d0e72 0x19ac45a856f13fe 0x175c20085910da6 0x1c84009800d002e) (w 0xe3c27c854b0e72 0x15542a782190356 0x1b4a5aec4eb076e 0x1ccc20085930cd6)) (q (w 0x2d743a488ef0a36 0x152c009800d002e 0x8640d5838f09f2 0x13ac1db85550a9e) (w 0x1a344a6871c8cd7 0x237421182b91052 0x1ce439085a111de 0x5c35c84eb0a96))))) (q (q (q (q (w 0x20625aec013001a 0xfcc190833f0622 0x19ac5ae87490b22 0x153c27c838f0432) (w 0x1ae4275854b0aaa 0x1c84009800d002e 0x6ac21683b70e72 0x1a345ad466b8e8a)) (q (w 0x170c15c84231052 0x1c840ae81610b8a 0x13c440c4b5b8e72 0x2d6a5aec7390e42) (w 0xedc5ae85c50eb2 0x1d1459d859f0356 0xe3c57a89328eb3 0x24ce0b1815d0706))) (q (q (w 0x4344908b0f0525 0x1b4c1a2807300d6 0x19dc24c880b061e 0x118c2e384e909e6) (w 0x5743ac84210a96 0x175c39c872102c6 0x2cec2d989330b3e 0x4c00b800d0b22)) (q (w 0xedc0d587450cd6 0x98c13481d08eb3 0x1ac0868295052e 0xc3c369834500e6) (w 0x171c27484991016 0x5c210854b08c6 0x58c0ae8013001a 0x2cec2cf85d70e42)))) (q (q (q (w 0x8642a741d18b22 0x21f40e88b5d0aaa 0x6ac1db89330eb2 0x2cec2d985d70e8a) (w 0x2d620e8c66b0b22 0x146c48282dd05be 0x4c00680170da2 0x1d663a487450e42)) (q (w 0x150428a884d0971 0x2cec2dc835d06ae 0x10bc21887590b26 0x151433581d10e92) (w 0x58c0af815d03be 0x6ac1db81eb03ca 0x2d34324811283a3 0x3d436986b700fa))) (q (q (w 0x2d2c1fd8401097e 0x164c30f82b307e6 0x10b41db81e50a8a 0x7440b1815d15c2) (w 0x4c00b800d0356 0x198c154865483bf 0x8f4591882b100a 0x26dc269810f021a)) (q (w 0x21a450d8b51068a 0xdcc27a84e906e2 0x154c488854f0e7a 0x1ce439085450b2a) (w 0x11e40e885bb076e 0x3fc0d58431085e 0x5c0ef86d10a36 0x7ae3a48013001a)))))))) (q (q (q (q (q (q (q (w 0x17bc1f983210995 0x1d042c683ff0bfe 0x77c368851b03d6 0x4c00680170e92) (w 0x77e0e881ab085a 0x2a3c0f5c2dd1351 0x11c428d851f0a9e 0x10bc1db87210da2)) (q (w 0x77c35c87490862 0x5c0d581d1141a 0x2a3a159c013001a 0x17842a782dd05be) (w 0x213c021819c86bb 0xd0c0d48b230ca2 0xd9c19084d513a6 0x177430f84b90962))) (q (q (w 0x16541ae85190a46 0x1ce4390816302be 0x1ae4218842f076e 0x2cec2cf849d03be) (w 0x28343a482b30b26 0x5c00681ab0a8a 0x2ca20d5c1d10026 0x1d0414e86d704c6)) (q (w 0x74450681df0356 0x6ae009800d002e 0x7462548a07094d 0x9fa0efc42113d9) (w 0x1c9a159c5730b7e 0x3644e741ab8356 0x64415d80db06e3 0x227c42f8a77058e)))) (q (q (q (w 0x5ac39c8721167a 0x1c02265c26300fa 0x110a27ac15d02c2 0x6ac39585bf87fa) (w 0x1ccc2c988208c3f 0x6ac39586f901fe 0x2bd42bd88628cd7 0x6c19083c3165a)) (q (w 0x1b841878a2d067e 0xe9c1fe843f07be 0x4c00b800d09a2 0x2372380c1ab0e56) (w 0x132c1a1807913d6 0x164c25c86e10642 0x13ac2a7851b0e66 0x58c0af87010d72))) (q (q (w 0xe9c2d088b70e72 0x6ac39584d113f2 0x13d436b87490cd6 0x7940098017001a) (w 0xa1a0b1c61f0a8a 0x1cba265c47907fa 0x1d1430284cb0e02 0x19ac0d5872b02c6)) (q (w 0x62c25c86d082c7 0x201414b85190a36 0xc2c18683fb01ea 0x100453641ab82c6) (w 0x13d61fe8a1e8997 0xabc0fb8a231051 0x231c2a7821b0ade 0xd8e28d83630aa6))))) (q (q (q (q (w 0x187e200816315fd 0x1a840d48a1b0479 0x195432f84d30cc6 0x1d0c27481f70926) (w 0xedc509835d0a9e 0x1ac418685450dc2 0xd6c184836105fe 0x1b4428d816306aa)) (q (w 0xb7c16e8431085e 0x164c30f86d30bb6 0xd841ad84f50b1a 0x58c57f816306aa) (w 0x19ae0b186ba86bb 0xc241b08889143d 0x117235dc35506b6 0xedc2a7836306e6))) (q (q (w 0x19ac46385a70d76 0x164c368851b06ba 0xd760b182ff0d62 0x284450d84310d41) (w 0x26dc42c88c286c7 0x8f4518819300fa 0x195432f866306c6 0x284c2a781f70cb2)) (q (w 0x2cb2335c51b076e 0x19ac35dca1f087e 0xd6c18582ff0d62 0xd740b1835506c2) (w 0xb7c16e861f0da6 0xd6c18586ba8e03 0xd740b1835506c2 0x44c32481148d77)))) (q (q (q (w 0x1b8430f86d3076e 0x8e401587fe8e43 0x3e407b88bd0362 0xb74390828b051e) (w 0x1e3423c82ff0d62 0x187c36986e100fa 0x35c1fe83e28e43 0x3d421f83fa8e5f)) (q (w 0x1c8450f872f0226 0x12fc37086b700fa 0xd841ad830b0612 0x187c369816306aa) (w 0x8b42a0472186ba 0x1fa2116c4b5095e 0x12cc0d782391666 0xb744a886d702d6))) (q (q (w 0xbfc35881a10d6e 0x1c8435c861f0da6 0xd6c2eb835d045a 0x151418681630616) (w 0x7040d3472f8316 0xd6c2eb835d045a 0x151418681630616 0xffc1f141c18e5e)) (q (w 0x198c1b1823c8e5f 0x153c0fb86550cbe 0x1b8435d83b71426 0x146417f86b10352) (w 0x70425c85410422 0xd7430f86d305ba 0x58c185835b0bae 0x9cc1528545061a)))))) (q (q (q (q (q (w 0xffc1ef41c18c3e 0x58c18481c106c7 0x7044a886d68383 0xc2c2eb822d0e42) (w 0xd6c1ae8545061a 0x1c0437041c182c6 0x6aa0e0c1c10da2 0x10b428d86d10b26)) (q (w 0xd760e085e30bc2 0x1b440c982990d6d 0x10b40d585930522 0xd761ae85730382) (w 0x164c25c818b05f5 0x20ec2f286d10a32 0x704185830d06ba 0x19ac37042fb82c6))) (q (q (w 0xff42008a1f0da6 0x147c4d482ff0d62 0xa4c07a83f50ade 0x10b418585e10ae6) (w 0xd6c1aa851b1076 0x164c368816306c2 0x62c427435d8382 0x1b5c36885190972)) (q (w 0x10b417d883b0bca 0x7041ae830b061a 0x7041ae81ab02c6 0x6ac22786ca8357) (w 0x58c18483e48383 0xfec07a811101ae 0x16440b1830b0382 0x269217dc1ab0d96)))) (q (q (q (w 0x20aa1aec1630612 0x86c3248825157e 0x1b5c1318807052a 0xbec37083b706ba) (w 0x7041fd80f50d62 0x1b2c2c881630616 0xd841ad84cb0356 0xc2c0e083f306aa)) (q (w 0x6ac365859102c6 0xd6c1aa83f309ea 0x58c18581c106c2 0x6ae0d586cb0b22) (w 0x22dc15e816d135d 0x79e0f382708383 0x45a17dc4090efd 0x11b20ddc1150376))) (q (q (w 0x184a1aac60b079a 0xf24497435d81b2 0x3d444e43c38786 0xebc21184628793) (w 0x10261968902879b 0x2a42265c9c30fb1 0x8060ee82010412 0x13d63f9829d0ef1)) (q (w 0x1f6230fc40707c1 0xd40c384bd138a 0x163430488bb0c3e 0x1d8403e827302ca) (w 0x1efa25ec7150f5e 0x1d843f984bd11fe 0xe456c44bd8e2a 0x181c45c82008c3f))))) (q (q (q (q (w 0x1ebc25e87ef098e 0x9cc30f81870302 0xe6405c42018fe6 0xffc10043998182) (w 0x111c1fb42018fe6 0x1fcc1518200897b 0x2682100c7f30542 0x40c4f9461f81b2)) (q (w 0x1aee2268af48cd7 0x1b2a100c20109e9 0x20943bc44f581ca 0x1c06078816501ae) (w 0x1c86380840107c1 0x159a39cc8490fdd 0x1bd41e28545134e 0x1d0e38083e08e83))) (q (q (w 0x28ba3acc07d1389 0xea41d7840b0186 0x1bdc365806b00e6 0xcb41998341067e) (w 0x1f9c2c983fb0642 0x1dfe01c830f0f36 0x209442f810b0e59 0x1d840bc877904c6)) (q (w 0x1e6c3f3807d00e6 0x77a396c7d902ca 0x185435f869309f6 0x217c06c80db057a) (w 0x27143b041df904a 0xc940ef877902f2 0xd141a083a9075e 0x1f9c3fa872d0f1a)))) (q (q (q (w 0xc3c23c81650f36 0x1efc18c877f0fb2 0x1c8438a874307fa 0x262c40741df8f5e) (w 0x1e341a0832107f6 0xff43df8491061e 0x77c2dd87af0e86 0x91459f83fa8e5b)) (q (w 0x25642bd8af50146 0x174c16d818b159e 0x42c15c8807052a 0x1d24131882510be) (w 0x1d840bc81770ef2 0x5940ef872d00fa 0xc3c4cf86f50922 0x1c543a183fd0f7e))) (q (q (w 0x1de2051c7af0e42 0x161c130828504fa 0x174c2d786ba83bf 0x1d82122c49105a6) (w 0xa16119825d0e76 0x1bda35dc3a10e81 0x1cda396c6bb088e 0x26dc3b081350532)) (q (w 0x122c39687ef076e 0x1efc187899f0922 0xb2c14187788e5b 0x1fbc39c878d021e) (w 0x10740ef47398572 0xae439c86bb0dee 0x10b41f582450e5a 0x1ebc0b2899f0146))))))) (q (q (q (q (q (q (w 0x1efc39087150e02 0xc64245830f07fa 0x352051c7430922 0x36459841df8b06) (w 0x1c0405183e4848b 0x28c24783e48147 0x1f44f240a38e02 0x1de4552876087d7)) (q (w 0x3d4335817f02f6 0x216c25a448b8146 0x3d40bc84bf0ef2 0x1d0c05183ed07de) (w 0x122e24587d908ea 0x1654335817f0549 0x80439080a30916 0x164c19688c88147))) (q (q (w 0x28c4a881868403 0xe401a83e48917 0xa14060448b8916 0xcfc03183b70fde) (w 0x267c37a83210682 0x97411642858e2a 0x6e425a41c38386 0xa140e180c10392)) (q (w 0x11c437a87d90b26 0x594243899f08de 0xddc3df8715061e 0x1ebc18f835306fe) (w 0x1f341f0840107fa 0x132c3e641b98072 0xfe419984f48387 0xc3c0b281c30b26)))) (q (q (q (w 0x122c0dc83dd0072 0xe601c866b0146 0x13f20dcc0d71049 0x27920e4c8490842) (w 0x8b619c833713be 0xa1648c840f08bd 0x12aa0e4c1c908bd 0xcf419b8115051a)) (q (w 0x1a8420b84630af2 0x187434982850392 0x7264be8615000e 0x3dc08880d90a79) (w 0x70c3ee83130392 0x1274238897b131e 0x1c540b2879b0fce 0xff43df87af0802))) (q (q (w 0x28c24587cd0e86 0x98c29e41c38d82 0xa1453d41c9852a 0x15e42de8462850b) (w 0xa1434986990752 0x15e443f85aa866f 0x21244348919081a 0x1c30e833709fa)) (q (w 0x72407b88c30516 0x6a43cd87e714ba 0x22520e4c6c10ca2 0x22b4088433780d6) (w 0x42c140853c8673 0xc454c441782ca 0x26142ad80318182 0x1bd417e81c5036e))))) (q (q (q (q (w 0x1fbc05884c304b6 0x8543128a130116 0x19dc461821d0446 0x9cc42f88970572) (w 0x1f6420b87870a7a 0x1e6c3f3846f08e2 0x1ebc19c828b05b6 0x722058c1650f9a)) (q (w 0x1f74189861b0386 0x3dc0588485090e 0x1efc0b2879b0672 0x1c543d7833707fa) (w 0x122c01c87430802 0xa12058c0a30f9a 0x90429484fd10ea 0xee41db86930132))) (q (q (w 0x1afc33286290752 0x3cc3bc40998d92 0x1bd441283fb0d3a 0x1e408583e5085a) (w 0x8b404c834308c2 0x1f9c3a48485090e 0xff43df81a902ca 0x164c00388c301ea)) (q (w 0x248430d81c30fb2 0x1c543d783370162 0x122c01c87430802 0x2663cd80a30f9a) (w 0x3ce08588250a79 0x1bd40e282990061 0x3cc1a183a70772 0x130c12d84b50642)))) (q (q (q (w 0x84c10f8a130fde 0x11bc148818b1342 0x6a40b280990aee 0x1f642c983fd0f7e) (w 0x2c4490861b0386 0x100438a87af066e 0x1e6c051848b0e86 0xd2421a89668063)) (q (w 0x230c3568031068e 0x1c541fe87bf0f36 0x14f2018c7430802 0x1c540188073112e) (w 0x122c3a187af0802 0x1d0c20087150672 0x3cc19c40318072 0xae447d409982ca))) (q (q (w 0x14f414c885f0312 0x35c058c1f102ca 0x1c540188099022e 0x122c01c87430802) (w 0x2c455c40318146 0x35c0848293052a 0x14f4412826310be 0x1c540b287e70062)) (q (w 0x28c24587430802 0xe616d88068063 0xa4a04cc2bb07ad 0xda418b40a39576) (w 0x21544f882868163 0x62630280f395aa 0x2bd20dbc43707ed 0x181c2f741c3888e)))))) (q (q (q (q (q (w 0x7d40f982828393 0x40407e86d6845b 0x27542d388c681fb 0x90634386890cb6) (w 0x141a142c3cb0495 0xcb44f742878796 0x4140818b488627 0x1b419543399226)) (q (w 0xdc5008a3e80db 0xd1e2ff83ff07be 0xda6201843f1469 0x25ea1ebc3250681) (w 0x100e27788f703e6 0x167220bc44f057d 0x291221ac607098e 0x23f43b544878c0e))) (q (q (w 0x111c1fc8af50642 0x122e0c9844d020a 0x292c24589e90ed9 0xf7c01b80e50dae) (w 0xa843a5858d13b6 0x8e42aa448b8eea 0x132e1db854e8957 0x145a0e8c24103a1)) (q (w 0x90616282cf0a66 0x122e3ba83ff0915 0x25aa277c1230291 0xf2c4b544f58246) (w 0x26ac09e81231146 0xbcc38e8811011e 0xad615a8512827b 0x33c1fb841d0b0d)))) (q (q (q (w 0x11d42c983e1019a 0x10262c98408819f 0x13f657a85030d01 0x111c09581df083d) (w 0xf92095c3dd15ea 0x79c2a041df81ca 0x107422584b90b0e 0x164c3cb8a470666)) (q (w 0xdc36b41e786ae 0x27c423a80cf03ce 0x2c7a0f3c5930626 0x1502189c1e70802) (w 0x12bc0d083a1089e 0x11d42c983e9096a 0x21144b54357897e 0x1a4011826f06ce))) (q (q (w 0x146430784b10cf6 0xd0c2a7807300d6 0x1dcc1db84790ec6 0x11ac0bb83210186) (w 0xcb4095849309d2 0xd5c081859307f6 0x100437e83fd0ed2 0x29e457586d70ece)) (q (w 0xc4c25f847503ce 0x4ae081812a80d3 0x2bac36b840903be 0x11d403484bb14f2) (w 0x33c57a81de83cf 0x2bac36b840903ce 0x11d403484bb14f2 0x33c57a83e283bf))))) (q (q (q (w 0x33a0f3c40101c2 0x125c4b580cf8256 0x11d451c81810a06 0x77c03484bb0812) (w 0x33c57a400b8016 0x11d400585050926 0x2e03484bb0812 0x1f40d888830681)) (q (w 0x1f940c587670642 0x127423c877911ae 0x33e25d854508ea 0x1a0424b8505155d) (w 0x1962095c4bb08ea 0x7ac34481f3125a 0x146419581b30362 0x23c425783850316))) (q (w 0xccc03e8341136e 0xc7436b8767007a 0x12743b7812b061e 0x2c25d84750b26) (w 0x1a40ef874b019e 0x17 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,314468809833471633322033012780),(3,1805979735667294212),(5,8523427185332647788569),(7,119860593524869),(8,1121522765549191315),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(17,11953940563712092479558),(22,936845489248256133),(24,17047003262),(27,1769605),(28,12818227222),(48,7305698876042572267655),(50,144128933447737351),(52,8855477612800669327412),(54,98531217785704222361460745),(56,238713322386694149),(58,62128782958640),(67,92369178460297),(68,131956429430928),(74,108313439240333),(76,20771337532983820851159295846537904132),(77,1216014784571498502),(81,4649056921673768730646),(88,1459221260285812740),(105,12081062043),(113,815235105438089240),(116,1605785),(118,77380661380311127124451497),(121,17181712600),(126,810732055700734004),(127,10939588632),(140,262474119626695511910847709250),(158,8892190930023281205300),(169,218259904036963),(170,4169401060404647632913),(171,224307217989731),(172,213861857525859),(173,216060880781411),(177,1335409),(184,10773348923201055662084),(185,88255274414892394825711620),(192,810742502202318980),(193,1026919682631073957),(194,15369699461),(195,1026919682362613892),(196,16980386008),(202,32040076422541273222185026),(206,10847144907794660253702),(207,9298172442926566744188),(211,95668787273862),(213,80273342496881),(214,999908531435126919),(219,1108009218089877654),(220,9999654948),(221,20856405592774857411592198),(222,851250156950921317),(224,563012082606710829),(225,125909048344773),(228,16712081640),(229,1049453073729200270),(232,172882219972604732199567167909739197169730),(237,1806001728584532012),(241,262474118076930293647676858374),(243,1040457421829644435),(244,572024229798355023),(245,8523726907),(246,126457663250575),(247,102266259734690),(256,127008694272207),(257,9445872480911237595281),(258,9445872513350387933352),(262,1067456477390913684),(270,3355828239),(275,1148555905367113890),(278,29140346839060),(288,5192920853160968421677525428994210),(290,14647012061239526465542),(293,1085481871150817420),(294,1639378441399312433),(299,8892168410377152118929),(312,102266662445202),(316,3726683693039764267029),(322,1085480221883375756),(323,77380587593332631518183569),(342,53881573187643),(345,563017579627978772),(346,9372081031805647863963),(347,1139515171880190099),(351,1148553161084747938),(353,103915996954786),(354,12685000866),(355,562979093835259945),(356,1153060609002422434),(360,1148557008569884834),(363,17181941941),(368,684616420914790424),(372,140200551743650),(374,1148517422460141730),(381,15101100185),(383,80273342496835),(385,69826572509251),(387,16980517069),(388,887298196832829572),(389,896305396087570564),(390,124804368744580),(394,1459208065542299652),(395,1459221259950268420),(399,125358017388676),(403,1468229558850879559),(404,1468216364308684806),(405,1468229558850871302),(408,9076838540037728886919),(410,126457663250566),(411,40134322102279),(412,9076838537839309504644),(419,16980582628),(424,15053020595190753755202),(426,132506252411025),(428,108314513014917),(429,932334193106534532),(430,118779396986059571631013892),(431,67627347927078),(432,986377388634980484),(433,2040004),(434,119860593524899),(436,2040033),(437,51132458672198),(440,17613609726801040847736056702350442500),(446,1153060606586691772),(448,131957302001805),(457,1035947775090065607),(458,7637807827212045525128),(460,932341889620869256),(461,135254427426966),(479,283753167957860360),(480,1153054010859258063),(481,9371959419221404950654),(483,1153054010859258061),(484,680083678659084313),(486,563003284903239712),(490,1071984270166769830),(491,463910898357043207),(493,213861052080146),(501,74357128620996526401126425),(504,11342733336),(513,572019281996062765),(516,1085495069049135311),(520,441403896880578610),(521,32040076413527476763377691),(523,140204243296418),(530,32040076413534073967444034),(532,37480611536681379444654146),(538,1121531563320582360),(540,16779059419),(544,14905541226988338266156),(545,17114603736),(569,140203907317905),(571,15436906723),(579,136905372786904),(581,12080578612),(582,9445872504553489522904),(597,508966136889843753),(601,55528894308372),(603,463926291520200745),(606,135254628827286),(608,1085495618804056136),(610,55531914371117),(613,508967238280945737),(616,1843408),(619,4575269945379467411500),(624,508950742586228783),(625,108097937136992260),(626,56631426015279),(627,508950742452011053),(631,122060489080974),(634,927853685505220660),(636,68726255132717),(637,13429734148748914294828),(638,8892371100950639263949),(639,307042076661112988414421516332),(644,328780366661976081),(648,8449626711987856973988),(650,1135039063399170220),(654,2292179711394285029385142635282476),(655,62129319985199),(661,13503521126143398363182),(662,311994441502579288907440308268),(666,9445881516150320914622),(671,1144046262788341934),(673,1144045712428351662),(677,68726725271643),(678,508960090515800137),(684,9408947495606993428642),(687,17614096554156082120614521895129235460),(688,563017031214809165),(689,3320787768321882767364),(693,9445818460806795624559),(696,110621398472192531379150926),(709,1010193228196248572405989523504),(711,734156016010969188),(716,20771337619641134942900394858547036164),(732,1144052860663316666),(735,2089185),(742,62129789599789),(743,572025878461669447),(744,105010273099817),(755,262473513614020486333089488900),(756,9445881522749001294014),(758,1153061708313116862),(759,17181909224),(766,16980517093),(775,1751936540138848260),(776,122058542596243),(777,1769950938648330244),(778,1787965337157812228),(779,328801260268757017),(780,1751958533056086060),(781,1823994134176776196),(782,1842008532686258180),(783,16948995716527066676862577939511820292),(785,3252489),(787,3318029),(789,3318031),(790,1765480327390117934),(791,3252501),(793,3318037),(796,3318043),(799,3318049),(801,3219749),(802,3252517),(803,2662693),(804,360328104578850837),(806,3252519),(807,3285287),(809,3350823),(810,1769972931565568044),(811,2028404386586195586886435954900998),(812,1783483730447679532),(813,14499618272979467206722),(814,1819512527466643500),(815,1842030525603495980),(819,3285297),(821,139648111247486),(825,1842040421409570860),(826,22542538678277),(827,4649056922774018572332),(828,9335115454171709292638),(830,3219781),(831,3252549),(834,3187015),(836,3252551),(837,3318087),(838,68726724976693),(839,32039855007562595975053330),(840,14942340130748496445506),(841,14610298737421724516418),(842,222657145102354),(843,218259098591250),(844,219908366032914),(845,20771378196846996932004104412875571244),(847,224306412544018),(849,277331515939669825596911108140),(850,508967235126427693),(851,572024230469533775),(853,2150158270771006118243477641109550),(856,80273342496875),(857,3187055),(858,3285359),(859,756685010740740136),(860,1026900988382969956),(866,1134987379439861884),(869,1143994578694602878),(870,1080944183911415920),(872,1035908187637710950),(873,684627416702812184),(874,1008886589873487968),(875,810728206269186100),(877,486444288650321940),(880,80273342496840),(886,4501505510174120886311),(895,67),(902,16107004001),(907,1153060608935755924),(909,477438192128532521),(911,56631627259945),(913,887268506998317097),(914,262470492037476336092465086468),(916,454892702778163205),(919,16711712916),(920,4094124070),(922,60480052248614),(923,9372081031805647880347),(925,328789163828871193),(926,6912614447),(931,463926290513526825),(935,454900949786730537),(940,463910896545333273),(946,1117012568181407864),(952,7181320242),(958,8855473082259450224692),(960,508929300297359377),(961,136904634515662),(962,4612194980714644938793),(963,436891499951816712),(964,62129655373895),(965,563009333827960868),(966,508960089106317320),(968,508960090381459488),(970,1116972980930379896),(972,2150190453584585897409895756611588),(974,436871705521192977),(979,490917101146767368),(987,2576128482901506729126833940480006),(994,7305658333200229924999),(1000,69825297096763),(1006,3726683708984293662752),(1008,1116994974048518160),(1019,69827377741886),(1020,95118830026900),(1021,614090803484090946724127121425),(1022,56629546762262),(1024,572025879736934462),(1025,328780366661992465),(1027,4161183766),(1028,140754603188460),(1029,2089113),(1030,141303955292256),(1032,12819202210),(1033,60480052568134),(1034,68723436593188),(1035,141295700902008),(1036,38085074455495893286748226),(1037,8053391384),(1038,140202833854680),(1039,1153061709118619870),(1041,1080943082923106385),(1042,3557064724),(1043,5192925804921273132636621099106478),(1044,262470492037476332793191841836),(1045,4026966036),(1046,140202631938190),(1047,454903698095767557),(1048,102266460979345),(1049,122060489080982),(1050,8006774240481503223942),(1051,8412399913481976782872),(1052,69825498669118),(1054,137453853434003),(1055,14966308936),(1056,69827377725500),(1057,454896551270432809),(1058,1108009767845454002),(1059,563000534983155732),(1060,508960090515644448),(1061,2271904730338006202848682145497134),(1063,4161183782),(1064,9445881522749001547998),(1065,122058542530583),(1067,68723436593172),(1070,563012082606932016),(1071,4026966052),(1072,22542136057863),(1073,16779034843),(1074,936861432166858888),(1075,53332421533776),(1076,508960090381426720),(1077,314470321470415540720478142508),(1078,1010196854899879905402200621122),(1079,7342313101425507639321),(1080,360328107062009881),(1081,3557081110),(1083,83015275585544),(1084,508960090515251217),(1085,563017029805252677),(1086,62127776063527),(1088,12617998476),(1090,508960089106333764),(1091,906210194089666827543739220009),(1092,1843396),(1093,2089179),(1094,8707709976289488437393),(1095,79172421296209),(1096,756683907134595081),(1097,69827377856572),(1099,238708374114467845),(1100,1769493),(1101,1044961022799282309),(1102,328785314934104086),(1104,1540243),(1106,8892267487367984693388),(1107,436900845800652817),(1108,125908578107525),(1109,328785314934104084),(1110,1605653),(1111,107756166488114),(1112,3726571094801937383449),(1113,14698381460),(1114,563017031214735452),(1115,563017031214342189),(1118,328789163828887577),(1119,972833048876195881),(1120,1044961022799282285),(1121,1787965337627713540),(1122,508946894765039624),(1123,572024230469492830),(1125,1108009218089877702),(1126,4161232934),(1127,60480052568102),(1128,792713258540826705),(1129,123314603042287727034376258),(1130,60480052314153),(1132,69827377872990),(1133,140752589619408),(1134,563017031214735420),(1135,508946894630821896),(1136,8781505959783715618961),(1137,1126004373065261234),(1138,135255031529622),(1139,12617998484),(1140,572025879736934494),(1141,32038674262801896899411984),(1142,1085495069048594558),(1143,69827377856604),(1145,9261373541367915528358),(1146,936845489248206983),(1147,572019282331623472),(1148,508966136420106257),(1152,139104395984992),(1154,69827377872958),(1155,9408947495606255190178),(1156,1130533264211607716),(1157,69826371133531),(1158,8275537589216073184804686313168962),(1159,508967237811183693),(1160,2515298598550835422096582739853378),(1162,1026940575633997972),(1163,7584178224),(1164,219908701577234),(1165,2072795),(1166,97866870849683),(1167,1482899),(1168,4160954387),(1169,2089213),(1170,999903580948406407),(1171,37480611545690227966836802),(1172,56631426072617),(1173,136354408792184),(1174,8523227183),(1176,1148557009710989502),(1178,140203907317936),(1179,122058542555271),(1180,792728651904958600),(1181,95119098388615),(1182,7584178256),(1183,127008694272147),(1184,572019282331623504),(1185,132503634845858),(1186,16912310332),(1187,572025879736918076),(1188,9445579712296412626993),(1189,15302361236),(1190,15302361269),(1191,8389484636),(1192,1867957),(1193,68726054076475),(1194,68725651243067),(1195,1148555359906676926),(1196,1139540459775164578),(1197,136349576364152),(1198,69827176046639),(1199,81915763957768),(1200,109406776270856),(1201,33853833920188962826453008),(1202,314470623812366244741155962896),(1203,53332622811168),(1204,2435204416456364179460),(1205,981897982156111924),(1206,7181475876),(1207,17614096554156082120596519043035627536),(1208,3288719382),(1209,27491079413798),(1210,2435204417556077133828),(1211,4501496501875354517541),(1212,56631425687559),(1213,59380540940324),(1214,463924644199129120),(1215,486445391383273513),(1216,59380540940356),(1217,981897982156013608),(1219,17614360195764927892965315670062546948),(1220,8523702366),(1221,141295700902000),(1222,136350717378613),(1224,508946894765039623),(1225,1212485),(1226,572024229395554336),(1227,508963388110798895),(1228,37782953708079925550268453),(1229,14563606552),(1230,108312969494662),(1231,436889300592959505),(1232,252559716987521837668862312452),(1233,901258132033129809413424119852),(1234,1605813),(1236,69826370846779),(1237,1085481321462112396),(1238,132506654990481),(1240,2271899778577775274351287710793772),(1241,277332120402588641210264829996),(1242,76473450268042321884119185),(1243,360328106927792153),(1244,887253111956381721),(1245,9408947493957323702462),(1246,148374577907780417635271600271236178001926),(1247,9150557950242924298360),(1248,563000534983155748),(1251,1117012568180719693),(1252,1153054008510218385),(1253,14496997523),(1254,108306794856456),(1256,792729751416569992),(1257,122408425186410819356295234),(1258,119688342092277903713206338),(1259,980486898419940577872737484862),(1260,436900846203641888),(1261,2039956),(1262,1134986279256858705),(1263,122602056712224),(1264,95669055668379),(1265,135254829613127),(1266,74357128620996525797089288),(1267,1108012516422893703),(1270,68726725247067),(1272,125908712882382),(1274,112712559526033),(1275,792713258406576263),(1277,436893149622231072),(1278,436892599463739424),(1279,563005485335814217),(1280,130307430326404),(1281,463924642991120452),(1282,463924093235306564),(1284,56628204453895),(1285,1139506374109200529),(1286,17114833059),(1287,131407076188294),(1288,436900845800595473),(1289,508967237542551600),(1290,1153060609606951141),(1291,130298906689604),(1292,855780146803818641),(1293,508960090381033489),(1294,1108011966667079814),(1295,1008926177124515936),(1296,1139506374780403860),(1298,8892375604550803300525),(1299,572025879736918108),(1300,1085497268072390820),(1301,1843348),(1302,508946894630887441),(1304,572019281995571222),(1305,16711925910),(1307,8187830325),(1309,17181942010),(1310,127008090144918),(1311,17181941996),(1312,140754603090127),(1313,131398552535110),(1315,135254830153863),(1316,122060287893639),(1317,16711925895),(1318,72846340682231216505757705),(1319,135255434182791),(1320,9335137996365948010660),(1321,4685981958111477964848),(1322,1139543212782297220),(1323,1108007568016588935),(1324,1769625),(1325,153),(1326,10847144917140509089798),(1327,999912929481638023),(1328,138003609223303),(1329,1843381),(1330,14497226957),(1331,2039961),(1332,936861434247258248),(1333,1085480221950484616),(1335,563017029805056045),(1336,15053110685878018891834),(1337,563000534513369133),(1338,69825901010991),(1339,454892702778335252),(1342,454892702644117512),(1343,436900846270357521),(1344,837764099563708551),(1345,17614360195764928003663795611616092181),(1346,490936345016475718),(1347,1004372544080191591),(1348,1843281),(1349,131399223705680),(1350,123709957914774),(1351,279807395833728110513388732462),(1352,633902075796053850299794063534),(1353,9076843046387410657455),(1354,125357547167876),(1355,572024230469156911),(1357,56629010014249),(1358,490925348289396781),(1359,262463237744553761984097738756),(1360,56628070391816),(1361,7181320245),(1362,56628405936150),(1363,74357830281905344559308966),(1364,309519165997544756919495245870),(1365,9224480046620406612114),(1366,1153060608197116066),(1368,2292164849161604518157858751168516),(1369,222657547345936),(1370,328776518169952263),(1371,1044962114592628775),(1372,4649056922774018555943),(1374,14698053772),(1376,2150190453584585906418744278794244),(1377,837766848812695697),(1378,4575269945379467411493),(1379,4575269946479180365861),(1380,436889300727111688),(1381,633902378470293669817414828194),(1382,137453853434043),(1383,139104060399804),(1384,1843333),(1385,238718270792957957),(1386,140752589643992),(1387,1769619),(1389,16980517026),(1390,12617654405),(1391,999912929481638033),(1393,62127776047141),(1394,5152341178370925285346085134778534),(1395,6494015102006911402117),(1396,328791912003870725),(1398,125358352932996),(1399,3726683684792017559557),(1400,17181941979),(1401,810729855536627764),(1402,125908712800453),(1403,65894058146399393546289284),(1404,108099036849946628),(1405,69822545518633),(1406,936828446482432135),(1408,1139543212379906212),(1409,76473450461723493535613024),(1410,55529364168745),(1411,10939998260),(1412,1116971880478351369),(1413,9224480046621077749940),(1414,33853833920188962692194320),(1416,9445872433076642422825),(1417,139104932700357),(1418,572019281996005417),(1419,1067435032081506345),(1420,906210496653181138927253831743),(1421,15089733919008555704326),(1422,1044961022799651021),(1424,508967238280781841),(1426,4685981960860659458085),(1427,328801257114370053),(1429,8523595835),(1430,135255031529670),(1431,7181492262),(1434,60480052568111),(1435,135802438254779),(1436,83014805782536),(1438,3726571094802340061209),(1440,572019281593229374),(1441,631424986976076867163420983486),(1442,20771479616315401206964439781539463174),(1443,17593863946245),(1447,1139543212245418147),(1448,129757943210147),(1449,2150170653798176453410861072367660),(1450,1148539964663251094),(1451,60480052338695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2632530,get4 s2632530 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2632530 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f40f389e706c1 0x164c38e831d15ea 0x2c37e80e90802 0x1a603484bb0812) (w 0x1852067c1030dad 0x279407ec07300d6 0x16341ff83f28257 0x79e4bc8a0883bf)) (q (w 0xc4e223844d12d5 0xb462c882d10bd1 0xd5e2f985911595 0x1022168c5f305a1) (w 0x2c642f143858976 0x177c1c6833e8743 0xcaa1eec4310752 0xcae19f8345008a))) (q (q (w 0xfa621883a908b9 0x102620a80c90d1d 0x159c2b685f90a85 0x1e449b86de882b) (w 0x25d4490811505b6 0x10b401e876312d2 0x52c09e8144883b 0x1e407a86df013a)) (q (w 0x1b7a09ec1170222 0xd044cf83210f8a 0x2d1c039802901ea 0x4f6216813d083a) (w 0x118436f83a711e9 0x96c3b3813d1422 0x4f6040829f0dfa 0xf43b181bb133d)))) (q (q (q (w 0x1b7c20ec76700f2 0x4f614f86fd027a 0x147c48781eb1051 0x100e28d84710806) (w 0xe5c5a18231044d 0xdec04783cf05d2 0xfea113c0bf0172 0x204113805900ae)) (q (w 0x10b420e86df04b2 0x164438e87671092 0x1dcc14f86fd08a6 0xbac4924057827a) (w 0x53436f844f020a 0x89e1998a3c827b 0x2041198aa10e95 0x27457e80bd00c6))) (q (q (w 0xf7c36f837f06ee 0xfd421683131422 0x180c1644231820a 0xdee4ef83f68593) (w 0x2bca225c42d11d1 0x334185445d81de 0x3360ef8a4b1466 0x33a0efc105044d)) (q (w 0x4a448e40cf820a 0x11ae0fc84888253 0x2bf225cc4e50bc1 0x89c3b6823100aa) (w 0xf8452d86fd08ba 0xddc1bf899f0dbe 0x1da43b383df061e 0x1342118ca5b0dfa))))) (q (q (q (q (w 0x8c6118888906ee 0x11721e3c60b078d 0x8c61f08231020a 0xcbc283c86312d5) (w 0xc4c08283f514c2 0x8c611883e108ba 0x24ec03089e10289 0x52a030c105013a)) (q (w 0x20d4162809f05ce 0x1174118871d07ca 0x96409d80b88a27 0x144c067808d0266) (w 0x18638e806108ba 0xd14031899f0dbe 0x26dc3a5833f0642 0x296c37e83fd0ed2))) (q (q (w 0xea28bc2310ece 0x264c28b417582ea 0xcbc27a81448a3f 0x11740308105013a) (w 0x18c03c86df0a3e 0x147e52d86fd0ece 0x24ec0478ae70dad 0x5140a5811f1022)) (q (w 0x15ec431896b0142 0xc8436f83fb04b2 0x44c1a1814d01ea 0x1d9c38e851f022e) (w 0xff43b48a5b0dfa 0x233432c451f8462 0x1cf40a588c305b6 0x2a84050802b03e6)))) (q (q (q (w 0x1db44b581930eb2 0xfec2bd859310c6 0x44c19086df01ea 0x1d2c03e88710f3a) (w 0x1dbc3b185170a3e 0x1da43b38a5b0dfa 0x26aa28bc23107fa 0x4844a18811011e)) (q (w 0x2841f781450296 0x23403180ba8a3f 0x2ee07a80cf0226 0xb412bc24b04ad) (w 0x48419786d7011a 0x2ec0a283fb023e 0x1bf438e80a10a3e 0x512294c23114b6))) (q (q (w 0x23c55e40bb8176 0x27404f845d03de 0x48c43185b70176 0x1bf438e852912d6) (w 0xedc3b983a714b6 0x1da428b83b90dbe 0x2ee118876707fa 0x23455e839912d5)) (q (w 0x33c04180d704b2 0x53440145178176 0x1b7c28b82a48a53 0x296c37e80f50a52) (w 0xffc1fe87690ece 0x28427a45178462 0x4e227ac14b028e 0x13d4408808f059e)))))) (q (q (q (q (q (w 0x14a436f853d8e3a 0x1da406b85170ece 0x296c37e823107fa 0x1340dd45418176) (w 0x156e1dc899f0686 0x13d41d482db13ad 0x13406f83430c5e 0x42c3b787630002)) (q (w 0x147c283404d818a 0xc843b983fb0af6 0x1340dd83410f1a 0x4243c3855b0dbe) (w 0x2ec28b85410216 0x296c37e871d0ec6 0x8c41fe87690ece 0x2ee18d83e4809b))) (q (q (w 0x37e099811f0dae 0xd0c3b9838d1551 0x10841e58b2b11b2 0x171405e845708b6) (w 0x84404f85a11082 0xb4c16288310eee 0x4cc09c81210572 0x24438e8763022a)) (q (w 0x1b5c0ba81ee8377 0x2e41bb809d013e 0x4cc0908ac30182 0x5d606180910e3a) (w 0xdde52d81170df9 0x37e22e809101bd 0x20c21c6c04d0666 0x15405c81450242)))) (q (q (q (w 0xfb41c6833500b2 0x2441a982310e3a 0x100c488438d809a 0x1df41db88011682) (w 0x1db43b787630ee6 0x95c05e44039072 0x48416d84030796 0x41404e81450296)) (q (w 0x95e04883670e3a 0x18c03e80610e95 0x117428980f50376 0x1d9c52d86fd04ae) (w 0x13411883fd0ed2 0x41406f4061871a 0xe34030859307f6 0x264c4cf404d809a))) (q (q (w 0x53403c837701ae 0x296c37e804d0dbe 0x8c41fe87690ece 0xcf44af83e4809b) (w 0x92c1624061861e 0x1c7422e80910272 0x6ee04e80bc81bf 0x2441e5825f01be)) (q (w 0x1174162813481bf 0x1c7404e809f027e 0x20c41628880827f 0x2041524247848e) (w 0x4fc05c813908ba 0x1db209fc71d048e 0x2374474876b00d2 0xae416987770b42))))) (q (q (q (q (w 0x24406f8773027e 0x10b450886df0626 0x1dd43b38769009a 0x1bf411883ff07fa) (w 0xbc1f2404d94b6 0x47c04f86d70172 0x1c7409c8133058a 0x16fc3bc402f88ba)) (q (w 0x91c0174069809a 0x1343bc813d0e3a 0x296c37e80690ed2 0x234067853c805f) (w 0x1174227802f0122 0x1bf40348769027a 0x1b7c026877914b6 0x1bf40348769029a))) (q (q (w 0x2a2c2f8402f94b6 0x1dcc1db84eb05d6 0x4ac34940b98bf2 0x30c41e896b0706) (w 0x296c37e876f0ec6 0x1d9c02687790b22 0x20641c1896a819f 0x1dbc3b1888b1092)) (q (w 0xc741f240df8ef2 0x4ac05c876a8257 0x1dcc1db80cf0dae 0xbc2c8881f0bf2) (w 0x1343bc89230eee 0x11743b380690ed2 0x33e02680de8173 0x33c3b985f90a69)))) (q (q (q (w 0x1a43b4802f05d6 0x1de42d9896b0ece 0x1d2a05cc0b9009a 0x3d402d8057113a) (w 0x296c37e804d0ef2 0xe9c41880be80b7 0x107409389e50dbe 0x1d2c2d9841f00fa)) (q (w 0xcbc02a805712d6 0x16c1fd805f00b2 0xbc2c8871d0172 0x1343bc8a5b0dfa) (w 0x2e63b380690ed2 0x279436f83a710c9 0x15c3a5807d083a 0xfec02f805900aa))) (q (q (w 0x296c37e859100b6 0x185a02bc04d0ef2 0x1bf4017887100c2 0x142c076405994b6) (w 0x25ba02dc5f9120e 0x1e410c84f9071e 0x21241a185550a9e 0x16c3b983b709d6)) (q (w 0x1dbc3b180590e96 0x1343bc85910e3a 0x1dac0348769005e 0x122c52d86fd0016) (w 0xd4c3b38321066a 0x25a40ba86de8017 0x2d1c29480630e96 0xcdc0888115113a))))))) (q (q (q (q (q (q (w 0xfec37e80f50ec6 0x2e402b845d0016 0xbc2c88a5b0ece 0x1343bc89230eee) (w 0x108422780690ed2 0x1da449187770846 0x2e026877900d2 0xffc01b80cd13b5)) (q (w 0x1660828a5680af 0xd7202dc99b07c1 0x84412405f81b6 0x109a030c89701b6) (w 0xa2205cc42b0692 0x6ac36640cd81ce 0x37e0b1873e819f 0x124a073c17d0a21))) (q (q (w 0x297414a40ed95ea 0x290c2f841278526 0x2a1209ec59f0ade 0x4fe1b588ef06da) (w 0x5220bac22311b1 0x58c2c742318242 0x92e47680de82c7 0x290206fcb4f01bd)) (q (w 0x9bc09442578bf2 0x38e07580e28253 0x2d52075c2e3056d 0x164c19c42a588a2) (w 0xc4e26d89b2856f 0x33a19cc1a90ff5 0x48c08f833d801e 0x1dc408c857886bb)))) (q (q (q (w 0x224c0fe885e8233 0x10342e3436b857a 0x25cc0d743778b46 0xaac1548292835f) (w 0xe3630085d48557 0x52c1d2822f0a7d 0x173a117c105065e 0xe1c46c44038716)) (q (w 0x2c41a043878712 0x112441940b18686 0x107e0c988bc883b 0x109e131889914ed) (w 0x29c2215c14d0de5 0x25c05a4449855e 0x164438e82be812f 0x21a43b9804d0ef2))) (q (q (w 0xbc0268779089e 0x1da2005c7670016 0xf9a005c00b00d2 0x15dc494402f8636) (w 0x1a607e8114809b 0x236205ac08f1149 0x13cc255445d93a6 0x12ae056823c8917)) (q (w 0x2ad227ac42f1551 0x7dc475450781f2 0x7b2285c54f0aa6 0x6340d741ed873e) (w 0xa6e14d800a835f 0x2a161c2c30015 0xdbc43d42cd859a 0x99c16e82b0873f))))) (q (q (q (q (w 0xa439245118b52 0x11d425d8a248a27 0x147e29988e08a2f 0xabc2ed865f0891) (w 0xb1412389d0855f 0x4bc50c82c48893 0x14ce17382c4825f 0x20c412988110461)) (q (w 0x40608082268463 0x258a113c29d0015 0x394067407780ee 0x1da29ac0ef04a7) (w 0x13640fb8afb0e62 0x25fc3a38b050362 0x2a4203bc19302d6 0xbcc40882e70a0a))) (q (q (w 0x14f626385ee83ef 0x181c3d180770f42 0x14fe3a882270f52 0x722120c2f70481) (w 0x1ea429f85950982 0x1c9c41f82be85ef 0xbdc3d785890f5e 0xa8c38182a10f52)) (q (w 0x209408581b0857f 0xb7407b80f90f6e 0xbde0c9884f154a 0x149c0cc873d0449) (w 0x230a260c2df043a 0x24b4112453f80c2 0x156e15d89548a83 0xa4c155821b1589)))) (q (q (q (w 0x1c8c1f34567852a 0x23cc2f843e78b82 0xa5410d8ac08b13 0x50a2c7c263100e) (w 0x236a1d1c1470746 0xb4c4e445ab8c16 0x16f60fe82828b67 0x239a2e7c2bd1126)) (q (w 0x9261248943058a 0x14522f4c9670851 0x82c10645158632 0x52a105c7f9092a) (w 0x36c2af420d80ba 0x9fc06c86568abf 0x2b7445081aa8be3 0x1b6c06b83e68c03))) (q (q (w 0x1e141f3c16b0f16 0xf241bd460589d6 0x18964a8800a8793 0xf56298832d07a9) (w 0x3a066c26d0199 0x3bc0d5426d805e 0x1a6a298c9db15ae 0x3c40054629916e)) (q (w 0x212c20c82b081e3 0x262189c38f0626 0x26613e86ff057a 0x52220cc92708c1) (w 0xbb20a4c09f05de 0x4c60a48131011e 0xbb600c80150679 0xd74099808d07a5)))))) (q (q (q (q (q (w 0x275459542ef8012 0x98c04c8294867b 0xd761ff80368133 0xffc1f081df04a5) (w 0x94e1ff848706ba 0x17121aec2df152d 0xfda1e9c2bd153a 0x108c0e844878206)) (q (w 0x168423881e9144e 0x111c56641d18a36 0x113c12b87828c5f 0xb2c005425784a6) (w 0x1d54303853c8ccb 0x1a061a3875e8a7b 0x8143aa469b88f2 0x816303875f0d36))) (q (q (w 0x41408180370d6d 0xee40a6837b0d37 0x1a6c0a1437b8dba 0x165c39b837b013e) (w 0xbc416285ef0b36 0xafc2dd86070e32 0x14f423c84770a8a 0x165440d829d04a6)) (q (w 0xbc610282570ea6 0x50638c814100ad 0x5044e485290db9 0x151415f860701ea) (w 0xbc43a985951036 0xee40a680968283 0x48436e88910286 0x8cc4a1825f05e6)))) (q (q (q (w 0x16e455540978e32 0xffc51984470022 0x25c17e82e30b1a 0x206c14e82f10282) (w 0x151415f86070b2a 0x8143a982570b76 0x94c29e847908ee 0xf1c1e089828023)) (q (w 0x44303840715aa 0x13ac27880228023 0x9ac17188e2812f 0x21a43a841418596) (w 0x441b487530eb6 0x95e06b89da840b 0x1472165c26304fe 0x1d342e082bd0576))) (q (q (w 0x108c21082530eae 0x8143a882cb076e 0x443ad83690ea6 0x2f2102c29d0016) (w 0xbf4162809f14ca 0x15a05ec091048e 0x1c6405e898308a2 0x222c17583ff0bee)) (q (w 0x206c102814d0dba 0x2f61b487530b2a 0x1d5c38c8a8700ad 0x2f43b085a104a6) (w 0x1a0405ec0110eb6 0xa7657a8362840b 0xa741cd81050a61 0x16343ad859d091a))))) (q (q (q (q (w 0x2f43af85ff040a 0x29a2008c01107fe 0x40c30840bd84be 0xe8a102c2eb089e) (w 0x25c4270429d823e 0x1cc06d81128597 0x196c36383a085c7 0x2452178c3a908aa)) (q (w 0xf94095831b157a 0x298c00542f3811a 0xe8e226898286f7 0x17c21e0c42108bd) (w 0x22dc15d8265128e 0x7f447b43c78b42 0xb5616a800a880f 0x2a138c27304e1))) (q (q (w 0xa6400542898512 0x9ae135800a8533 0x2a0bcc1790015 0x5fc005417d82fa) (w 0x606139818082ff 0x60a0c3c273030d 0x9cc069418384e6 0x114648f800a81a7)) (q (w 0x2a246c9a50015 0xb5c00544e19396 0x9ce1398b0a85af 0x2a298c94d0015) (w 0x38c00540e781ce 0x336066800a81c7 0x2a28bc5170015 0x50400541318262)))) (q (q (q (w 0x1fdc1c781948017 0xd0a0a0c5a10bc2 0x44a29ec3870806 0x165419c45979186) (w 0x16544c6459b8a8a 0x2a7a308c1a90b73 0x1a06131829515f6 0x261a34dc2dd0f6d)) (q (w 0x1a6c16e828101b6 0x64c131884f15f6 0x2b4a34ec0f901ee 0xb7434046a181b6) (w 0x5a60b48167109e 0x1aaa340c1eb130d 0x15442a582a912ba 0x236448288930d4e))) (q (q (w 0x161a355c5a10ac2 0x27c22dac5b504d6 0x16441fd46ad87fa 0x4c40a482c28d77) (w 0x13602682908263 0x22220a4c0051209 0xb0e1c68ad114aa 0x24e2026c1930099)) (q (w 0x7860f086f10fc2 0x2a921c6c1670f4d 0x88c42746cd81ea 0x13ac2f3421f843e) (w 0x171c53985c90b4a 0x1b5e2b985c48447 0x1c4a36dc235132d 0x694553442b8856)))))))) (q (q (q (q (q (q (q (w 0x15f62be89ba834b 0x1b762d088c70fa9 0xa2236fc0450c39 0x41c2dc46f782fa) (w 0x274c0ba88388b73 0x1af436089b10c32 0x5d62e084fb07d2 0xe8a35ec21f0bc1)) (q (w 0x15dc13c43a3888e 0x16e452d86fa84f3 0x15fc37b88108b73 0xcbc05383fb0296) (w 0x2bd435b83a3020a 0x1234298803306fe 0x199422888b30272 0xcbe2dc871901e2))) (q (q (w 0x28441d1c42d13c9 0xcbc008875c8a63 0xcbe343832a8023 0x84e4ae821306bd) (w 0x65e16f8197109d 0x16e6427804b100d 0x1a4a197c65b065d 0x285c2e9465b87ba)) (q (w 0x11aa343c59f0ade 0xa7c008446b83fe 0x6261fe8188853f 0x268235bc50d05d9) (w 0xb7c35e46fb8b72 0xbce07782f28d7b 0xd1419f801f0dbd 0x3dc07c860e8dbf)))) (q (q (q (w 0xb7c1b584408c1f 0x5e60bc80108883 0x208a37ec0ff0e65 0x13ac3d84701911e) (w 0x1c6611d859b11f2 0x287a38ec2a91351 0x83a390c44d088e 0xba417e425584aa)) (q (w 0x13c44a042e98bf2 0x16e40138af88bf3 0x13dc1cf89808e47 0x1c9e190804c8e4b) (w 0x1cb621b843b06c9 0x16aa399c4b70c49 0x199414445ab87fa 0xe9c03c83448e6f))) (q (q (w 0x182c1aa84650036 0xc24187872d07fa 0xd5618c80cf0dc2 0x12c423685571451) (w 0x1bf4202860b0b26 0xc3406783550df2 0xd56184815f133a 0xc3c4db83a70b55)) (q (w 0x12ec37e84c90022 0x1b84067830906aa 0xd5457684d086ab 0x101612d80ce86ab) (w 0xc7c5768353104d 0x13a40f280cf080a 0xc3c18486d11302 0x1d1406786030d72))))) (q (q (q (q (w 0x1b4439980110612 0x1d1450686b9061e 0x1d3c00844058612 0xa1c15c82cd0986) (w 0xc3c301825f06fa 0x1b8418f899f0036 0x1ae418780cf080a 0xc243a283550daa)) (q (w 0x44526834086fb 0x267c190801b0c2e 0xc3c18680cf096a 0x1b54184815f133a) (w 0x7fc4b1440586aa 0x1cec2448815167a 0x18944cf816b0e9e 0x1b8420284c30022))) (q (q (w 0x1ac40d580cf0b26 0x1b541be86b9061e 0x73405e437d86aa 0xddc1e041cd819e) (w 0xc7c57681cc86ef 0xc3c370899f0036 0x105400883550daa 0x267c1a9801b04ba)) (q (w 0x33c370831f15da 0x13a4008830903ca 0xc3c1aa86d51302 0x1b4439986b90da2) (w 0x73635c830f06fa 0x29dc15c80d70271 0xdfc1f880111086 0x1be45838263063e)))) (q (q (q (w 0x73635c8309039a 0xd4408c80c90dbd 0x108c21082f104ee 0xf7427488ef1126) (w 0x2c1c0b18a290b42 0x11e437c80ff0dfa 0x12ec2c984048233 0x7960e686e1019e)) (q (w 0x36c07e83d70c39 0xd44349828901b2 0x224c21184210572 0x35c2d081e911de) (w 0x33c15c847284ef 0x116c4bc811486fb 0x1a4c36f861d01fa 0x280c211842106a2))) (q (q (w 0xdf42e2856f0b92 0x267c00d80d901b6 0x1b4427482770e92 0x33c0d5811903ca) (w 0xd5436a81cd0dc2 0xbfc187899d02c2 0x58439b83090d62 0x9de4ce830901ae)) (q (w 0xc240b0899d0e6d 0x168c53789a282c3 0x187436183510842 0xebc0b080d901b6) (w 0x185c4db8323064a 0x9dc5a884c90022 0x35c08c81e50da2 0xbfc35881ab019e)))))) (q (q (q (q (q (w 0x1b54370899d061e 0xc240e6847906aa 0x13244db80108233 0x13a40ba8b5106da) (w 0xdf415d86cb11de 0x6ac0678847057a 0x6c23c82ff0d62 0x73418486e1133e)) (q (w 0x5d61aa86d5061e 0x7964db845b1155 0x18c08b845b0689 0x44264825d039e) (w 0x2674067817503ca 0x1b844cf801b02be 0x1b5418781cd0612 0xa64008417586aa))) (q (q (w 0x5d4078816083cb 0xcfc344806c82c3 0x10841788693068a 0xf7427488ef0846) (w 0x58c51480110b42 0x58407f86fd07e2 0x1ac40d580cf0232 0x11e44ce830f05fe)) (q (w 0x1b540e683090dc2 0x17f43a2406d86aa 0x73418480cf00da 0x3fe217842880db) (w 0xb6c2f083c50ad5 0x246c4e4859f06ca 0x21414382d31476 0x96c0e781070c06)))) (q (q (q (w 0x33c1f8815d02be 0x25f407f8462810b 0x5341dc8a110fba 0x2840e540ff88e2) (w 0x28fc2d7855d06ca 0x6c30183071476 0x130c36886e101fe 0x1ac406783f1010a)) (q (w 0x1b406f86b905fe 0x21636281890daa 0xb5c51f8b1707c9 0x180c03680df0d72) (w 0x1b140428011019e 0x2144918748810b 0x33c56d80858d8a 0x5c04240df8d8a))) (q (q (w 0x3fe14d82e0810b 0x18ba075c26f01d5 0x113452441198b6e 0x58621f872082bf) (w 0x9b20b1c4df055d 0xd4c27e417581de 0x2f61e580bc8397 0x26d20e6c5ad06ad)) (q (w 0x136c296426d85b2 0x9de26c86a284df 0x2cd2143c06d0919 0xc1420442998a4e) (w 0xb8626c89b0855f 0x4ba178c3010a25 0x864109412f8a66 0x29e053822e8427))))) (q (q (q (q (w 0x22fa117c2f90481 0x1334008424187ce 0x93e12780108603 0x42128c2510021) (w 0x96400842438486 0x96e12d801084b3 0x42182c4c90021 0x130c0084307897e)) (q (w 0xa8615080108613 0x4212ec25d0021 0x20400840838106 0x71e0e380108103) (w 0x420d0c1a10021 0x5dc00841a38346 0x5ee0bd801082ef 0x420dfc1bf0021))) (q (q (w 0x73c00841c5838a 0x69e0d481a68023 0x61a0c0c1a90301 0x6a40c141878352) (w 0x21e0d480868307 0x134a0e7c1a909a9 0x6a426743538352 0x6a60d4898c86ab)) (q (w 0xce2189c4db0625 0xe3444943398a8a 0x113c35d4357857a 0x1a7407486d286cb) (w 0xb1c07a83650d96 0x1b417f86b110e6 0x98c0c980df0616 0x33c18284bb0da2)))) (q (q (q (w 0x60424640e9850e 0xc3407684970412 0x3a41ad836100da 0xd6e0bc849681db) (w 0x125c0b281b907c9 0x3a4186806d06b6 0x8240c040e981da 0x12e2076c493092e)) (q (w 0xf644c341818a4e 0xaec13a814f0af2 0x1a44210884108be 0x16840c0863f13a6) (w 0x6e618284968303 0xe82104c8ad0505 0x1b541f4827593a6 0x197432f86cf05f6))) (q (q (w 0x205438f85c109ee 0xdac0d788bf0482 0x5ac40586cb0b42 0x1b40d586b105fe) (w 0x1004131829f01be 0x3b425d86fc835f 0x33c0d786b901d2 0xa7c083830d00da)) (q (w 0x15cc45741af8dc2 0x59424c84e90b8a 0x6bc14d42098412 0x90626380ec835f) (w 0x14bc125830b095d 0x92e365830d019e 0x72606783010391 0x1ae40b587590dc1))))))) (q (q (q (q (q (q (w 0x94c36881c90482 0x1b4c186806d019e 0x12c2cc41c9835e 0x22c459e8a7d102a) (w 0x1b42120c07d02d6 0x9ec25d81b10f32 0x82407682bd0576 0x227406c82410d72)) (q (w 0x1ac417f807d1156 0x1c4186806d019e 0x1b840d786d301be 0xbfc46186928413) (w 0xbee0d786d30d62 0xbec1d489fb0685 0x4543c3827b06ee 0x1b4c06f86e1022e))) (q (q (w 0x22b2185c16f035e 0xae449a435b80da 0xacc21885c50d96 0x27f423184610902) (w 0x33c104825b0752 0x1b4a159c0df0dc2 0x1b2a1b0c1af01ee 0x3f44ea837d926a)) (q (w 0x1b4c35882ff06c2 0xd86067825b035e 0xd8422f842105f5 0x1b4c06f81110572) (w 0xddc17d4361835e 0xd6c08882b306c2 0x1b4c06f86e10412 0xace185816f035e)))) (q (q (q (w 0xa0c2bb85c10909 0x118c456830b8502 0x1b841e682b300da 0xbec08a435b81be) (w 0xbee06d80d901fa 0xbfc210830b0d26 0x1b4c1e682b30d62 0xd6c1d480df035e)) (q (w 0x10bc1be430b8dc2 0xbec3694377819e 0x1ac417f8693035e 0x45c417836085f7) (w 0x270415c837705f6 0xd6c1d4830b08be 0x1b4c06f83cd0566 0x33c104825b035e))) (q (q (w 0x57407442b38dc2 0x82415986b90372 0x826186806d019e 0x3a40ae81a90371) (w 0xc3403680cf0d72 0x2c32074c1af0392 0x5760da81b109f2 0x20540ae807d0dc1)) (q (w 0x37c0d586b102d6 0x6bc3698209029a 0x7a40c041b581d2 0x16840f1872508e2) (w 0x2ae402182bb0cba 0x201c439882b0436 0x53435882ff021a 0x37c412816d02de))))) (q (q (q (q (w 0x6bc3698209036a 0x1104482418181d2 0x196449a821f0d96 0x230c30d82b90576) (w 0xbfc07c80f71056 0x53400d825f0d62 0x20940b6816f019e 0x3a40c081130412)) (q (w 0x6060d786d301be 0x210428c845711b1 0xc242c9824b0962 0x7a618680cf01be) (w 0x1c2e3840f0d31 0x163c0cd85a512a6 0x5b40f486d108e2 0x36c35882ff10be))) (q (q (w 0x424439818b01b2 0x3a40da82090302 0x3a60d786d301be 0x164c1ea8af70969) (w 0x27d42c786d10612 0xae415e82bb1166 0x424439818b01d2 0x60406b80db01b2)) (q (w 0x8240a6801b036a 0xc3406786b105fe 0x6e0d786d301be 0x6c36a806d1111) (w 0x1b4078872e8037 0xa1a036c01b0f2a 0x6c0f240e98036 0xdec1db87bc8303)))) (q (q (q (w 0x6d6187848c835f 0x6be3f681af136e 0xa020f4c36f0851 0x82606d81130042) (w 0x92e12881770021 0x126a143c5051451 0x2312159c5030632 0xbee3d586f11612)) (q (w 0x5c20ddc2470375 0x205413f8247804e 0x190c32a82bb04ca 0xc2e2278a3285ff) (w 0x94c3d98aa50541 0x1eec113830b01ea 0x11d40bd889a8617 0x112c525417b860e))) (q (q (w 0x58418c8362861b 0x7fc03d896282c3 0x2c143a3897f0362 0x52a03dc19302d6) (w 0xfe20d8c3f503da 0x1b2029c05300aa 0x52c08f81211502 0xa4412435b828e)) (q (w 0x195431640298056 0x13ac0e0868d06c3 0xdde04089f686df 0x204c46c84e516a5) (w 0x1684238886b0bc2 0x1644395841686fb 0xf562c884168783 0xf5400680130109)))))) (q (q (q (q (q (w 0xf5e3668a1c810b 0x14041f3c3591401 0x35c1698a3f07ca 0xc240d08aa687d3) (w 0x111435b88088343 0x1cd21f8c2d1039a 0x9442b644018326 0x3a2128c3050a0a)) (q (w 0x3e00c8015001e 0xa1a00ac3fd01e5 0x5dc24a401982ee 0x7d427340f38a1e) (w 0x298450783f2850f 0xfce2c885eb0bda 0x1016152841d001d 0x255a204c40f0821))) (q (q (w 0x28400744118b06 0x105e0cd87fc882b 0x1076175844f07e5 0x2092037c06f11bd) (w 0xa43c68021003e 0x108c2e0851c888b 0x14fc088444b8842 0x11bc46044658dfe)) (q (w 0x215c15e85e688db 0xf3a239c82b104a 0x3041cc820f06f2 0xedc55840c1811e) (w 0x1f121bcc6ff088a 0xccc0d18081020a 0x153c10c823c8347 0xc5c275885d0382)))) (q (q (q (w 0x19fc34486690656 0x7061db86930d22 0x7ba10cc2870ced 0xb5437b43338b6a) (w 0x1f5c20f87ac85ab 0x9ae1358844879f 0x8ec47c859b106d 0x154c0e78ab6883f)) (q (w 0xeec2cd88bd10e2 0x22320e7c5950476 0x1216166817d0a1e 0x5ca244c4230f21) (w 0x19d4307810b0c82 0xa5413383608933 0x31414a4267852e 0x98c163426984d2))) (q (q (w 0x12be2cb8658858f 0xfcc1fb80f50071 0x21dc35d40398b22 0x33a19dc3210676) (w 0x6a1f9c0810106 0x2040418133023e 0xfde12e8a6b0122 0x3c074809106ed)) (q (w 0xcec59342f385e6 0x45408b89e512ea 0x4c074433b8b22 0x1c4a006c017001a) (w 0x112a009c923053e 0x22dc456882b10ae 0x1644442813d061e 0xcd200bc3b70dfe))))) (q (q (q (q (w 0x22b2106c1ed041a 0xdbc3838473063a 0x201c00d844b8332 0x3d4082810310e6) (w 0x1114175820d06ca 0x1c3c38287090e16 0x4c2eb829f0e06 0x124c0e389088037)) (q (w 0x170c45a84e90e0e 0x5c4ab857d061e 0xc841ce8885027a 0x33a00bc2eb0b22) (w 0x40c43988070896 0x16400b836501ea 0x1c14384870b088a 0x6c14f87030e1e))) (q (q (w 0x4e2c885d70026 0x5e1fe85fb0071 0x2341cc40138026 0x4e00981e48037) (w 0x20b201cc9190dd9 0x17619a805d03da 0xbb405dc0ef0175 0x40c082888b019e)) (q (w 0x1762c8805d07f6 0x161c1fd80d104e1 0x214423b82e5073a 0x16b416885f31262) (w 0x6a068c00d0b22 0x1bcc00dc25907e6 0xa9406f80f50a52 0x1ef402c82eb040a)))) (q (q (q (w 0x17406880130b22 0x7040cd861c81bf 0x88c211842106a2 0x864239885f01b2) (w 0x201c43982cb06de 0xedc13185d70a52 0x3d4152413d888a 0x1bfc009870d027a)) (q (w 0x1ec209ec2eb0706 0x21cc10d836f0256 0x33c07a80ef100e 0x4f43da8205054a) (w 0x175c06f82eb00b2 0x1bba06fc05d0b22 0x33c07a85290036 0x8141758059054a))) (q (q (w 0x4c2c880df0f72 0x4ac3d0401380ba 0x201c439821b06de 0xa9406780f501de) (w 0x1eb410282eb00b2 0x34400987a90f4a 0x5c2c885d700ba 0x534284401383ca)) (q (w 0x213c2dc8378802f 0x12ac1a1401b9242 0xe3c3c486631092 0x153c10f826f0caa) (w 0xedc275885d0d1a 0xb6c0c5858880bb 0xfec07a880710e6 0x33e2c8853b065a))))))))) (q (q (q (q (q (q (q (q (w 0xbb410280bb0301 0x16440678a4f1116 0x106423140138026 0xf5400981e48177) (w 0x230c4394013801a 0x346077812a819f 0x37e0e982e10d19 0x4f6009880b0c21)) (q (w 0x6ba0c0c8610675 0x175c07f8625039a 0x1eb4042800d0026 0x3409e8625039a) (w 0xbac07a8404810b 0x199407889f504ce 0x107c36c870b0bae 0x1b6c0c9848b0536))) (q (q (w 0xcba07fc013076e 0x1034246830f13fa 0x1c2c244884908c6 0x13c418b419b876e) (w 0x74443832b09d6 0x19f434286b30706 0x18f431d800f0356 0x53c228888b149e)) (q (w 0x175c33280f113ea 0x164420f86d9076e 0x4c07f819b0e12 0x21438786ff0536) (w 0x1e3207fc13d0536 0x6be03e819b836a 0x1f40c041b58026 0xe5c20841818026)))) (q (q (q (w 0x7060bf802d0512 0x20c4082813b01d2 0x27d4090840505da 0x4c417584511116) (w 0x534377866501e2 0x3fc31281b50302 0x3fe006813d0dfe 0x123440c838315e9)) (q (w 0x175c23184610842 0x4ec01681aa8303 0x4842028831020a 0xe9c380813113ea) (w 0x3c4228888b0302 0x3417584890cca 0x11d407383328303 0x7b404f8af5001e))) (q (q (w 0x16441fd814b054a 0x1e940c040e7801a 0x6aa0c0c6250f52 0xbb408288310382) (w 0x27d407381210276 0x1144445813105d6 0x534371866501e2 0x1ea438186250302)) (q (w 0x21409e829b01fe 0x341ea800d0dfe 0x10140828600810b 0x199407889f505d6) (w 0xf043dc87190dca 0x248c3cf87bd0026 0x2072009c085027a 0xf92009c01307fa))))) (q (q (q (q (w 0x113c009408595ea 0x2094562882a8027 0x29ac20a80be81cf 0x3fe30185b2817f) (w 0x29ac05f83c5001d 0x87c2f2412184ba 0x11fc195413185be 0x15e4140868b02ae)) (q (w 0x32c06286510ca6 0x7ac28d8379033a 0x4ee43e82630b52 0xb7409ec51b0035) (w 0x177409e418183d6 0x154c496850a827b 0x204209ec181027a 0x3fc09081c504da))) (q (q (w 0x3fe00682591236 0x284a0d5c71d09ad 0xa020dac523046a 0x3a0e0c27f158e) (w 0x15942c08539163a 0x229c37841c78ada 0x40403641cd8f56 0x266c52c410181c2)) (q (w 0xc1c24a42238e22 0x9b657488c284bb 0x9be1c281cb0ec9 0x70a138c8e90e1d) (w 0x12cc3e641c3889a 0x15c0e18362854b 0x3a401a80c08597 0x4dc1bb811f07e6)))) (q (q (q (w 0x93c16c81dd1416 0x10e201ac00d011e 0xf22060c1b70af6 0x29dc38386e70772) (w 0x116c19f41378b1a 0x1ec209bc263026e 0xc8409b87b3096e 0xc0405e810507f2)) (q (w 0xafc30385ef063e 0x35c0e48053086a 0x276c01b8ad7061e 0x15142c6825306c6) (w 0x14040e3405387fe 0x3456d4137942a 0x98c0b48280836f 0x113400741698326))) (q (q (w 0xd8c2ff8b1315e2 0xe920e3c00d00ae 0x224226814b07da 0x80c00782290456) (w 0x1754173850d05fa 0x341698af1155a 0x1f4c03b87c68393 0x29dc18687ca83bb)) (q (w 0x12cc3e0420384c6 0x94c0e181dd0406 0x14d406b836300ae 0x1c4a0eec00d13b6) (w 0x94c0ee870904e2 0x15c2168053038e 0x20a2029c2a1001a 0x71e4158857057a)))))) (q (q (q (q (q (w 0x29d422b83371636 0x10c4217842306a2 0x80e11b855283bb 0x14dc162825505d1) (w 0xdfc15285590ad2 0x17bc500831f15da 0xd8c21a8607030e 0x276c06b80370b1a)) (q (w 0xb2a0c3c00d07fe 0xd542f74229801a 0x61c11482a50bee 0x61e12989db01ae) (w 0x8a619183250abd 0x14e02981870541 0xb9c17e41878352 0xb4c55682430457))) (q (q (w 0x10c40f44237801a 0x231c2388483085e 0x293c21681cc83d3 0x1f7c0f487d50346) (w 0x1f841bb41e98f26 0x14d40f4814d0de2 0x167c2bd84e90272 0x16ec1c087eb0f92)) (q (w 0x28ec2d88a3f05a6 0x3a20f4c237036e 0x10a211bc5350256 0x10bc2188059138e) (w 0x90e3c987df085a 0xd4408839505e5 0x228448d825907e6 0x1d9201ac00d05a6)))) (q (q (q (w 0x10a42c98367014e 0x10b421784310486 0x29e2eb87930fbe 0x29c0e6c14d0399) (w 0x41401a86f10112 0x22648d85bb0f76 0x3a4053c35907c9 0x228404482438a6a)) (q (w 0x1eec0f4860305a6 0x4de2d781368113 0x2220f4c02b062d 0x2260298711030e) (w 0x14c04489230fe5 0x228429981468113 0x8dc4ad8187823e 0x342c98a4f02f6))) (q (q (w 0x13ac1ae8628849f 0x7743ea824f0f92 0x10c43f585a10842 0x1eac3ef87930846) (w 0x14d404241dd885a 0x93c0d1844d088e 0x1fac43c86f10dba 0x1fac1db87aa849f)) (q (w 0x68c0de860084ab 0x1bc412787c90dba 0x1fc40ee87eb10f2 0x340818186837b) (w 0x1c440d481bc830f 0x6f602987bb0112 0x164c527817b01d1 0x44406c806883bb))))) (q (q (q (q (w 0x1eac034cae91186 0x1e4c3ef845713aa 0x1a4349424f8846 0x20c224406993b2) (w 0x9c60068add011a 0x47c450812f0265 0x13ba152c00d01ca 0x2f409088111256)) (q (w 0x3a404e808103c2 0x1bc4138895b054a 0x1f7c3d58069029a 0x93c3dd800d0f26) (w 0x1eec3f884210846 0x7862c98a4e817b 0x5a435082dd06e1 0x168453a85e3058e))) (q (q (w 0x111c0f0416984c6 0x2440dd426f84de 0x1bc2048c00d0796 0x1f520ddc091039a) (w 0x1f7c01e826f02d2 0x70c1f241698f26 0x5a403680e5030e 0x14cc28f416981a2)) (q (w 0x1bc40c58add058a 0x1f54034814d1162 0x15143c987df00ee 0x3bc12481690f92) (w 0x1f52034c7ab001a 0x1a407481e100ee 0x93c0b487c90a8a 0x21a034c4230842)))) (q (q (q (w 0xb3c0c1803b050a 0x24c18d8139058a 0x3a201dc00d01de 0x1a4495803b0376) (w 0x6f405e824f02d2 0x1eec38880890fe2 0xdfc139403b80a6 0x15fc2c185851256)) (q (w 0x4a406a81870266 0xec0728103023e 0x20540ae403b80a6 0x20641c582fa80d3) (w 0x1fac3c987df04e2 0x1dc53f86f080ef 0x1eac3f583b704e2 0xec21084230e22))) (q (q (w 0x14c3dd80890fe2 0x3a40d686ba80ef 0x113c175820512b6 0x7a406d8280810f) (w 0x1dc0434093862e 0x1de029803b0fe6 0xacc1cb808f07a1 0x5dc1288565041e)) (q (w 0xc1412d82cf0a0a 0x1fcc1ea8076817b 0x1de00680530076 0x1e0415c86010de1) (w 0x3443e4816b0f0a 0x1fc43f580870012 0x1fcc388807707aa 0x3402980890076))))))) (q (q (q (q (q (q (w 0x10dc21d86ac8013 0x26fc21c83928077 0xc645238a610b26 0x3441f088890a6a) (w 0x14842a7405387fa 0xada03bc4eb084a 0x231c3ea820102ea 0x341fe840b081a)) (q (w 0x26fc06083928113 0xd9c56882b712b6 0x1f7c229808900ee 0x119c1d385a10f26) (w 0x1fac0c487f107fa 0x119c02987c9001a 0xfea03bc43f07fa 0x48c2bd814503da))) (q (q (w 0x1dc3f940898872 0x16fc00440778012 0x14c233407780ee 0x182c00a405387fa) (w 0x1de03b8009002b 0x1da02bc00d00ad 0xa7c004c00906d2 0x26fc2e8820c80ef)) (q (w 0x266c3ea815f0386 0x29dc3e48319020e 0x384080806d04c6 0x16c01b83df01ae) (w 0x16e00481071336 0x25642c08a93001d 0x342c985d3159e 0x299c02d807680db)))) (q (q (q (w 0x21f42a040098012 0x1eaa02dc2df043a 0x1bc203bc00910d2 0x90c08280351436) (w 0xb4c3f580091142 0x20c1cc40c18f76 0x2840a5895b011a 0x40c1fd408d84b2)) (q (w 0x306060871081ab 0x200203bc0770fd5 0x13cc2178431000a 0x9542fc894111d2) (w 0x1f543f587930fbe 0x256c15280e881c3 0x48e0d1810184e2 0x1eac0aa81298de2))) (q (q (w 0x38438887eb0012 0x3063dd80c10fe2 0x5343788271010d 0x1fcc38887bb00ee) (w 0x3456d80778182 0x38613681108183 0x402099cb09022d 0x23400784ef013a)) (q (w 0x244080408d9256 0x1eac3c980e08123 0x23c1bb810081c3 0x1bc4048808d1022) (w 0x3412d80e1029a 0x1f5453a82bd0cb2 0xf543f9882b0576 0x1fc438887bb00ee))))) (q (q (q (q (w 0x30600687df0182 0x4ca046c0910119 0x38606087110246 0x1eec070814d0251) (w 0x1962060c0c10e22 0x2752070c2bb057a 0x185422f8463075e 0x230c0704101866e)) (q (w 0x1f7c00481008247 0x1eac1ea87f30f26 0x26ac3b24101801a 0x14cc40888b3011e) (w 0x5343788091011a 0x35c06d80d90202 0x96c3dd87110182 0x1de0d4800d00ee))) (q (q (w 0x14a046c04f0685 0x289c3e440538076 0x6243f8800900a6 0x1fca029c0770fd6) (w 0x1dc1fe80530886 0x23e00681ee80a7 0xb12048c00d1021 0x3451040c1801a)) (q (w 0x4a600682c88203 0x7da099c00d056d 0x341184145801a 0x4be006812e82ab) (w 0xd6a0aec00d045d 0x341f8415f801a 0x1dc00a8052801b 0xe6c25e89f080a7)))) (q (q (q (w 0x5a611d8a5280ef 0x14e02981070445 0x6ca083c2bb1551 0x14a0bac18f0426) (w 0xa84029418387fe 0x6b62c68076831f 0x6b407a82570225 0x17fc2ce41ad80fa)) (q (w 0x16340d681b386aa 0x3d403b41ad84a6 0x1de1318193052a 0x2ce42c6886f07f1) (w 0x26e41f141bb80fa 0x6ee1db81bb01ae 0x29d455286a10245 0x1f4c091c2631056))) (q (q (w 0x95c3ed878f04a6 0x94c2fb841c837b 0x1fb40de87ef039b 0x1da0d6c1ad0376) (w 0x94c38480778b1a 0x6b4129858d0366 0x163418683d68377 0x1c3c38a82530e12)) (q (w 0x7340d681bb0e26 0x6b60c18053031e 0x1e8c0c7818300ed 0x6cc0d6805304a6) (w 0x63c12981830b1a 0x22a4370407780a6 0xc3450e85350206 0x1ea412987a30b1a)))))) (q (q (q (q (q (w 0x7443d087af0f5a 0x1e8c3d2877b0f5e 0x7343d687a904a6 0x60c02981ad00ee) (w 0x1b5429a88a880ef 0x16340b08a4b090e 0x58401d805682c3 0x15e02980770306)) (q (w 0x1efc3d88a271019 0xd542ce86090f72 0x60c2c6800900ae 0x14c129818f00ee) (w 0x15e03b830b0013 0x15c21e85f508d1 0xa8c02981830012 0x234c2fc400980a6))) (q (q (w 0x1f0202bc42f13a6 0xffc2638253084e 0x14c1a387ca80ef 0x151445882be82c3) (w 0x2c4438941838326 0x2430381610306 0x48a0b0c18f00a6 0x1f0c3e688990dfe)) (q (w 0x22c2091c3ff0e0e 0xa6403d41838326 0x60c38a8b050576 0x584091897f09b2) (w 0x131c2a282bf00ee 0x17bc0c7800900a6 0x2602980090c0e 0x14c00483ff0399)))) (q (q (q (w 0xad2004c0530546 0x11d412e405381a6 0x534032407789d2 0x148c05688ea80cb) (w 0x5b4240854f0aaa 0x2b614384d680f7 0x117a091c09102bd 0x41c415415f8bd2)) (q (w 0x17e421784310c52 0x23a42d08a75076e 0x250433f8096820f 0x17e421789d50452) (w 0x25e08388e9076e 0x41e50a858114a1 0x18c03c81210de5 0x4de09b8a1482c3))) (q (q (w 0x125c24a820b0a29 0x164c183847500a6 0x63e0e487d70307 0x35c0c787170f95) (w 0x7cc0618656831f 0x22142aa81dd008a 0xc3c27481c30f1a 0xc1c23a8497092a)) (q (w 0x1c243828707076e 0x63c13f40c38e1e 0xf8442f816504c6 0x63e131827f01ae) (w 0xedc09e86491091 0x1f3c3e987d9133e 0x6b606b83e5061e 0x172c2c380d30269))))) (q (q (q (q (w 0x164c1838475092a 0x183406b82d3035a 0x772069c0090b2a 0x125c0d9c1c31142) (w 0x1ecc183847505a6 0x242ca860d01a6 0xc3c516813c81a7 0xedc32483e51092)) (q (w 0x1f1c3e687b10f86 0x1bfc06180d701a6 0x217c0b2826304fe 0x1de03b88928187) (w 0x1ecc13181ad04fd 0x35c42f81650306 0x34e2dd826304fe 0xdac09ec2df0bcd))) (q (q (w 0x1f343d881810036 0x217c01380d30f8e 0x16ec4a2826304fe 0x1c5403b870681a7) (w 0x217c0b280d30e12 0x11e403bc0c3031e 0x185404682948187 0xb7c32c88c301fa)) (q (w 0x98c0c083b70036 0x1fb43fa808d8dfe 0xb4c4a540d38e1a 0x9fc0c7c0d70307) (w 0x1a5c32d41ad84c6 0x108c21089990902 0x98c42088930b42 0x1fba0ddc85f0dfe)))) (q (q (q (w 0x217c0b681bb00ba 0x6b4069405d8e1a 0x9fc06c802700ba 0x30c42f816d04c6) (w 0x60c3de405d80ee 0x1743dc87bf128e 0x9fc06b80c300ee 0x14440f1405d84c6)) (q (w 0x1af42718269018e 0x1e344428687008a 0x1c4c16983e5061e 0x1c5403b816d128e) (w 0x174387870b0e0a 0x217c13f802701ae 0x60409e404584c6 0x23a02ec01b088a))) (q (q (w 0x3ac03bc14b013e 0x267c0ee86ef0206 0x3cc18781c30122 0x1f4c1838475092e) (w 0x7e40b2870d00ba 0x232061c2630502 0x36406d83b7050e 0x1f4c0d983e4811b)) (q (w 0x1c3404640c781ae 0x30e15c80c3018e 0x234143805d0501 0x1f8c3f680c7876e) (w 0x1552061c2630186 0x125410c84e9042a 0xedc00d830708ea 0x1fbc3ec87e70062)))))))) (q (q (q (q (q (q (w 0xf7448c857081a7 0x1b3c00180290af2 0x197c239805d02a6 0xdac386865903b6) (w 0x98c14085a10d7a 0xa5402780b080bb 0x19fc30a88c301fa 0x3ae37f870d0cb2)) (q (w 0x1af402e80db01b2 0x30c1b585a10576 0x31a02ec26301a6 0x1743e387cd0f86) (w 0x40c152405d84c6 0x28b40ee86e50187 0x59424b830f0386 0xc1c3dc82630502))) (q (q (w 0x8da063c7b308ea 0x40445080850662 0x22cc23a830701e6 0x96417e40d38b26) (w 0x34c029813481e7 0x14e06b84750b26 0x1743d987b1018e 0x674398405d8572)) (q (w 0x184c160864b03ae 0x159c30780f70cda 0x33a063c1f90dfe 0x1af407080cf83c6) (w 0x7e406385a10576 0x98c28382810e52 0x3cc37740fd8dfe 0x230c2dc806505b6)))) (q (q (q (w 0x168435e80e10c2a 0x2340c7860d0fda 0x165407e80db01b2 0x17438684790572) (w 0x284a046c0090dfe 0x6c10c821f042a 0x1c3404687ef076e 0x1bfc06786588037)) (q (w 0x29e0538a94811b 0x1ed407e80d71295 0x17423c801b0f7e 0x1484195401b8572) (w 0x13a418786850996 0x5c424a84970c82 0xc1c1db828702ca 0x176384870708ea))) (q (q (w 0x1c1c02e80531049 0x111438a87090572 0x16a029c7050e1e 0x1a4202dc263043e) (w 0x197421184210d4e 0x168415d8a2709d6 0x2d042dc813a80bb 0x135c15482ab0e62)) (q (w 0xa1c029805b00ba 0x1c2c3828715076e 0x1bfc022801b0e1e 0x11619b808c8037) (w 0x60428d85cd130d 0x9c26086ff076e 0x98c13f80d910be 0x474461863680a7))))) (q (q (q (q (w 0xb74158842f100e 0x9c37f85a91656 0x98c13f80d910be 0x8dc082803480bb) (w 0x4e41f288a1012a 0x1fb404ac7c705a6 0x261c0f8836b02da 0x35c06c805300ba)) (q (w 0x1bfc42f827f004e 0x14e13184c10e1a 0x25c1db81810159 0x25e13184c10dfe) (w 0x1294056c13f13a5 0xb6c42787f7120a 0x1834377825905fa 0x2b1423285bb029a))) (q (q (w 0x1bfc2ca86590cba 0x1c3402982b90982 0x33e00482630502 0x3d401a80170ddd) (w 0x33c15d82ab0fda 0x33e3868053012e 0x424461878713a9 0x261c15587d10216)) (q (w 0x1bfc06780db01b2 0x14c13184c10e1a 0x25ec06b8094819f 0x7e40ff87ed01ce) (w 0x33c0f881d306d6 0x14c13184c1012e 0x11e432b40538e1a 0xdfc0198337063e)))) (q (q (q (w 0xb4c09c83e50c92 0x9fc06c80d70dfe 0x3e420b403384c6 0x13c45a284210452) (w 0xcc3fa868d0ab6 0x11141db86ff130e 0xce131827f01b2 0x25610f873d1425)) (q (w 0xedc42f8ae30065 0x8a42844033812a 0x286c3c38343081a 0x1bd403c8879029a) (w 0x230c07087f5006a 0xcc14380a301ea 0x1fbc1db8445012a 0x1c3437f826300a6))) (q (q (w 0x261c0fe8b248067 0x217c13f802701b2 0x39a013c6ff04c6 0x146c0f582630982) (w 0x13ac0498a2c806b 0x168435581510ac2 0x19fc37f8465006a 0x7ac32e863f0cb2)) (q (w 0x91413184c10a36 0x98c26086ff0cb2 0xd628d81eb16ae 0xd4029c1f50d49) (w 0x146c26081eb004e 0xcc3dc87bf0f6a 0x19e2019c01b04c6 0x13b438989d305a6)))))) (q (q (q (q (q (w 0x1bfc42f8171128e 0x23a2049c4e90e16 0x135c049405780ae 0x191432e854f088a) (w 0x7ac1db85cd0cb2 0x197432f80570e16 0x146c04a85cd03d6 0x1c2c3828715076e)) (q (w 0x1bfc00d80330e1e 0x15e443383da8037 0xce0b8864102b2 0x24e29084310bbd) (w 0x256039802b0f19 0x1ae192806b0685 0x6e00486110035 0x2a5a04bc6110011))) (q (q (w 0x6a067c235077e 0x21ca00dc0090026 0x239407a81110c3e 0x1f5c02d8593087e) (w 0xcdc03081890fea 0x40606b8a2a81e7 0x2092079ca8901e5 0xd0c16e810f00f6)) (q (w 0x3d4190833f0526 0x7744728b2d0f96 0x1f5c2c9893f087e 0xff413181890fea) (w 0x6c079801b1512 0x6243f1407b8dfe 0x42e0c4801a81e7 0x67c43883211195)))) (q (q (q (w 0x4761fe84d1074e 0x1f5c2c981cf0de6 0x6c079807b0012 0xf1c046407b8216) (w 0x22dc19b80610d7a 0xbc17740f38b42 0x13440998535005f 0x1f64100843f03be)) (q (w 0x3ce37f83fd01e6 0x18fc014806f02a1 0x215c283865d011a 0x1be2d086bd06d6) (w 0x110402789911565 0x42443982931342 0x1af403780db01b2 0x4ca037c2630b42))) (q (q (w 0x1bc3ec843f15a2 0x1be07983fd08a6 0x20ac28382bd0119 0x6c37f806e81e7) (w 0x404455406f80f6 0x4ee42b84ae8217 0xa4c04c81910d35 0x4ec06c810910e6)) (q (w 0x22dc04cc2630d42 0x1f437f85a1019e 0x1ec037801b0216 0x61401d8132819f) (w 0x33c3ec87cd07fa 0x1ec03783fd0c0a 0x6a411e406f8036 0xeec21986af0cce))))) (q (q (q (w 0x1f9c49e891711b2 0x7540ec834f09b6 0x165403d806f069a 0x1be004801b08a6) (w 0x40411684070505 0xd203dc51b00a6 0x1bc00d807b08a6 0x33e1e184d080f7)) (q (w 0x6c03d81890fe9 0x168445b803480f7 0x3d404480ce806b 0x10fc28481110dea) (w 0x127422980350202 0xfd41d389608113 0x33e21f83fd09a2 0xaf405180f5021a))) (q (w 0x22408082631056 0x6c229807b006a 0xec472403580de 0xd4544893c8077) (w 0xd600480130036 0x1fb2037c6d704fd 0x1ee01a801b0312 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,314468809833471633322033012780),(3,1805979735667294212),(4,983093),(5,16778747956),(6,1153061709319897317),(7,14631420108),(8,8560081975006121230376),(9,2089081),(10,1974497),(11,436889297707237393),(12,1085494519158644776),(13,1080987066072375349),(17,11953940563712092479558),(19,2576145826152975159098152449327129),(20,4630945797),(22,936845489248256133),(23,8855410047812887543941),(24,17047003262),(25,166074744742845372760656003015107789602820),(26,8855121764651251441689),(27,1769605),(28,990388907761443573464425619474),(29,135255299989654),(34,144296672712183684316943810680119766491140),(38,56629546958889),(41,62129789444141),(43,8276225888109709658741089422286914),(44,135254830080135),(45,572019280452165679),(46,4685909876875389739033),(47,14499438108649850052614),(48,29139205824517),(50,436862909226819591),(52,2535578531065519428978868928774152),(53,463914746983424007),(54,76473265998790207043240108),(55,563009331076177940),(56,238713322386694149),(58,62128782958640),(59,8191210154922366648465),(61,8855121770698565394457),(64,79723788034088),(65,79723788017704),(66,125908712800404),(67,140204376621176),(70,17614339893546772307871327050002382852),(71,12483674284),(72,1564844),(73,572024230469443663),(74,4169401049956871249925),(75,10200981545),(76,172884213733369720842135566224894103592968),(77,1216014784571498502),(81,4649056921673768730646),(83,1026929029553488013),(86,8214690364031748017890644839678018),(88,11953940559863398596612),(90,1085481871016599694),(92,191323345518685),(93,307041169856022777004009472032),(94,9445818459158601900072),(95,8892312542607792283784),(96,1548462),(97,1204369),(99,20605184122642389084895218716010135556),(102,103365100068916),(103,123705125052424),(104,1876101),(105,76473413568238096506585128),(106,135254830006419),(111,2535578529251724983796537707946037),(112,14610384314609596538926),(113,81922609283096),(115,4575269943729864425492),(116,9798992004),(117,326687689561622724704467883375037415309316),(118,70126147164355527891656745),(120,1220660),(121,170158797800399918216589274393698738798596),(126,21103644621073822644075104435276292116),(127,139104395337768),(128,1843221),(131,9445872508951737442468),(140,1794235),(142,623996137039425881533290192921),(144,1085487366695616552),(145,999893685343649912),(147,10847144909993683369990),(148,16980517038),(149,15369142405),(151,103913916342413),(152,69825297031215),(153,127008492945540),(155,77380587593332633128796335),(157,20771337532981402741265640758886596612),(159,572025877320769606),(160,314474552821491685659863695422),(162,77380624486820780615442623),(164,2576175537922954643422806941384748),(169,218259904036963),(170,122057670140046),(171,224307217989731),(173,216060880781411),(174,9298244508218663141565),(175,307041169856085833995996643360),(176,623994625623802342582952075273),(177,4575346525265165926444),(180,38387564200849227487977489),(185,88255274414892394825711620),(186,572013780679335944),(187,125905692565544),(188,125905154768936),(189,127008962027560),(190,125905692565556),(191,125905155432500),(194,15369699461),(195,1818771),(196,2072801),(202,32040076422541273222185026),(203,69822545518599),(205,508960089106186248),(206,10847144907794660253702),(208,9076883578784056729640),(209,127003324899368),(210,74357830281905344559308935),(211,95668719894569),(213,38387970060748993486766124),(215,4169401049957878013977),(216,1035949974582968470),(218,4685981954811332255785),(219,2072817),(220,8892362092100640342056),(221,2576175536713844387889888209838098),(223,11208302632),(224,37480611401553047779131412),(225,15369756869),(226,11074084904),(227,2535563670948496279326199267049492),(229,1085494519159013581),(237,1806001728584532012),(240,15503966343),(241,262474118076930293647676858374),(242,426024),(243,56631425908743),(245,8523726907),(256,127008694272207),(257,508967236401487889),(260,238718269719232517),(271,7449518127),(275,2039860),(276,17614360255191490793514664174337335317),(277,140750106263727),(278,29140346839060),(283,131956764459142),(288,170158797780117511030789220672765228630020),(291,10773348923201055662101),(293,72846340952451042572828712),(294,1639378441399312433),(300,11879456808),(301,16174686248),(307,4649056913427028819990),(308,2550308883),(309,1108009767845453876),(312,9731874856),(314,551318249168895581599034108214585485525058),(315,33853944789819433645621292),(316,454900949316952085),(324,846774597487591476),(333,1253428),(334,113812205387923),(342,53881573187643),(343,3911137631225992806421),(345,1085495068914720932),(353,139104395993276),(358,16980090932),(362,1031422182813761588),(363,17181941812),(369,328791911534084101),(376,32039854985043498058162197),(379,38387305946415151781847065),(383,973058653721331985961728704552),(385,69826572509251),(386,132506789388328),(388,132506789404712),(393,1360497922055856074592170103423649145459949612),(394,1459208065542299652),(395,1459221259950268420),(403,1468229558850879559),(404,1468216364308684806),(405,12027736547206319644740),(411,40134322102279),(412,9150616447001911697425),(414,119688342092277902438055995),(424,15053020595190753755202),(425,1117024664621465641),(427,4686035973815725793288),(430,69827176570927),(431,67627347927078),(432,4649056922773817245740),(437,69827377405997),(443,792713258406567976),(445,1843252),(446,21104029996760417836154294109888528428),(450,132506655170767),(451,69827377635407),(454,490921499461754888),(463,68727664648261),(464,110621398517234025747955790),(465,74352443148001803570978824),(486,563003284903239712),(487,9298194909236851712025),(489,563017027187785773),(494,4686022487208381456452),(499,1067478469234360468),(500,140754468872213),(501,74357128620996526401126425),(507,8892253962825206505512),(512,60480052248617),(513,69827377619015),(516,53882311630898),(521,32040076413527476763377691),(533,9297843639466133823521),(544,14905541237436584550453),(552,1204276),(558,1002769819828112259811612655682),(562,1787958191271911444),(565,55529901105197),(566,1044961018638082147),(569,309517050045152387211523686404),(578,9335083922380335226932),(581,563012081197359145),(582,1605684),(588,247607957051745748504121892885),(608,69825900986415),(610,55531914371117),(613,508967238280945737),(616,1843408),(619,4575269945379467411500),(624,14496718900),(631,122060489080974),(634,21104030014093391627327606410210394158),(637,13429734148748914294828),(639,307042076661112988414421516332),(643,40133852299271),(645,279807698249605407915045617680),(648,69823015378970),(651,1085494519158644788),(660,436889297707253777),(661,13503521126143398363182),(664,609095818731340582168045953032),(670,572025877454987272),(673,1144045712428351662),(677,68726725271643),(678,508960090515800137),(685,68725651234869),(688,563017031214809165),(689,3320787768321882767364),(696,110621398472192531379150926),(709,1010193228196248572405989523504),(711,2150190453584585937943940529537028),(732,4161183751),(734,490925348289355796),(743,572025875709927444),(760,2028404386586195586886435954958342),(766,16980517093),(775,1751936540608749572),(776,83571004317737),(778,1787965337157812228),(779,328801260268757017),(780,1751958533056086060),(781,1823994134176776196),(785,3252489),(786,1867828),(787,3318029),(789,3318031),(793,3318037),(796,3318043),(799,3318049),(802,3252517),(803,2662693),(806,3252519),(807,3285287),(810,1769972931565568044),(812,1783483730447679532),(814,1819512527466643500),(815,1842030525603495980),(818,1548340),(821,139648111247486),(825,1842040421409570860),(832,172881721430969235616937486435981092601860),(836,3252551),(837,3318087),(838,68726724976693),(839,32039855007562595975053330),(840,14942340130748496445506),(841,14610298737421724516418),(842,222657145102354),(843,218259098591250),(847,224306412544018),(853,38388006967750141965844546),(856,80273342496875),(858,3285359),(862,69827176079407),(875,68726724984883),(880,80273342496840),(893,2068969206397961819525047444979716),(895,67),(909,477438192128532521),(913,2287634976262810951701),(915,109408319684649),(916,454892702778163205),(925,328789163828871193),(926,6912614447),(940,463910896545333273),(960,508929300297359377),(963,436891499951816712),(966,508960089106317320),(1006,3726683708984293662752),(1019,69827377741886),(1024,572025879736934462),(1027,4161183766),(1034,68723436593188),(1035,141295700902008),(1042,3557064724),(1044,262470492037476332793191841836),(1045,4026966036),(1047,454903698095767557),(1052,69825498669118),(1056,69827377725500),(1063,4161183782),(1065,122058542530583),(1067,68723436593172),(1071,4026966052),(1075,53332421533776),(1078,1010196854899879905402200621122),(1081,3557081110),(1084,508960090515251217),(1086,62127776063527),(1090,508960089106333764),(1092,1843396),(1101,1044961022799282309),(1104,1540243),(1109,328785314934104084),(1113,14698381460),(1115,563017031214342189),(1121,1787965337627713540),(1127,60480052568102),(1128,792713258540826705),(1129,123314603042287727034376258),(1130,60480052314153),(1132,69827377872990),(1140,572025879736934494),(1143,69827377856604),(1152,139104395984992),(1154,69827377872958),(1157,69826371133531),(1158,8275537589216073184804686313168962),(1159,508967237811183693),(1164,219908701577234),(1165,2072795),(1168,4160954387),(1173,136354408792184),(1174,8523227183),(1178,140203907317936),(1186,16912310332),(1187,572025879736918076),(1188,9445579712296412626993),(1191,8389484636),(1197,136349576364152),(1201,33853833920188962826453008),(1202,314470623812366244741155962896),(1206,7181475876),(1211,4501496501875354517541),(1213,59380540940324),(1214,463924644199129120),(1219,17614360195764927892965315670062546948),(1220,8523702366),(1221,141295700902000),(1225,1212485),(1226,572024229395554336),(1228,37782953708079925550268453),(1231,436889300592959505),(1238,132506654990481),(1243,360328106927792153),(1246,148374577907780417635271600271236178001926),(1252,1153054008510218385),(1254,108306794856456),(1257,122408425186410819356295234),(1258,119688342092277903713206338),(1262,1134986279256858705),(1265,135254829613127),(1270,68726725247067),(1274,112712559526033),(1279,563005485335814217),(1282,463924093235306564),(1288,436900845800595473),(1301,1843348),(1304,572019281995571222),(1307,8187830325),(1311,17181941996),(1319,135255434182791),(1321,4685981958111477964848),(1325,153),(1327,999912929481638023),(1337,563000534513369133),(1338,69825901010991),(1345,17614360195764928003663795611616092181),(1350,123709957914774),(1351,279807395833728110513388732462),(1355,572024230469156911),(1357,56629010014249),(1360,56628070391816),(1361,7181320245),(1362,56628405936150),(1380,436889300727111688),(1390,12617654405),(1391,999912929481638033),(1394,5152341178370925285346085134778534),(1399,3726683684792017559557),(1402,125908712800453),(1405,69822545518633),(1408,1139543212379906212),(1409,76473450461723493535613024),(1418,572019281996005417),(1421,15089733919008555704326),(1424,508967238280781841),(1429,8523595835),(1431,7181492262),(1435,135802438254779),(1440,572019281593229374),(1451,60480052338695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2632530 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x47c044c1e101d1 0x213c07a82db028e 0x78c21f801d05c6 0x1f6c28386bd011a) (w 0x2400987ef0fa6 0x1fbc1b585a110ae 0x4ca085c0090026 0xff42688201005e)) (q (w 0x1f4c21f810b01ae 0xbe01a801b00f6 0x33a03dcafb0131 0x1f404cc11301ea) (w 0xbe00d802f0202 0x18fc0a880790131 0x130432c865d08ca 0x215c3ed845304c6))) (q (q (w 0x1fbc0c487ed0b9e 0x6c08080090026 0x1c4a017c02f006a 0xdc09940358312) (w 0x1c2400d843f07fa 0xd400d4037805e 0x6140744099805e 0xff40d881050206)) (q (w 0x23a4216849d0036 0x13ac383880105b6 0x146c38586ff0d56 0x1c3c00480130e2a) (w 0x6e01b8099005e 0x1ef2017c1b70fad 0x31c0a687291606 0x20ac1318079022e)))) (q (q (q (w 0xde41281650a0e 0x3a204cc1b70de5 0x68c063801d1142 0x141c15c80370132) (w 0x76131882b104a 0xde0a683b90a61 0x28fc1f282d307cd 0xe8a067cb010c06)) (q (w 0x27742158a110b26 0x6dc03c80a90f7a 0x111c0c340a98036 0xfdc138800f01d2) (w 0x2a404c89ad0346 0x6c017801d01ae 0x1f6200ec01b002a 0x6dc3f140998026))) (q (q (w 0x7600d801d0153 0x464080c1cb001d 0x1fd2085c1a1011e 0x262c1f441138026) (w 0x7604b801c8233 0xe84295842f0291 0x47e2d083cd132a 0x36c06c845b0065)) (q (w 0x1684415885f1082 0x2722019c36b04c6 0x15c205ec0bd0122 0x4ce34b89190696) (w 0x4cc00180d901e5 0x3840ed81530af2 0x1b1c08f80330576 0x1af41b5826305fe))))) (q (q (q (q (w 0x17c232413d8b42 0x47c19b86c70d92 0x17e2d086bd06d6 0x3dc08480fd0375) (w 0x274c1c383a081fb 0x43c027813f0686 0x197c079808d0d9e 0x201c43982dd0882)) (q (w 0x3f602f80fd05c6 0x1ecc1b586bd027a 0x51e37f85a10f9e 0x293c0a4c18701d1) (w 0x26242c9817b085a 0x1baa09ec13d0f86 0x61c00b86b104e2 0x164c216827b149e))) (q (q (w 0x16ec4a2898912da 0x1af41b5813d01fa 0x3f60a386ff0b42 0xe1423a80190215) (w 0x10340a040198b26 0x156c16e8b2b09ee 0x184022410b8d1a 0x3ce41780f2808b)) (q (w 0x23bc1a8840d0741 0xd0c1a0847b070e 0x21cc0278579027e 0x364084808d0266) (w 0x54403c80f301b6 0x1964367863d008a 0x42c32f865503b6 0x98c0a380190f62)))) (q (q (q (w 0x168435e86ff06d6 0x742a280fd0f6a 0x1a3c4cc40458036 0x3f613880e881e7) (w 0x17a061c0c301d1 0x1bfc3e7805f80f6 0x17a085c07d06ae 0x17e03e83570dfe)) (q (w 0x10b422b845507d5 0x17c4a789890b26 0x70c0f0814880bf 0x11d425d80d101da) (w 0x151402f810a81db 0x17e022801d0036 0x36412080ed0f61 0x1ec4558071022a))) (q (q (w 0x6c02f87b50f66 0x7403e83570dfe 0x5400d4045808a 0x126a022c04500bf) (w 0x5dc2828063139a 0x228407e40638496 0x96c49a86f50346 0xde03c803680e3)) (q (w 0x6401b815d00e1 0x1c62dd83090b26 0x1c403dc0150f7d 0x1a2038c0090026) (w 0x3b401b87cd02d6 0x151400987e70b26 0x1a6004807100fa 0x4c034805f0f7d)))))) (q (q (q (q (q (w 0x11404c801d0036 0x4c3df401d8012 0xe5c09b8542808b 0xc1428085650ada) (w 0x39c232833c80d3 0x102422f40718dfe 0x2c6c30a835113aa 0x25f43ee807101b2)) (q (w 0x79c37f84c100c2 0xab2038c26308e2 0x20bc49088390ac6 0x98c07381c104fe) (w 0xbd403b40ed8dfe 0x3d40c580bd00c6 0xae437984a5085a 0x7ac59582930522))) (q (q (w 0x70413f8017054e 0x7413184c101ce 0x5e00d8305036e 0x18e03c83b9016d) (w 0x275409788d108c1 0x27c08a878701ea 0x111c27740778182 0x1bcc04f807702c2)) (q (w 0x1bfc19b861500c6 0x30a03bc0c104b6 0x62c00880810106 0x1dc215810910e6) (w 0x261c0b281f303f6 0xbf415c805d10be 0x13042eb849d028a 0x96c37f801d04c6)))) (q (q (q (w 0x36c00d8305036e 0x1134429407981b2 0x58400781150142 0x1dc03188b30de6) (w 0x7cc0fd82b30122 0x217c2f8816503e2 0xc1423c81b70dfe 0x177a031c263066e)) (q (w 0x117c2d38409093e 0x1e1c05889d50452 0x18c15c88b302c2 0xcdc58d86150d06) (w 0x11e40db86ff04c6 0x18e06c80db01ae 0x3a400781030539 0xbe404080831166))) (q (q (w 0x71409040118022 0x59442f82b91166 0x21cc16d818b0022 0x10ac08483f7100e) (w 0x5c06b807900c6 0x6dc12d801d060a 0x131442f40178036 0x201c16e898702da)) (q (w 0x3b406d80d90212 0x1304238807103ce 0x1f2a031c6ff04c6 0x18c00d81b7002e) (w 0x24043de4017803a 0x6c054801b002e 0x6dc089401780be 0x2400d801700c7))))) (q (q (q (q (w 0x1c615d805c802f 0xdf203bc2631505 0x27fc2bc807987b2 0xb8c2c7847308e2) (w 0xdac2d08a3700ee 0x23ba040c2630982 0xd141d7845b04ee 0x230c08680290e52)) (q (w 0x196403b84650102 0x28dc1b582630982 0x1a7a041c0710b42 0xa3c08880d91636) (w 0x24145ab84a908ae 0x13744a789891546 0x28dc041834f09b6 0x127c20440838b42))) (q (q (w 0x9dc2a588ef11b2 0xd1419183b10d22 0x54401487290682 0x18fc23288c3021a) (w 0x215c32e86590102 0x28dc1b582630982 0x149420940818b42 0x156c0f5851106e6)) (q (w 0x20403b82bb0d1a 0xdac51b80830f6a 0x2062d082630982 0x156c21080f301bd) (w 0x20e13288150d1a 0x5c00e85450101 0x20600d80150036 0x116c0e384fb13d9)))) (q (q (q (w 0x1b0c5028345075e 0x18401480730e52 0x98c42b89870cbe 0x1ce415882503f2) (w 0x70c0478b3707f5 0xc1424a81b90a0a 0xb6c19087cd08de 0x213c25688cf0952)) (q (w 0x1cc1088199043e 0x1e6c05180f501ee 0x151400982630fce 0xae441281f902ca) (w 0x4c03d80091056 0x10842e140738012 0xf3435f822909f6 0x230c1af84ad119e))) (q (q (w 0x163c0cc821f0212 0x98c06c80db130e 0x281403589bc80f7 0x156c1b980830752) (w 0x1ec15d88150d1a 0x8a035c26301b2 0x129c34183510712 0x5b40f382291636)) (q (w 0x217c2b785a30846 0x1ac15e83d314e6 0x1cc00a87bf04c6 0x204009879b0fce) (w 0x7400d8545002e 0x4c3f340178012 0xaf42de806e8047 0x64c59782f680d7))))))) (q (q (q (q (q (q (w 0x59c116873a80df 0x1be37f806e80e7 0x2a6c550873d06c1 0x215c011807300fa) (w 0x2403781b70226 0x1ce00b801d0036 0x267a03dc9190af1 0x19ec3c3823f062e)) (q (w 0x183c084873d0cc2 0x1bfc552871b1542 0x44a040c0db00fa 0x20e00485450232) (w 0x4c00a80810f7d 0x2403780230a8a 0x20c36b827c8103 0x59c1c6873b03ea))) (q (q (w 0x6c039806f0102 0x5e00b807d003a 0x6c00b81b70e25 0x100c1888274803b) (w 0xee42d08ac9068a 0x11fc1ee832a80df 0x49c30a80cb0af2 0x53c1dc806f00ce)) (q (w 0x1b3c383811f105e 0x6432686890c7e 0x1af4070865d0cbe 0x151400e88570b42) (w 0x20ac131870b0dfe 0x240098715104a 0x1ce00b801b0e12 0x1cc040c0150e09)))) (q (q (q (w 0x2092039c01b002e 0x1cc041c82b03f2 0x11d40d0812880e7 0x78c134409f8b26) (w 0x1bc00f806701ba 0x18fc367811f029e 0x1bfc32e865f0c66 0xaec211831280cf)) (q (w 0xb740f58b2b0ab6 0x151400c870700ce 0x98c039870b0dfe 0x1c5400e85a10d7a) (w 0x6c38480090026 0x5c00d8081002e 0x217c4c9846a8033 0x1c4c04f870702da))) (q (q (w 0x5c009871506d6 0x1c2400c80090036 0x6603980d7002e 0x21cc25283af08b9) (w 0x19e07d8341068a 0xc00080290042 0x1e430d406f8dfe 0x11c40f389ff0af2)) (q (w 0x197431a806f08e6 0x1bfc41288570caa 0x1be2d08a7504c6 0xc014801f00cd) (w 0x2b446c401f8dfe 0x3242bc84a10946 0xa613185a104d2 0xa406e8001003d))))) (q (q (q (q (w 0x1bfc0ed865d0c62 0x1c8c149401f94ea 0xa613182dd102a 0xa432a8635003d) (w 0x1c5453a870b00de 0x2400c80170026 0x7c02f8704803f 0x41a00ec01d002e)) (q (w 0x5940b68707060a 0x7e00d8603002e 0x7fc034897b0e0d 0x6424e801b10be) (w 0x7400480170026 0x743898603003e 0xdac00d801704b6 0x5c00480130e2a))) (q (q (w 0x5e0048611003a 0x135c42f82471055 0xab200cc6590c8a 0x192c328815b0d2a) (w 0x248442785b9033a 0x2cac16e805d085e 0x43c08480508037 0x7e0ad807a803b)) (q (w 0x16e40ce864b0c9e 0x2cac16e8921109e 0x6600c85a904ca 0x10c42a883b309fd) (w 0x4c4496805b0b4e 0xa600c85230d7a 0x154403a836d0329 0x1794291892d00b6)))) (q (q (q (w 0x16e1ae82df0b4e 0x6600c85230052 0x1ca40e085b9018d 0xa613188251056) (w 0x162a02ec6fb109d 0x25dc2aa405f951e 0x15d420d406790ce 0x19c2a3845b0906)) (q (w 0x8f402f8349062a 0x14842ee85d910f2 0x1954331865f0d06 0x142c4e9890c80bf) (w 0x45402f8065121e 0x217c08d88730086 0x23426b86391186 0xb7432f865d0cb2))) (q (q (w 0xa406d80d900ba 0x17e00b801904c6 0x15e4055847f06e9 0x2a3c34a83b50aaa) (w 0x2ca033c65d1052 0x120c034c5470a92 0x106c04583150aea 0x17742ec80670692)) (q (w 0x189c32f86830a42 0x2a3c59040678cba 0x2bc2a8406f9052 0xabc2bc40738a9e) (w 0x1be03785a70bbe 0x1a541c881630af1 0x11f4037834b075a 0x19c027807309da)))))) (q (q (q (q (q (w 0x124021811502a2 0x217c05c811b10e6 0x1aa431c863f1186 0x197432c808d09ae) (w 0x36402e82dd0cbe 0x126131802901b6 0x1060888041022d 0x62027c97704f9)) (q (w 0x12602f80170092 0x9fa02fc3bd0405 0x1a442b986710582 0x75c5a08a971072) (w 0x177c22c8aee80cf 0x1be39485730aee 0x188c08b804100fd 0x234a020c9d508b2))) (q (q (w 0x15cc2d3827f0ce6 0x154c03780410bbe 0x243c0eb8067042a 0x892020c52300be) (w 0x892023c04b008e 0x11c08a8043007e 0x14201fc0bb049a 0x116443e8553042e)) (q (w 0xc9c01f810f0212 0x120c3608b1b0d12 0x15bc34883510d26 0x2a5c41c85e505e2) (w 0xfe291890f1682 0x13c2ed801d02bd 0x1a5c13c82c1064e 0xbc43388b1b0d12)))) (q (q (q (w 0x36434883510d26 0x15442a983ab1216 0xfc10d8221042a 0x148c0eb890f0082) (w 0x64024852300b6 0x4c3d74019802e 0x5c00c8009003b 0x5c01787a88033)) (q (w 0xa400d80e6805f 0x53407f86e68037 0x65c063806102de 0x20ac0b28b010036) (w 0x33a00dc263104a 0x135c014c85f02ca 0x36c06b805d05ba 0x1ea4017801b01b2))) (q (q (w 0xa201fc0170032 0x65c003866f0582 0x36c06c803f03ae 0x5c3d4801b01ae) (w 0x5c3d68019005e 0xb4c161879e800f 0x5c3d480070f5a 0x243d480630032)) (q (w 0x1fba003c019002e 0x1e9400340198026 0x1e00b877b002e 0xb4c09c80d3014d) (w 0x20c06b83e5036e 0x1e00b80070f46 0x25c00380170f59 0x6e2268ade800f))))) (q (q (q (q (w 0x7ac01380530355 0x9e13184c10a36 0x1e9401381b70f51 0x1c00480130f5e) (w 0x1640744007802e 0x9e57a812b0386 0x1e00b80070f59 0x68c56e88a10dc1)) (q (w 0xae4232814d0dc6 0x168435e882b01c2 0x21ca014c7a30f4a 0x23409d88c30086) (w 0xbe41580e110ae 0xa600b8029000d 0xbf415c89470065 0x16ec2ca85450c1a))) (q (q (w 0xce00485d708a6 0x9c422381870dc1 0x1ea41fb89ad001e 0x10c12c81150066) (w 0x19416d88730dc6 0x23401e85b901f2 0x1c41b587a30f4a 0x35c06d85a10d7a)) (q (w 0xa600b80070052 0x2401480170039 0x79c03f813a8053 0xc143d084710e52) (w 0x15c23287a9029a 0x197c32c86ff00ee 0x1e9430c86210cba 0xdac03882630982)))) (q (q (q (w 0x27409681428067 0x3bc074810506ee 0x6fc008403d81ca 0xf445983f70242) (w 0x213a008c25b05fa 0x24143fb89210072 0x534371801105b6 0xcc02b87a908ca)) (q (w 0x20ac41282b902ca 0x19640ed865f0cba 0x168437f87a500ee 0x1c41b582630982) (w 0x1c0148009003a 0x108c4364011802e 0x168435e802e8053 0x1843bd802f80d6))) (q (q (w 0x2400b801d000e 0x26c03488ee8067 0x24641a5840f11b2 0x15e40a8884f0d2e) (w 0x18ac31f864d033a 0x4010802502ae 0x197432c81db0006 0x1af401787290cbe)) (q (w 0x1ac2d08263104a 0x2400e877b10ae 0x5c00380110066 0x55c09985788043) (w 0x19640ed80030d9e 0x1af401787290cbe 0x1ac2d0877b04c6 0x84004801d10ae)))))))) (q (q (q (q (q (q (w 0x1e7a001c017000e 0x35c00880171456 0x100c19440038006 0x824345828f095a) (w 0x130423984410002 0x1aac275880104c6 0x2400e83030a36 0x1ea400a879e8003)) (q (w 0x1a02000c0010043 0xc0c45b826314ea 0x36406d85a10a36 0x5c00380110002) (w 0x2400e80210006 0x5c3d28011002e 0x1c0a000c0090c22 0x652d8001002e))) (q (q (w 0xe45989f5001d 0x792003c00104d5 0xb744b140098002 0x15fc13080370522) (w 0x1f8c33280f10512 0x7cc0b281750326 0x403e8aa10eb2 0x4600a87bc801f)) (q (w 0xa007c545001e 0xdc33286f301e2 0xe1400880178002 0x1eb400787d70b26) (w 0x2452d81130e26 0x8e404a80ea801f 0x1eb41e787bd0eb2 0xc8416f83f507fa)))) (q (q (q (w 0x3d407b828b085a 0x2c540f588d50802 0x1fb424e851b1462 0xb40d38ae48023) (w 0x7840aa80e90456 0x199422680a108a2 0x165422980170c1a 0x5e00085930026)) (q (w 0x1bcc00b811d0f79 0x164c23a87ad0672 0x3c3f680110fae 0x44c389859508f2) (w 0x1c0a007c00914b6 0x15fc013401194b6 0x246c078848d0512 0x22200bc001019a))) (q (q (w 0x5a010c31d0386 0x6a012c001059a 0x114411b8003020a 0x1b8c017c00101e2) (w 0x5940be87810122 0x17f43d482cd004a 0x2400780110002 0xfec2bd85d28023)) (q (w 0x3d4216832109d2 0x28c458a88d50996 0x4c38a87090a36 0x42fe82cd0e1e) (w 0x840e180d4804b 0x164c18788850642 0x1c3c012848d0067 0x4400780010bfa))))) (q (q (q (q (w 0x1c12012ca5b0012 0x9652d8025006a 0x5a01ac1b7001d 0xde169875902ca) (w 0xe6000819b0fa5 0x123c103849100d9 0x123409c80170632 0xdc01c800101e2)) (q (w 0x3c01a807d05a6 0x960048011004a 0xbd419c802f0dc9 0xdec16682d70f72) (w 0x278a01bc0010b2a 0x70c01086170206 0x3a01cc593061e 0x940048011006e))) (q (q (w 0x89c3f8400f806a 0x5a008c001001e 0xb34008800102f2 0xba00bc0010022) (w 0x8cc37884850122 0xb343ea8a5302d2 0x1fac0c487bb0f56 0x3c00880170bfa)) (q (w 0x114401040178002 0xbe0008025891a 0x343f94017802e 0x3c2fe8017102e) (w 0x3600082270022 0x1c9a007c001044d 0xdec3d9401185b6 0x3a4052808e802f)))) (q (q (q (w 0x2440bf800b0296 0xfec16a82890af6 0x10b419080f504c2 0x1fdc02682970522) (w 0x114433280f1001a 0x297a005c0010326 0x2140e180e907de 0x1234068802707c2)) (q (w 0x3c4459845105b6 0xe1408040278002 0x22cc013800b0e12 0x414d80f10cca) (w 0x3d45468704806b 0x15dc0028295085e 0x10b427983210806 0x1aac46a85610952))) (q (q (w 0x64c400851b162a 0x1638585a10dfe 0x10b452780e307c9 0xde00085930fee) (w 0xa447784f50a99 0x122c01b82dd0cbe 0xedc0da80330126 0x1c2438585a10dfe)) (q (w 0xa6381800d000a 0xff444484e10041 0x1438480290e0a 0xa6c00680350e1e) (w 0x199400140058002 0x1400440038002 0x40bf889a800b 0x1c4400987148043)))))) (q (q (q (q (q (w 0x1232002c00514b6 0x9c00540298002 0x1e8c005c0010cca 0x7a00ec01d005e) (w 0x1fdc29586c70d6a 0x2642d0853d120a 0xa3c1468193031a 0x22ac08a80c50932)) (q (w 0x7e000807d0dfe 0x5d459781f312c9 0x1f40c987591542 0x3a402a83a4805f) (w 0x9c22689050a32 0x2fc000800d08a2 0x22cc05083c5005a 0x3c4332825f0006))) (q (q (w 0x7c0a6802f0dd2 0x423c800d003a 0x2e00587b2804f 0xe7c0b98647062d) (w 0xbc05789b70056 0x1f40c987591542 0x2a015c0010b42 0x2e000802706f6)) (q (w 0x3d400182db0035 0x98413386f50522 0xa240f9873d029a 0x1d645508031008a) (w 0x5407886650326 0x2c01180990026 0x3400e801f00fa 0x3a2005c00108f2)))) (q (q (q (w 0x1c092808f034a 0x3c43328085026a 0x11d425d80210a2e 0x1e0008593070a) (w 0xac00f400b8016 0x123200ac0190fa6 0x5400cc0010072 0x3423c801d0016)) (q (w 0x5600e80088017 0x7600081af0015 0x594355846d0951 0x64c3ac851b165e) (w 0x7400b401f8dfe 0x4006800b003e 0x2c00a854506a6 0x5400c80050012))) (q (q (w 0xa200bc0050012 0xfd200cc78d061e 0x19ac21f81b10022 0x6402283fd030a) (w 0x54009807d0132 0x5c00280090016 0x6600081ae8023 0xff401d81850cd5)) (q (w 0x442c98019008a 0x2400a800b0026 0x1262005c017000a 0x4600081930dfe) (w 0xf1400d80b50121 0x53437880030142 0x3c407a80111156 0x46000837b0f76))))) (q (q (q (w 0x2d4016895b0245 0xc49580a1078a 0x14a4378825f13ea 0xdec3dd80f10022) (w 0x1f52001c0010cca 0x2423c8003000e 0xe00580050f56 0x294c28d860d1291)) (q (w 0x19942dd85d70b42 0x161414440058002 0x1fcc043817f1136 0x3424e8353000a) (w 0x1eec07887ab0012 0x199400187eb06f6 0x1f52001c0010016 0x40058003004a))) (w 0x43124003801e 0x6 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h28 h44 h52 h58 h59 h64 h78 h79 h92 h96 h100 h106 h107 h110 h122 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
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
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2632530 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1103 85),(R u107 (R u106 Z2253 106) 107),Z3304⟩,⟨Z173,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2560,Z3639⟩,⟨(R u107 Z547 107),(R u37 (R u1 Z1666 1) 37),Z2790,Z3927⟩,⟨Z930,(R u101 Z1941 101),(R u121 Z2939 121),Z4086⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1143 21),Z2332,Z3351⟩,⟨(R u79 Z335 79),(R u96 (R u92 Z1438 92) 96),Z2607,Z3703⟩,⟨(R u79 (R u78 Z647 78) 79),Z1765,Z2814,Z3991⟩,⟨Z969,(R u101 Z1998 101),(R u57 Z3106 57),(R Z4106 u100 100)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1208 u32 32),(R u79 Z2417 79),Z3488⟩,⟨(R Z405 u80 80),(R (R Z1524 u14 14) u32 32),Z2678,Z3816⟩,⟨(R u79 Z769 79),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2856,Z4012⟩,⟨(R u92 Z1024 92),Z2045,Z3178,Z4141⟩⟩,⟨⟨Z139,Z1235,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3545⟩,⟨(R u106 Z489 106),(R (R Z1577 u15 15) u32 32),(R u101 (R u85 Z2736 85) 101),Z3905⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1898 101),Z2904,Z4033⟩,⟨(R u85 Z1062 85),(R (R (R u106 (R Z2166 u105 105) 106) u110 110) u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1109 85),(R u106 Z2262 106),(R u96 Z3309 96)⟩,⟨(R Z193 u100 100),(R Z1339 u122 122),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3645⟩,⟨Z566,(R u101 (R u65 Z1692 65) 101),Z2794,Z3933⟩,⟨Z934,(R u37 Z1961 37),(R u121 Z3026 121),Z4092⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1158 85),(R (R Z2354 u14 14) u42 42),Z3385⟩,⟨Z353,(R u21 Z1449 21),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3749⟩,⟨(R u79 Z656 79),(R Z1787 u43 43),Z2827,Z3999⟩,⟨Z989,Z2016,(R u57 Z3118 57),(R Z4110 u100 100)⟩⟩,⟨⟨(R u1 Z100 1),(R u96 Z1217 96),(R u79 Z2424 79),Z3496⟩,⟨(R u1 Z415 1),(R u78 Z1536 78),Z2686,Z3821⟩,⟨(R (R u79 Z774 79) u80 80),(R u37 Z1875 37),Z2863,Z4016⟩,⟨Z1031,Z2052,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4145⟩⟩,⟨⟨Z149,(R u57 (R u27 Z1251 27) 57),(R (R Z2484 u80 80) u110 110),Z3550⟩,⟨(R u106 (R u78 Z498 78) 106),(R u96 Z1588 96),Z2753,Z3911⟩,⟨Z897,(R u37 Z1906 37),Z2909,Z4041⟩,⟨(R u85 Z1068 85),(R u107 Z2201 107),Z3259,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1129,(R u37 Z2284 37),Z3318⟩,⟨(R u78 Z288 78),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2586,Z3663⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1724,Z2798,Z3937⟩,⟨(R u27 Z944 27),(R Z1983 u167 167),(R u121 (R u107 Z3037 107) 121),Z4096⟩⟩,⟨⟨(R u65 Z67 65),Z1180,Z2390,Z3417⟩,⟨(R Z374 u136 136),(R Z1470 u157 157),Z2642,Z3756⟩,⟨(R (R u78 Z718 78) u80 80),Z1810,Z2838,Z4003⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2024,(R u121 Z3138 121),Z4133⟩⟩,⟨⟨(R Z113 u131 131),Z1221,(R u79 Z2428 79),Z3505⟩,⟨(R u65 Z446 65),(R u96 Z1541 96),(R Z2697 u100 100),Z3854⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u37 (R Z1888 u5 5) 37),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4022 u100 100)⟩,⟨(R u21 Z1044 21),(R Z2059 u100 100),(R (R Z3207 u110 110) u122 122),Z4149⟩⟩,⟨⟨Z155,(R Z1282 u91 91),(R u57 Z2490 57),Z3603⟩,⟨(R u106 (R u78 Z504 78) 106),(R u96 (R u92 Z1633 92) 96),Z2767,Z3915⟩,⟨Z906,(R u37 Z1911 37),(R u57 Z2924 57),Z4045⟩,⟨Z1076,(R u107 Z2213 107),Z3263,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1133 21),(R u37 Z2291 37),Z3323⟩,⟨(R (R Z322 u5 5) u15 15),(R u96 (R u92 Z1431 92) 96),(R Z2592 u122 122),Z3670⟩,⟨(R Z613 u80 80),(R u106 Z1755 106),Z2806,Z3982⟩,⟨(R u27 Z954 27),(R u101 Z1988 101),(R u92 Z3096 92),Z4100⟩⟩,⟨⟨(R u65 Z71 65),Z1195,(R u79 Z2412 79),Z3447⟩,⟨(R Z400 u80 80),Z1500,Z2646,Z3773⟩,⟨(R (R (R u78 Z723 78) u80 80) u110 110),Z1822,Z2842,Z4007⟩,⟨Z1018,Z2029,Z3155,Z4137⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1225 96),Z2444,Z3521⟩,⟨Z462,(R u78 Z1546 78),(R u37 (R u21 Z2710 21) 37),Z3895⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1892 101),Z2892,Z4029⟩,⟨(R u21 Z1052 21),(R u57 Z2083 57),Z3226,Z4153⟩⟩,⟨⟨Z159,Z1296,Z2541,Z3613⟩,⟨(R u27 Z520 27),(R u96 (R u92 Z1645 92) 96),Z2771,Z3921⟩,⟨Z924,(R u101 Z1934 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4049⟩,⟨(R u21 Z1081 21),(R u107 (R Z2220 u105 105) 107),(R u96 Z3299 96),(R u21 Z1081 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1106 85),(R u107 Z2255 107),(R u96 Z3305 96)⟩,⟨Z179,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3641⟩,⟨(R u107 (R u79 Z551 79) 107),(R u37 (R u1 Z1672 1) 37),Z2791,(R Z3928 u100 100)⟩,⟨Z931,Z1958,(R u121 Z2941 121),Z4087⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1144 21),Z2343,Z3353⟩,⟨Z336,(R u96 (R u92 Z1439 92) 96),Z2610,Z3704⟩,⟨(R u79 (R u78 Z648 78) 79),Z1771,Z2815,Z3992⟩,⟨Z972,(R u101 Z1999 101),(R u57 Z3111 57),(R Z4107 u100 100)⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1213 96),(R u79 Z2418 79),Z3489⟩,⟨Z406,(R u96 Z1527 96),Z2680,Z3817⟩,⟨(R (R u79 Z771 79) u80 80),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2858,Z4013⟩,⟨Z1028,Z2046,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4142⟩⟩,⟨⟨Z141,(R u57 (R u27 Z1239 27) 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3546⟩,⟨(R u78 Z491 78),(R u96 (R u79 Z1582 79) 96),(R u101 (R u85 Z2742 85) 101),(R Z3906 u100 100)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1901 101),Z2906,Z4036⟩,⟨(R u85 Z1064 85),(R (R u106 (R Z2167 u105 105) 106) u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1111 85),Z2276,(R u96 Z3310 96)⟩,⟨(R (R Z272 u5 5) u14 14),(R u27 Z1353 27),Z2577,Z3649⟩,⟨Z567,(R u101 (R u65 Z1698 65) 101),Z2795,Z3934⟩,⟨Z936,(R u37 Z1969 37),(R u121 Z3027 121),Z4093⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1159 85),(R (R Z2355 u14 14) u42 42),Z3388⟩,⟨Z367,(R u21 Z1452 21),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3752⟩,⟨(R u79 Z657 79),(R Z1791 u43 43),Z2829,Z4000⟩,⟨Z990,Z2019,Z3129,(R Z4111 u100 100)⟩⟩,⟨⟨(R u1 Z102 1),Z1218,(R u107 Z2425 107),Z3500⟩,⟨(R u1 Z421 1),(R u96 (R u78 Z1538 78) 96),Z2688,Z3822⟩,⟨(R (R u79 Z775 79) u80 80),(R u37 Z1879 37),Z2869,Z4017⟩,⟨(R u92 Z1033 92),Z2053,Z3186,Z4146⟩⟩,⟨⟨Z150,(R u121 Z1268 121),(R Z2486 u80 80),Z3551⟩,⟨(R u106 Z501 106),(R u96 (R u79 Z1589 79) 96),Z2764,Z3912⟩,⟨Z898,(R u37 Z1907 37),Z2910,Z4042⟩,⟨(R u85 Z1069 85),(R u107 Z2202 107),Z3260,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1130 21),(R u37 Z2285 37),Z3319⟩,⟨(R u78 Z291 78),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R Z2588 u122 122),Z3665⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1728,Z2802,Z3938⟩,⟨(R u27 Z945 27),(R u101 Z1985 101),(R u121 (R u107 Z3039 107) 121),Z4097⟩⟩,⟨⟨(R u65 Z68 65),Z1182,(R (R Z2404 u15 15) u43 43),Z3418⟩,⟨(R Z376 u136 136),(R u85 Z1490 85),Z2643,Z3765⟩,⟨(R (R (R u78 Z719 78) u80 80) u110 110),(R u107 Z1811 107),Z2839,Z4004⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2025,(R u121 Z3143 121),Z4134⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1222 96),Z2435,Z3506⟩,⟨(R u65 Z449 65),(R u96 (R u78 Z1542 78) 96),(R Z2698 u100 100),Z3866⟩,⟨Z830,(R u101 Z1889 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4025⟩,⟨(R u21 Z1046 21),(R Z2060 u100 100),(R (R Z3209 u110 110) u122 122),Z4150⟩⟩,⟨⟨Z156,Z1288,Z2511,Z3604⟩,⟨(R u106 Z505 106),(R u96 (R u92 Z1637 92) 96),Z2768,Z3916⟩,⟨Z908,(R u37 Z1913 37),(R u57 Z2925 57),Z4046⟩,⟨(R u21 Z1077 21),(R u107 (R Z2217 u105 105) 107),(R u96 Z3294 96),Z4166⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1140 21),(R Z2299 u173 173),Z3325⟩,⟨(R (R Z326 u5 5) u15 15),(R u96 (R u92 Z1432 92) 96),(R Z2593 u122 122),Z3696⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u106 Z1756 106),Z2811,Z3983⟩,⟨(R u27 Z956 27),(R u101 Z1995 101),(R u92 Z3098 92),Z4101⟩⟩,⟨⟨Z87,Z1201,(R u107 Z2413 107),Z3469⟩,⟨(R Z401 u80 80),Z1507,Z2674,Z3774⟩,⟨(R u79 Z761 79),Z1825,Z2849,Z4008⟩,⟨(R u92 Z1020 92),Z2030,Z3158,Z4138⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1226 96),Z2450,Z3522⟩,⟨Z473,Z1553,(R u37 (R u21 Z2716 21) 37),Z3899⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1894 101),Z2893,Z4030⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2086 u42 42) u43 43),Z3227,Z4154⟩⟩,⟨⟨Z160,Z1305,Z2547,Z3632⟩,⟨(R (R Z534 u15 15) u43 43),(R u96 (R u92 Z1650 92) 96),Z2776,Z3922⟩,⟨Z925,(R u101 Z1935 101),(R u121 Z2935 121),(R Z4079 u100 100)⟩,⟨(R u21 Z1082 21),(R u107 (R Z2222 u105 105) 107),(R u96 Z3300 96),(R u21 Z1082 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u85 Z1107 85),(R u107 Z2256 107),(R u96 Z3306 96)⟩,⟨(R Z189 u100 100),Z1319,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3642⟩,⟨(R u107 (R u79 Z556 79) 107),(R u37 (R u1 Z1677 1) 37),Z2792,Z3931⟩,⟨Z932,(R u37 Z1959 37),(R u121 Z2943 121),Z4088⟩⟩,⟨⟨(R u1 Z41 1),(R Z1154 u151 151),(R (R Z2351 u14 14) u42 42),Z3375⟩,⟨(R u79 Z343 79),(R u92 (R Z1444 u91 91) 92),Z2613,Z3706⟩,⟨(R u78 Z651 78),Z1775,Z2823,(R Z3993 u100 100)⟩,⟨Z981,Z2009,(R u57 Z3112 57),(R Z4108 u100 100)⟩⟩,⟨⟨(R u1 Z92 1),Z1214,(R u107 Z2420 107),Z3491⟩,⟨(R u1 Z408 1),(R u96 (R u78 Z1529 78) 96),Z2682,Z3818⟩,⟨(R (R u79 Z772 79) u80 80),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2859,Z4014⟩,⟨(R u92 Z1029 92),Z2047,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4143⟩⟩,⟨⟨Z146,(R u57 Z1242 57),(R Z2482 u110 110),Z3547⟩,⟨(R u106 (R u78 Z492 78) 106),(R u96 Z1583 96),(R u101 (R u85 Z2745 85) 101),Z3909⟩,⟨Z883,(R u101 (R Z1904 u69 69) 101),Z2907,Z4037⟩,⟨(R u85 Z1065 85),(R (R (R u106 (R Z2168 u105 105) 106) u110 110) u122 122),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1112 85),(R u37 Z2278 37),Z3311⟩,⟨(R u78 Z284 78),(R u27 Z1355 27),Z2579,Z3651⟩,⟨Z570,(R u101 (R u65 Z1704 65) 101),Z2796,Z3935⟩,⟨(R u27 Z941 27),(R u37 Z1970 37),(R u121 (R u107 Z3028 107) 121),Z4094⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1168 85),Z2382,Z3412⟩,⟨Z370,(R u21 Z1456 21),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3753⟩,⟨(R u78 Z702 78),(R u107 Z1808 107),Z2832,Z4001⟩,⟨Z992,Z2021,(R u121 Z3132 121),(R Z4112 u100 100)⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1219 96),(R u107 (R u79 Z2426 79) 107),Z3501⟩,⟨(R u65 Z434 65),(R u96 Z1539 96),Z2691,Z3823⟩,⟨Z795,(R u37 Z1880 37),Z2875,Z4020⟩,⟨(R u92 Z1035 92),Z2057,(R (R Z3205 u110 110) u122 122),Z4147⟩⟩,⟨⟨Z151,(R u121 Z1271 121),(R (R Z2487 u80 80) u110 110),Z3598⟩,⟨(R u78 Z502 78),(R u79 Z1595 79),Z2765,Z3913⟩,⟨Z901,(R u37 Z1908 37),Z2911,Z4043⟩,⟨(R u85 Z1073 85),(R u107 Z2205 107),Z3261,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1131 21),(R u37 Z2287 37),Z3321⟩,⟨(R Z296 u69 69),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R Z2589 u122 122),Z3666⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1734 u42 42),Z2803,Z3939⟩,⟨Z946,(R u101 Z1986 101),Z3052,Z4098⟩⟩,⟨⟨(R u65 Z69 65),Z1189,(R (R Z2408 u15 15) u43 43),Z3424⟩,⟨(R Z378 u136 136),(R u85 Z1493 85),Z2644,Z3767⟩,⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R Z1814 u100 100),Z2840,Z4005⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2027,(R u121 Z3144 121),Z4135⟩⟩,⟨⟨(R u65 Z118 65),(R u96 Z1223 96),Z2437,Z3517⟩,⟨(R Z455 u105 105),(R u78 Z1543 78),(R Z2699 u100 100),Z3868⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1890 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4026⟩,⟨(R u21 Z1048 21),(R Z2062 u100 100),(R (R Z3210 u110 110) u122 122),Z4151⟩⟩,⟨⟨Z157,Z1293,(R u121 Z2516 121),Z3608⟩,⟨Z512,(R u96 (R u92 Z1639 92) 96),Z2769,Z3917⟩,⟨Z921,(R Z1931 u166 166),(R u57 Z2926 57),Z4047⟩,⟨(R u21 Z1078 21),(R u107 (R Z2218 u105 105) 107),Z3296,Z4167⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1141 21),(R u101 Z2316 101),Z3327⟩,⟨(R u79 Z331 79),(R u96 (R u92 Z1433 92) 96),Z2594,Z3697⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u106 Z1758 106),Z2812,Z3984⟩,⟨Z959,(R u101 Z1996 101),(R Z3099 u122 122),Z4102⟩⟩,⟨⟨Z88,(R Z1203 u32 32),(R u107 Z2414 107),Z3470⟩,⟨(R Z403 u80 80),Z1518,Z2675,Z3810⟩,⟨(R u79 Z764 79),Z1831,Z2851,Z4009⟩,⟨Z1022,Z2031,Z3166,Z4139⟩⟩,⟨⟨(R u65 Z129 65),Z1227,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3524⟩,⟨(R (R Z481 u14 14) u42 42),(R u27 Z1566 27),(R u37 (R u21 Z2719 21) 37),Z3900⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1895 101),Z2897,Z4031⟩,⟨(R u85 Z1060 85),(R u106 Z2158 106),Z3231,Z4155⟩⟩,⟨⟨Z161,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2548,Z3633⟩,⟨(R u107 Z542 107),(R u96 (R Z1656 u80 80) 96),Z2777,Z3923⟩,⟨Z927,(R u101 Z1937 101),(R u121 Z2936 121),(R Z4080 u100 100)⟩,⟨(R u21 Z1083 21),(R u107 (R u106 Z2250 106) 107),Z3301,(R u21 Z1083 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1108 85),(R u106 Z2261 106),(R u96 Z3308 96)⟩,⟨(R Z192 u100 100),(R u92 Z1325 92),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3644⟩,⟨Z565,(R u37 (R u1 Z1678 1) 37),Z2793,Z3932⟩,⟨Z933,(R u37 Z1960 37),(R (R u121 (R Z2945 u105 105) 121) u122 122),Z4090⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1156 85),(R (R Z2352 u14 14) u42 42),Z3378⟩,⟨(R u79 Z344 79),Z1447,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3742⟩,⟨(R u78 Z654 78),(R Z1786 u43 43),Z2824,(R Z3994 u100 100)⟩,⟨(R Z983 u91 91),Z2011,(R u57 Z3117 57),(R Z4109 u100 100)⟩⟩,⟨⟨(R u1 Z99 1),(R u96 Z1216 96),(R u107 (R u79 Z2421 79) 107),Z3495⟩,⟨(R u1 Z411 1),(R u96 Z1530 96),Z2684,Z3820⟩,⟨(R (R u79 Z773 79) u80 80),(R u37 Z1873 37),Z2862,Z4015⟩,⟨(R u92 Z1030 92),Z2051,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4144⟩⟩,⟨⟨Z148,(R u57 (R u27 Z1248 27) 57),(R (R Z2483 u80 80) u110 110),Z3548⟩,⟨(R u106 Z495 106),(R u96 (R u79 Z1587 79) 96),(R u101 (R u85 Z2746 85) 101),Z3910⟩,⟨Z894,Z1905,Z2908,(R Z4038 u100 100)⟩,⟨(R u85 Z1066 85),(R (R (R u106 Z2169 106) u110 110) u122 122),Z3258,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1128,(R u37 Z2281 37),Z3317⟩,⟨(R u78 Z287 78),(R u27 Z1358 27),Z2583,Z3661⟩,⟨Z576,Z1712,Z2797,Z3936⟩,⟨Z943,(R u37 Z1972 37),(R u121 Z3036 121),Z4095⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1170 85),Z2385,Z3415⟩,⟨Z373,(R u21 Z1462 21),Z2641,Z3754⟩,⟨(R u78 Z705 78),(R u107 Z1809 107),Z2837,Z4002⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2022,(R u121 Z3137 121),(R Z4113 u100 100)⟩⟩,⟨⟨(R u1 Z104 1),Z1220,(R u107 (R u79 Z2427 79) 107),Z3503⟩,⟨(R u65 Z440 65),(R u96 (R u78 Z1540 78) 96),(R Z2696 u100 100),Z3825⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u37 Z1885 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4021⟩,⟨Z1038,(R Z2058 u100 100),(R Z3206 u122 122),Z4148⟩⟩,⟨⟨Z154,(R u121 Z1280 121),Z2488,Z3602⟩,⟨(R u106 (R u78 Z503 78) 106),(R u79 Z1599 79),Z2766,Z3914⟩,⟨Z903,(R u37 Z1910 37),(R u57 Z2923 57),Z4044⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u107 Z2206 107),Z3262,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1132 21),(R u37 Z2290 37),Z3322⟩,⟨Z300,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R Z2591 u122 122),Z3668⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1737 u42 42),Z2804,Z3981⟩,⟨(R u27 Z953 27),(R u101 Z1987 101),(R u92 Z3087 92),Z4099⟩⟩,⟨⟨(R u65 Z70 65),Z1192,(R u107 Z2409 107),Z3445⟩,⟨(R Z379 u136 136),Z1496,Z2645,Z3769⟩,⟨(R (R (R u78 Z721 78) u80 80) u110 110),Z1819,Z2841,Z4006⟩,⟨(R u92 Z1017 92),Z2028,(R u121 Z3150 121),Z4136⟩⟩,⟨⟨(R u65 Z125 65),Z1224,Z2439,Z3519⟩,⟨Z459,(R u78 Z1545 78),Z2700,Z3872⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1891 101),Z2888,Z4027⟩,⟨(R u21 Z1050 21),(R Z2063 u100 100),Z3211,Z4152⟩⟩,⟨⟨Z158,Z1294,Z2537,Z3610⟩,⟨(R u27 Z515 27),(R u96 (R u92 Z1643 92) 96),Z2770,Z3920⟩,⟨Z922,(R u101 Z1932 101),(R u57 Z2927 57),Z4048⟩,⟨(R u21 Z1080 21),(R u107 (R Z2219 u105 105) 107),(R u96 Z3297 96),(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1142 21),(R (R Z2325 u105 105) u110 110),Z3328⟩,⟨(R u79 Z334 79),(R u96 (R u92 Z1437 92) 96),Z2606,Z3701⟩,⟨(R u79 (R u78 Z645 78) 79),(R Z1761 u100 100),Z2813,Z3989⟩,⟨Z968,(R u101 Z1997 101),Z3105,(R Z4105 u100 100)⟩⟩,⟨⟨(R u1 Z89 1),(R Z1206 u32 32),(R u107 (R u79 Z2415 79) 107),Z3473⟩,⟨(R Z404 u80 80),(R (R Z1521 u14 14) u32 32),Z2677,Z3813⟩,⟨(R u79 Z765 79),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2854,Z4010⟩,⟨(R u92 Z1023 92),Z2033,Z3168,Z4140⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1228 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3525⟩,⟨(R (R Z484 u14 14) u42 42),(R u27 Z1571 27),(R u37 (R u21 Z2720 21) 37),Z3901⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1896 101),Z2902,Z4032⟩,⟨(R u85 Z1061 85),(R (R (R u106 (R Z2164 u105 105) 106) u110 110) u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4156⟩⟩,⟨⟨Z164,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2551,Z3635⟩,⟨(R u107 (R u79 Z545 79) 107),Z1659,Z2778,Z3926⟩,⟨Z929,(R u101 Z1938 101),(R u121 Z2938 121),Z4085⟩,⟨(R u21 Z1085 21),(R u107 (R u106 Z2252 106) 107),(R u96 Z3303 96),(R u21 Z1085 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
