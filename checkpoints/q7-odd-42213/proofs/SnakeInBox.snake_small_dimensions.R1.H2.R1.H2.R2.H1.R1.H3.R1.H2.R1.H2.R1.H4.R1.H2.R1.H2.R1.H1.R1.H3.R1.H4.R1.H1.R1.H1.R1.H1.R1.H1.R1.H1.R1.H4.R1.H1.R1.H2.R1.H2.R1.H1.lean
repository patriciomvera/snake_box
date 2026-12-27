import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2755731 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905424130181) (lf 44535120453641) (lf 57731273498665)) (node (node (lf 110512261111943) (lf 15033172003) (lf 110512261111943) (lf 110512261111943)) (lf 11879686309) (lf 14966972615) (lf 679987)) (node (node (lf 46731190542357) (lf 117661166649416) (lf 46731190542357) (lf 46731190542357)) (lf 1387137825643986964) (lf 119311441748167) (lf 3293453)) (node (lf 6107144219) (lf 1441187619047702576) (lf 69825498701903) (lf 3162443))) (node (node (node (lf 1409392645) (lf 85772107743256) (lf 1409392645) (lf 1409392645)) (lf 96218610196615) (lf 119310502109321) (lf 136904835899593)) (node (node (lf 24740957921293) (lf 116559507521576) (lf 24740957921293) (lf 24740957921293)) (lf 12819243183) (lf 15101206735) (lf 17114816731)) (node (node (lf 86321931657349) (lf 123159664394326) (lf 86321931657349) (lf 86321931657349)) (lf 104465551376534) (lf 136903762043081) (lf 3522845)) (node (lf 6936696433977169445004) (lf 811075) (lf 1843297) (lf 3359063))) (node (node (node (lf 4764803079) (lf 16644243480) (lf 4764803079) (lf 4764803079)) (lf 97318121824421) (lf 1794255) (lf 7315693613)) (node (node (lf 9961593105863934074886) (lf 139650057355316) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 97318524493969) (lf 6107619411) (lf 17114718399)) (node (node (lf 1677910023) (lf 15435915366) (lf 1677910023) (lf 1677910023)) (lf 35738221977629) (lf 9150593986187708924056) (lf 3162411)) (node (lf 106113677893777) (lf 125908377215173) (lf 59930162520101) (lf 3424613))) (node (node (node (lf 1122313) (lf 16644276252) (lf 1122313) (lf 1122313)) (lf 1417379) (lf 15906480325) (lf 140203773452495)) (node (node (lf 10134659219) (lf 14228676692) (lf 10134659219) (lf 10134659219)) (lf 3959857203) (lf 119311307530389) (lf 3219847)) (node (lf 153933305790484) (lf 1564735) (lf 9224371956933029675162) (lf 3408193)) (node (lf 1351717) (lf 56630687948871) (lf 61029942616103) (lf 3342703)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (lf 125906229436549) (lf 57729796874249) (lf 136904835916005)) (node (node (lf 92919001325701) (lf 15435874339) (lf 92919001325701) (lf 92919001325701)) (lf 15906218149) (lf 16040714383) (lf 1859795)) (node (node (lf 29139004465157) (lf 13422649416) (lf 29139004465157) (lf 29139004465157)) (lf 103915996881045) (lf 999917878962176198) (lf 3178773)) (node (lf 119859250954395) (lf 175926223028272) (lf 6376087639) (lf 3342667))) (node (node (node (lf 4630683653) (lf 98966247473176) (lf 4630683653) (lf 4630683653)) (lf 127004935774343) (lf 8560226109437932765320) (lf 16712016041)) (node (node (lf 86321394720901) (lf 16644374568) (lf 86321394720901) (lf 86321394720901)) (lf 16040583343) (lf 114912724066449) (lf 25502367852)) (node (node (lf 117108257235077) (lf 139652339056726) (lf 117108257235077) (lf 117108257235077)) (lf 12819341499) (lf 136904298930389) (lf 3178789)) (node (lf 8117414157133615890572) (lf 1859779) (lf 193520556818512) (lf 3490135))) (node (node (node (lf 4765048839) (lf 92369446043676) (lf 4765048839) (lf 4765048839)) (lf 128104447402121) (lf 1053962173398220994) (lf 15906676909)) (node (node (lf 44531361882121) (lf 116561118134336) (lf 44531361882121) (lf 44531361882121)) (lf 11879702673) (lf 14295916691) (lf 17114800353)) (node (node (lf 5838659591) (lf 2031723) (lf 5838659591) (lf 5838659591)) (lf 4362575901) (lf 6376087579) (lf 3326251)) (node (lf 123708011454617) (lf 125907840311429) (lf 13134568226422340206628) (lf 3359079))) (node (node (node (lf 13745036271621) (lf 12080930868) (lf 13745036271621) (lf 13745036271621)) (lf 1532079) (lf 1695823) (lf 1958065)) (node (node (lf 12013723795) (lf 15033983072) (lf 12013723795) (lf 12013723795)) (lf 12550840499) (lf 119311307415701) (lf 3293443)) (node (lf 84122774184073) (lf 69823350956079) (lf 123709890928845) (lf 3522881)) (node (lf 29139809902597) (lf 127007486189767) (lf 13208337187768711561254) (lf 3506547)))) (node (node (node (node (lf 1335443) (lf 98965710602256) (lf 1335443) (lf 1335443)) (lf 8412526037914533249156) (lf 12101532530700077023240) (lf 15638257865)) (node (node (lf 110511187435657) (lf 2031651) (lf 110511187435657) (lf 110511187435657)) (lf 8707709976289488437388) (lf 53331750412305) (lf 16712016089)) (node (node (lf 83418980732527781374738436) (lf 117661971955796) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 846776247694688404) (lf 999917328870719638) (lf 3408153)) (node (lf 1279055281468424212) (lf 12953575585) (lf 8523604055) (lf 3293521))) (node (node (node (lf 11074084997) (lf 109961363914776) (lf 11074084997) (lf 11074084997)) (lf 8486285992611741450374) (lf 745549) (lf 909419)) (node (node (lf 112711552868493) (lf 109963242962996) (lf 112711552868493) (lf 112711552868493)) (lf 26941189333009) (lf 15101206729) (lf 25502253116)) (node (node (lf 117110136348821) (lf 15772418144) (lf 117110136348821) (lf 117110136348821)) (lf 9224227824150620029082) (lf 136903762026649) (lf 3309863)) (node (lf 4228046863) (lf 46734143692805) (lf 15101321377) (lf 3375457))) (node (node (node (lf 11208302727) (lf 13087506460) (lf 11208302727) (lf 11208302727)) (lf 1044931881915957412) (lf 5436448781) (lf 69826438291503)) (node (node (lf 6493974569610265067656) (lf 126456722931776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766673) (lf 8043744303020015894674) (lf 2040033)) (node (node (lf 118207768879239) (lf 17047683198) (lf 118207768879239) (lf 118207768879239)) (lf 106115557187765) (lf 14832853203) (lf 3391797)) (node (lf 303139) (lf 8412670170696942895236) (lf 128108474179749) (lf 3539303))) (node (node (node (lf 22541666230281) (lf 1335363) (lf 22541666230281) (lf 22541666230281)) (lf 1053944579064430754) (lf 6375989319) (lf 1908913)) (node (node (lf 1220629) (lf 15436636262) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 990909030104334484) (lf 3449251)) (node (lf 7969714099905612644488) (lf 12953575611) (lf 1008927827197264028) (lf 3293509)) (node (lf 88253503491431971867082756) (lf 127007083520135) (lf 127008828350631) (lf 3219847)))) (node (node (node (node (lf 872488965) (lf 123154966773776) (lf 872488965) (lf 872488965)) (lf 56627600613383) (lf 114912455614601) (lf 128108608430249)) (node (node (lf 7379454313395251101828) (lf 98967321215016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228243495) (lf 12396576851988690042896) (lf 1007707)) (node (node (lf 117108257235091) (lf 14227955796) (lf 117108257235091) (lf 117108257235091)) (lf 12752142502) (lf 119311441764505) (lf 3522841)) (node (lf 103914654638235) (lf 1597507) (lf 140202833862871) (lf 3424597))) (node (node (node (lf 13221798021) (lf 125354526933016) (lf 13221798021) (lf 13221798021)) (lf 10920940892388331929636) (lf 1679555) (lf 1925347)) (node (node (lf 3154255887) (lf 125356405981236) (lf 3154255887) (lf 3154255887)) (lf 35737416605713) (lf 1728595) (lf 1720444884832075838)) (node (node (lf 7822230220957683957892) (lf 15301697636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 33539064504349) (lf 136903761928345) (lf 3424553)) (node (lf 1288081174635397134) (lf 97926090784102505085681668) (lf 6913040483) (lf 3514795))) (node (node (node (lf 13355835527) (lf 123155772080156) (lf 13355835527) (lf 13355835527)) (lf 876591) (lf 14027432133) (lf 17114718439)) (node (node (lf 7674638256168252833928) (lf 139650862661696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460905) (lf 1531270608053633044) (lf 139654621561024)) (node (lf 963853893275631750) (lf 106115557138589) (lf 16846151899) (lf 3522869)) (node (lf 1351843) (lf 56630151028807) (lf 1044961022799544484) (lf 3211631))) (node (node (node (lf 84122371432583) (lf 14227767331) (lf 84122371432583) (lf 84122371432583)) (lf 7315267629) (lf 100949364644900102929432590) (lf 1007699)) (node (node (lf 29139004465171) (lf 2031811) (lf 29139004465171) (lf 29139004465171)) (lf 33538661720085) (lf 1540282755446358038) (lf 3358983)) (node (lf 972865490711117960) (lf 17114325167) (lf 6510338139) (lf 3408201)) (node (lf 95119098552453) (lf 7896134315035445444742) (lf 1044962122311188646) (lf 3441021))))) (node (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (lf 99517413499013) (lf 57729796874309) (lf 57731273269289)) (node (node (lf 84122371432581) (lf 15033720928) (lf 84122371432581) (lf 84122371432581)) (lf 12685025453) (lf 16040714439) (lf 1666398938913718322)) (node (node (lf 29138736029701) (lf 123158724870216) (lf 29138736029701) (lf 29138736029701)) (lf 11363464594523139899412) (lf 119311441748119) (lf 3326221)) (node (lf 102814874558611) (lf 1441187619047702576) (lf 6510338127) (lf 3195211))) (node (node (node (lf 2483134469) (lf 10200834072) (lf 2483134469) (lf 2483134469)) (lf 127005338443943) (lf 128107668971721) (lf 136904835899561)) (node (node (lf 42333143965709) (lf 117659019165736) (lf 42333143965709) (lf 42333143965709)) (lf 12819226791) (lf 14027448465) (lf 17114816699)) (node (node (lf 99516339658901) (lf 14362173526) (lf 99516339658901) (lf 99516339658901)) (lf 1531963) (lf 119311441666201) (lf 3359007)) (node (lf 8117414157133615939732) (lf 1614019) (lf 193520556818512) (lf 3408215))) (node (node (node (lf 2617368583) (lf 139648178307096) (lf 2617368583) (lf 2617368583)) (lf 92919941079177) (lf 1925327) (lf 7315497005)) (node (node (lf 96216999387271) (lf 12885450816) (lf 96216999387271) (lf 96216999387271)) (lf 11879702697) (lf 5839151123) (lf 17114587327)) (node (node (lf 5838675991) (lf 15772467302) (lf 5838675991) (lf 5838675991)) (lf 4362575925) (lf 1794139) (lf 3195179)) (node (lf 123705863938193) (lf 117111478853765) (lf 59930430971973) (lf 3457381))) (node (node (node (lf 22541666164743) (lf 139648446742556) (lf 22541666164743) (lf 22541666164743)) (lf 1532077) (lf 13758931085) (lf 9372022478413690945710)) (node (node (lf 12013707411) (lf 14362001475) (lf 12013707411) (lf 12013707411)) (lf 3557187603) (lf 117112149942421) (lf 3227907)) (node (lf 1261021641035644936) (lf 4362592315) (lf 123709890978005) (lf 3440961)) (node (lf 29140078370853) (lf 56630687883271) (lf 61029808365639) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 83572547584016) (lf 1204359) (lf 1204359)) (lf 6641602578041397330052) (lf 12101532530700077023300) (lf 128108608659657)) (node (node (lf 110511187370117) (lf 15436374118) (lf 110511187370117) (lf 110511187370117)) (lf 12684992653) (lf 1712209) (lf 1859763)) (node (node (lf 46732801187861) (lf 15772221512) (lf 46732801187861) (lf 46732801187861)) (lf 103366241173668) (lf 999917878962176150) (lf 3277077)) (node (lf 119859250946194) (lf 175926223011888) (lf 8523604059) (lf 3359055))) (node (node (node (lf 4630814725) (lf 105563317338136) (lf 4630814725) (lf 4630814725)) (lf 11745419399) (lf 8560262138234951729288) (lf 15638012073)) (node (node (lf 95117487743109) (lf 139649252048936) (lf 95117487743109) (lf 95117487743109)) (lf 8781505959783715618958) (lf 15101206733) (lf 208915397443644)) (node (node (lf 117110136316053) (lf 125359358771296) (lf 117110136316053) (lf 117110136316053)) (lf 16845873339) (lf 123709622493337) (lf 3227941)) (node (lf 4228079639) (lf 1613893) (lf 193520556818512) (lf 3539287))) (node (node (node (lf 79187223900077411688054791) (lf 98966515908636) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 97318121808009) (lf 1679437) (lf 1067481769849749676)) (node (node (lf 44533509398541) (lf 117660629778496) (lf 44533509398541) (lf 44533509398541)) (lf 106114751766697) (lf 14698602707) (lf 17114800321)) (node (node (lf 10268893331) (lf 2031851) (lf 10268893331) (lf 10268893331)) (lf 4094074925) (lf 6107586587) (lf 3211569)) (node (lf 1008911880453062800) (lf 125908377182341) (lf 13134550210374361710628) (lf 3408231))) (node (node (node (lf 22541666164741) (lf 12885426211) (lf 22541666164741) (lf 22541666164741)) (lf 1925295) (lf 5436465223) (lf 1941713)) (node (node (lf 14161207443) (lf 15301640259) (lf 14161207443) (lf 14161207443)) (lf 12148170899) (lf 990910679573217476) (lf 3326211)) (node (lf 119307280507029) (lf 8523358271) (lf 123709890928797) (lf 3547567)) (node (lf 55528894308389) (lf 113812943986823) (lf 13208364209916567142438) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 105562780467216) (lf 1597587) (lf 1597587)) (lf 8412526040113556504708) (lf 12101532530700077006856) (lf 15638257833)) (node (node (lf 110512261243017) (lf 2031779) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 53331750395977) (lf 16712007896)) (node (node (lf 83418980840616371454885892) (lf 123159530176596) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 103366241058964) (lf 123709622509781) (lf 3424537)) (node (lf 1279055281468424204) (lf 106115557105825) (lf 8523604047) (lf 3342673))) (node (node (node (lf 13221568645) (lf 116558433779736) (lf 13221568645) (lf 13221568645)) (lf 1384489) (lf 745551) (lf 1007723)) (node (node (lf 95118293049477) (lf 116560312827956) (lf 95118293049477) (lf 95118293049477)) (lf 35737416622097) (lf 123709085524113) (lf 2089087)) (node (node (lf 117110136283269) (lf 16644833376) (lf 117110136283269) (lf 117110136283269)) (lf 1548349) (lf 136904298930377) (lf 3326247)) (node (lf 6375858199) (lf 55530236715013) (lf 15101272273) (lf 3408225))) (node (node (node (lf 13355786375) (lf 109961632350236) (lf 13355786375) (lf 13355786375)) (lf 1044928033423917192) (lf 7315497029) (lf 61029808201775)) (node (node (lf 7674638247921714299016) (lf 12885778496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12953460909) (lf 1744981) (lf 2040001)) (node (lf 14429659287) (lf 106115557187741) (lf 16846135515) (lf 3424565)) (node (lf 319523) (lf 8412670172895966150788) (lf 130307497435301) (lf 3178861))) (node (node (node (lf 40133852274697) (lf 1597603) (lf 40133852274697) (lf 40133852274697)) (lf 1417261) (lf 7449731143) (lf 1712305)) (node (node (lf 15944596496403) (lf 1925187) (lf 15944596496403) (lf 15944596496403)) (lf 1482805) (lf 990910679573102740) (lf 3482023)) (node (lf 972865490711134356) (lf 12953575599) (lf 1826911) (lf 3342661)) (node (lf 88255274378863047984037892) (lf 127008023109831) (lf 131407143297191) (lf 3375485)))) (node (node (node (node (lf 1409359877) (lf 15771762704) (lf 1409359877) (lf 1409359877)) (lf 10846892702916925472774) (lf 119310502125705) (lf 16712016101)) (node (node (lf 7379454317793297612932) (lf 105564391079976) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7449468967) (lf 12396644407632502292496) (lf 1007675)) (node (node (lf 99516339626131) (lf 15772319828) (lf 99516339626131) (lf 99516339626131)) (lf 12752142486) (lf 123709622509769) (lf 3391773)) (node (lf 103914386186381) (lf 565315) (lf 140202699612375) (lf 3473749))) (node (node (node (lf 7231862348606289805445) (lf 126454038577176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920940888539839889416) (lf 1794253) (lf 2056427)) (node (node (lf 5301739535) (lf 126455917625396) (lf 5301739535) (lf 5301739535)) (lf 35737416572945) (lf 5839167571) (lf 1720444884831944766)) (node (node (lf 1237015) (lf 15772450916) (lf 1237015) (lf 1237015)) (lf 4094124085) (lf 9150593986187843240136) (lf 3457321)) (node (lf 88521223381137) (lf 97926681079912863791333380) (lf 15504023779) (lf 3539297))) (node (node (node (lf 11208417415) (lf 125354795368476) (lf 11208417415) (lf 11208417415)) (lf 876603) (lf 14832771277) (lf 16040911055)) (node (node (lf 1543675923) (lf 13422362691) (lf 1543675923) (lf 1543675923)) (lf 11879653521) (lf 1531270608053633044) (lf 3162371)) (node (lf 1253401) (lf 106115557073053) (lf 14967070875) (lf 3359035)) (node (lf 1368227) (lf 56630687899719) (lf 1062975421309026468) (lf 3244399))) (node (node (node (lf 92918464454791) (lf 14228414548) (lf 92918464454791) (lf 92918464454791)) (lf 7315234853) (lf 14027448519) (lf 1007667)) (node (node (lf 46732801122323) (lf 17046683715) (lf 46732801122323) (lf 46732801122323)) (lf 11363464594523139899412) (lf 1540278906820018198) (lf 3383707)) (node (lf 1269787) (lf 1144019871287689390) (lf 53332690001999) (lf 3424585)) (node (lf 125905692598437) (lf 8486430125394151096454) (lf 1071984270166769830) (lf 3506557))))) (node (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (lf 125906229502117) (lf 44535120437257) (lf 57731139051561)) (node (node (lf 92918464454789) (lf 15301640227) (lf 92918464454789) (lf 92918464454789)) (lf 12684992677) (lf 13893165199) (lf 2056419)) (node (node (lf 46730922074117) (lf 125357748158536) (lf 46730922074117) (lf 46730922074117)) (lf 1387141674136010772) (lf 122610110881991) (lf 3293455)) (node (lf 120407060603027) (lf 175926223028284) (lf 8523620447) (lf 3244363))) (node (node (node (lf 4630618117) (lf 10939990040) (lf 4630618117) (lf 4630618117)) (lf 11342766215) (lf 8560262142083443769540) (lf 128108474212521)) (node (node (lf 9887797121270329483268) (lf 123156577386536) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11745419407) (lf 123709085556937) (lf 16846119099)) (node (node (lf 117108525703317) (lf 15772336214) (lf 117108525703317) (lf 117108525703317)) (lf 4228358203) (lf 136903762043033) (lf 3408159)) (node (lf 8117414157133615939724) (lf 1630403) (lf 193520556818512) (lf 3424599))) (node (node (node (lf 2617434119) (lf 10469269532) (lf 2617434119) (lf 2617434119)) (lf 128104447402149) (lf 1794243) (lf 13429720636300764741676)) (node (node (lf 113811198713999) (lf 13087801408) (lf 113811198713999) (lf 113811198713999)) (lf 106114751783057) (lf 14430150867) (lf 1148555359906676926)) (node (node (lf 47830433718279) (lf 16644882534) (lf 47830433718279) (lf 47830433718279)) (lf 35738221912093) (lf 6376087635) (lf 3244331)) (node (lf 106113677861009) (lf 125907571875973) (lf 59930162274341) (lf 3506533))) (node (node (node (lf 40133852209159) (lf 11274616867) (lf 40133852209159) (lf 40133852209159)) (lf 1925293) (lf 15906480269) (lf 1958125)) (node (node (lf 14161191059) (lf 14362894422) (lf 14161191059) (lf 14161191059)) (lf 11289668610479358230546) (lf 121510599237829) (lf 3252619)) (node (lf 153933305790472) (lf 69823350956091) (lf 123709890977949) (lf 3473729)) (node (lf 24741763391493) (lf 98531217821735768159698950) (lf 13208364209916567371846) (lf 3359091)))) (node (node (node (node (lf 1335431) (lf 85771570872336) (lf 1335431) (lf 1335431)) (lf 8412526040113757855906) (lf 12101424440460528091144) (lf 128108608659625)) (node (node (lf 110512261111941) (lf 1925155) (lf 110512261111941) (lf 110512261111941)) (lf 15906349229) (lf 53331750412361) (lf 1728691)) (node (node (lf 46732801122309) (lf 16644636744) (lf 46732801122309) (lf 46732801122309)) (lf 103366241173652) (lf 972895731106496662) (lf 3293461)) (node (lf 1286173) (lf 12953575613) (lf 69825364418639) (lf 3178833))) (node (node (node (lf 9463472261) (lf 10201096216) (lf 9463472261) (lf 9463472261)) (lf 15503581351) (lf 8560262142083443769480) (lf 136904835670185)) (node (node (lf 95118293082253) (lf 105565196386356) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 123709085556881) (lf 25502367804)) (node (node (lf 99516339626117) (lf 126458870415456) (lf 99516339626117) (lf 99516339626117)) (lf 12819325083) (lf 136903762026697) (lf 3309861)) (node (lf 6375563287) (lf 46734412161093) (lf 23623114832) (lf 3391835))) (node (node (node (lf 9597689991) (lf 105563585773596) (lf 9597689991) (lf 9597689991)) (lf 128104447385737) (lf 5436448837) (lf 1957999)) (node (node (lf 10035389073414974177288) (lf 123158187999296) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 97318390276241) (lf 14430134419) (lf 2089185)) (node (node (lf 118207768879251) (lf 17046683755) (lf 118207768879251) (lf 118207768879251)) (lf 4094074909) (lf 12765696389844703002650) (lf 3277107)) (node (lf 1008911880453030032) (lf 7822338331541218279556) (lf 128108474425509) (lf 3424615))) (node (node (node (lf 40133852209157) (lf 12886237248) (lf 40133852209157) (lf 40133852209157)) (lf 1532067) (lf 6376005711) (lf 1941681)) (node (node (lf 14161240211) (lf 15302418532) (lf 14161240211) (lf 14161240211)) (lf 1532083) (lf 990910679573217428) (lf 3350935)) (node (lf 119307280490633) (lf 8523341883) (lf 123709890863261) (lf 3178821)) (node (lf 55528088969221) (lf 127008023060679) (lf 128108608643239) (lf 3449251)))) (node (node (node (node (lf 873787397950718084) (lf 9664225296) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 128106595147973) (lf 136904835915977)) (node (node (lf 6198790635083801870468) (lf 17046683683) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719399) (lf 53331750395921) (lf 2056315)) (node (node (lf 86321931657363) (lf 125358553464916) (lf 86321931657363) (lf 86321931657363)) (lf 12819259559) (lf 119311441764553) (lf 3473689)) (node (lf 1279055281468375052) (lf 12953559201) (lf 123710025195735) (lf 3375445))) (node (node (node (lf 11074183301) (lf 117657945423896) (lf 11074183301) (lf 11074183301)) (lf 22542605918217) (lf 12175328519692063703106) (lf 1941739)) (node (node (lf 918828892453707908) (lf 117659824472116) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416605737) (lf 14027399313) (lf 69826438225983)) (node (node (lf 6641530511650192507012) (lf 139653010145376) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35738222026805) (lf 123709622395033) (lf 3375401)) (node (lf 1288081172219478030) (lf 55531042086981) (lf 8302034753247350751392) (lf 3440993))) (node (node (node (lf 10134610055) (lf 116558702215196) (lf 10134610055) (lf 10134610055)) (lf 1044931881915957384) (lf 5167947789) (lf 13503516619794991923246)) (node (node (lf 7674638256168252850316) (lf 15772155968) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686289) (lf 186922681647172) (lf 16711950529)) (node (lf 14429642899) (lf 103916399665309) (lf 14832853147) (lf 3473717)) (node (lf 417827) (lf 1630279) (lf 1062977070778040516) (lf 3244397))) (node (node (node (lf 40134926016521) (lf 13422362659) (lf 40134926016521) (lf 40134926016521)) (lf 3288703013) (lf 7449862223) (lf 1071986469257216176)) (node (node (lf 29138736029715) (lf 1925315) (lf 29138736029715) (lf 29138736029715)) (lf 33538661834773) (lf 1761367) (lf 3514795)) (node (lf 972861642219094152) (lf 17114341567) (lf 53332690034775) (lf 3342663)) (node (lf 88255274414894044026257412) (lf 118211393151111) (lf 1071984270166999238) (lf 3391869)))) (node (node (node (node (lf 2483101701) (lf 16644177936) (lf 2483101701) (lf 2483101701)) (lf 10847144907794593103878) (lf 119311039013061) (lf 15638241481)) (node (node (lf 1155085) (lf 11274838056) (lf 1155085) (lf 1155085)) (lf 7449600047) (lf 123709085573321) (lf 8523833435)) (node (node (lf 117108525670547) (lf 16644735060) (lf 117108525670547) (lf 117108525670547)) (lf 11946737814) (lf 136904298930391) (lf 3440925)) (node (lf 88521223348365) (lf 581699) (lf 140202699579599) (lf 3490133))) (node (node (node (lf 1105927) (lf 10201423896) (lf 1105927) (lf 1105927)) (lf 10920940892388331929608) (lf 1925325) (lf 1941613)) (node (node (lf 5301723143) (lf 15772057652) (lf 5301723143) (lf 5301723143)) (lf 11215841098488869093392) (lf 6107603027) (lf 1720444884026638398)) (node (node (lf 1677910035) (lf 16644866148) (lf 1677910035) (lf 1677910035)) (lf 4094124061) (lf 8265118743802991411352) (lf 3506473)) (node (lf 106113677893785) (lf 117111747322053) (lf 8634112179769926238370) (lf 3375461))) (node (node (node (lf 13355901063) (lf 126454307012636) (lf 13355901063) (lf 13355901063)) (lf 10994736881380318609442) (lf 15906513101) (lf 16040911023)) (node (node (lf 1812111379) (lf 13423370312) (lf 1812111379) (lf 1812111379)) (lf 12953460881) (lf 186922681532436) (lf 3187075)) (node (lf 1261021641035644936) (lf 103915996946589) (lf 14698569883) (lf 3350935)) (node (lf 1466531) (lf 47833655336967) (lf 1062977070777794724) (lf 3285391))) (node (node (node (lf 92919001325703) (lf 14362001443) (lf 92919001325703) (lf 92919001325703)) (lf 7315365933) (lf 14966989007) (lf 811091)) (node (node (lf 15944596496389) (lf 17047249022) (lf 15944596496389) (lf 15944596496389)) (lf 1387141674136125476) (lf 1540282755446259734) (lf 3178765)) (node (lf 1946378259) (lf 1581121) (lf 69825498701911) (lf 3457353)) (node (lf 99517145063557) (lf 8486466157489704943750) (lf 1908841) (lf 3539325))))) (node (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (lf 125905692565637) (lf 57729259970569) (lf 15638257893)) (node (node (lf 110510650499205) (lf 15302156388) (lf 110510650499205) (lf 110510650499205)) (lf 11611185293) (lf 14966972559) (lf 2056371)) (node (node (lf 46732801155093) (lf 126457259802696) (lf 46732801155093) (lf 46732801155093)) (lf 103915996995749) (lf 119311441649815) (lf 3522833)) (node (lf 120409073885339) (lf 1441187619047702576) (lf 69825364451415) (lf 3293515))) (node (node (node (lf 2483200005) (lf 92369177608216) (lf 2483200005) (lf 2483200005)) (lf 15503532199) (lf 7969930299079227113608) (lf 16712016073)) (node (node (lf 9887797121271134789636) (lf 15771959336) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040452263) (lf 14027432137) (lf 1144052309766652090)) (node (node (lf 99516071190661) (lf 16644751446) (lf 99516071190661) (lf 99516071190661)) (lf 94905178124558541550665754) (lf 123709622493385) (lf 3522847)) (node (lf 8117414155484147122316) (lf 1728707) (lf 23623114846) (lf 3473751))) (node (node (node (lf 4764917767) (lf 10940022812) (lf 4764917767) (lf 4764917767)) (lf 128104984289447) (lf 1925339) (lf 15906676941)) (node (node (lf 113261375774854) (lf 109964048269376) (lf 113261375774854) (lf 113261375774854)) (lf 12953460911) (lf 14698586323) (lf 2089209)) (node (node (lf 5838659603) (lf 139653412798566) (lf 5838659603) (lf 5838659603)) (lf 4362575917) (lf 8255168603) (lf 3309867)) (node (lf 123705863905425) (lf 125908377247941) (lf 13134568226422340206660) (lf 3539301))) (node (node (node (lf 40134925950983) (lf 12080021539) (lf 40134925950983) (lf 40134925950983)) (lf 1433763) (lf 8707854109071898083468) (lf 1958097)) (node (node (lf 10403111059) (lf 15033172035) (lf 10403111059) (lf 10403111059)) (lf 1482931) (lf 121510599237781) (lf 3260675)) (node (lf 153933305774088) (lf 4362592303) (lf 121510733455517) (lf 3506497)) (node (lf 55528357437477) (lf 118211393167559) (lf 13208364209916567371814) (lf 3391859)))) (node (node (node (node (lf 1597575) (lf 9663963152) (lf 1597575) (lf 1597575)) (lf 8412490009117514285188) (lf 12101532526851584983048) (lf 16712016103)) (node (node (lf 92919001391241) (lf 1925283) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 44535523123217) (lf 137454121795762)) (node (node (lf 83417800140907063963435012) (lf 139651399532616) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 99517749035156) (lf 999917878962077846) (lf 3375385)) (node (lf 33537050976269) (lf 12953575601) (lf 6376054863) (lf 3244369))) (node (node (node (lf 10000343173) (lf 13087473688) (lf 10000343173) (lf 10000343173)) (lf 15503515783) (lf 8560262142083443753096) (lf 893035)) (node (node (lf 112710479126669) (lf 12080144436) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622121) (lf 14027432081) (lf 208915397443644)) (node (node (lf 117108525670533) (lf 15033262176) (lf 117108525670533) (lf 117108525670533)) (lf 16845889723) (lf 119311307448473) (lf 3211559)) (node (lf 6375858203) (lf 55531042054213) (lf 15101321437) (lf 3318163))) (node (node (node (lf 10134560903) (lf 10469531676) (lf 10134560903) (lf 10134560903)) (lf 792726454291169416) (lf 7315529805) (lf 69826438291535)) (node (node (lf 10035389090457605750792) (lf 125357211287616) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 11879686313) (lf 14698569875) (lf 2089153)) (node (node (lf 10268893319) (lf 17047576702) (lf 10268893319) (lf 10268893319)) (lf 4094009373) (lf 14967087323) (lf 3375413)) (node (lf 1335331) (lf 8412634141899923931268) (lf 130307497681061) (lf 3457383))) (node (node (node (lf 40134925950981) (lf 1597475) (lf 40134925950981) (lf 40134925950981)) (lf 1925307) (lf 7449747535) (lf 1908945)) (node (node (lf 7748434236364146507923) (lf 15435874371) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466515) (lf 972894631594852500) (lf 3416479)) (node (lf 720660063086346376) (lf 8523341871) (lf 121510330736797) (lf 3227973)) (node (lf 55528894341157) (lf 118210990497927) (lf 128108608413863) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 117657408552976) (lf 1089541) (lf 1089541)) (lf 56628003282983) (lf 119311039013063) (lf 136904835915945)) (node (node (lf 7379382255801213173892) (lf 17046986878) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228259887) (lf 53331750363153) (lf 1040507)) (node (node (lf 99516071190675) (lf 126458065109076) (lf 99516071190675) (lf 99516071190675)) (lf 12819161239) (lf 136903762043093) (lf 3490073)) (node (lf 88521223397517) (lf 869299194305052832) (lf 123710025162959) (lf 3391829))) (node (node (node (lf 13221666949) (lf 123155503644696) (lf 13221666949) (lf 13221666949)) (lf 10920688686960707141640) (lf 1695949) (lf 1958123)) (node (node (lf 1140973575) (lf 123157382692916) (lf 1140973575) (lf 1140973575)) (lf 26941055115281) (lf 15101206673) (lf 1720444884832075870)) (node (node (lf 7822122132367603810436) (lf 126459138850916) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4362575931) (lf 136904298930329) (lf 3408169)) (node (lf 1288081174635429910) (lf 55531042021381) (lf 1859683) (lf 3490145))) (node (node (node (lf 11208351879) (lf 117658213859356) (lf 11208351879) (lf 11208351879)) (lf 1044931881915941000) (lf 7315496973) (lf 13503584176538449985582)) (node (node (lf 7674638256168252850312) (lf 16644571200) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751733905) (lf 186922681647124) (lf 1843393)) (node (lf 14429642887) (lf 106115557138605) (lf 14967070931) (lf 3506485)) (node (lf 811043) (lf 47834058006599) (lf 1062977070778040484) (lf 3309933))) (node (node (node (lf 40134926082057) (lf 13423108168) (lf 40134926082057) (lf 40134926082057)) (lf 4094042157) (lf 7449731087) (lf 1007715)) (node (node (lf 46730922074131) (lf 2031683) (lf 46730922074131) (lf 46730922074131)) (lf 29140480991253) (lf 1540282755446358086) (lf 3547567)) (node (lf 972865490711134344) (lf 17114325179) (lf 69825498701915) (lf 3375433)) (node (lf 99517413531813) (lf 127008023044231) (lf 1071984270166999206) (lf 3416479)))) (node (node (node (node (lf 4630585349) (lf 139647641436176) (lf 4630585349) (lf 4630585349)) (lf 11745435815) (lf 128107668906181) (lf 15638241449)) (node (node (lf 15944059559941) (lf 109962437656616) (lf 15944059559941) (lf 15944059559941)) (lf 11879702695) (lf 14027448521) (lf 8523833403)) (node (node (lf 117110136283283) (lf 139652204838996) (lf 117110136283283) (lf 117110136283283)) (lf 12752044182) (lf 123709622509721) (lf 3490077)) (node (lf 121508719763613) (lf 680003) (lf 1144037465621479630) (lf 3539285))) (node (node (node (lf 1543577607) (lf 15771828248) (lf 1543577607) (lf 1543577607)) (lf 10920940892388331913224) (lf 1695939) (lf 7315693645)) (node (node (lf 5301985295) (lf 16644472884) (lf 5301985295) (lf 5301985295)) (lf 106114751783081) (lf 5704933395) (lf 17114816703)) (node (node (lf 47830433718291) (lf 139653278580836) (lf 47830433718291) (lf 47830433718291)) (lf 35738221977645) (lf 9150593986187843141784) (lf 3522857)) (node (lf 123705863938201) (lf 125907840344261) (lf 1876069) (lf 3391845))) (node (node (node (lf 13356032135) (lf 10469859356) (lf 13356032135) (lf 13356032135)) (lf 1433773) (lf 14832738501) (lf 17114718383)) (node (node (lf 5570224147) (lf 14227767363) (lf 5570224147) (lf 5570224147)) (lf 1466419) (lf 119311307530437) (lf 3195139)) (node (lf 1261021641035644936) (lf 864795044787617948) (lf 16846119067) (lf 3375425)) (node (lf 1859747) (lf 56629748359175) (lf 1892455) (lf 3309935))) (node (node (node (lf 110511187370119) (lf 14362632278) (lf 110511187370119) (lf 110511187370119)) (lf 7315234829) (lf 14027448463) (lf 811059)) (node (node (lf 29139004497941) (lf 116561655005256) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674136125460) (lf 12617996332616565440534) (lf 3244301)) (node (lf 3959660571) (lf 35738356260913) (lf 6510338135) (lf 3490121)) (node (lf 125906229469349) (lf 1646665) (lf 57731273498697) (lf 3359103))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ed24a9c3db09ed 0x255e38989558fda 0xb9c18d49598b4e 0x4b40fe831292b7) (w 0x257e34b86ba92bb 0x6824b0c4bb09f1 0x13524b1c285050e 0x1aea4b2c6a90cf2)) (q (w 0x1fdc3df49678cf2 0x1bec3d084fc92d3 0x15fc4b5c1650e1e 0x25be2bf84fc92db) (w 0x1e824b8c59d0a11 0x25d63bb89739002 0x1ecc4bbc7f70fe9 0x169c4bdc6a912f3))) (q (q (w 0x69a4bfc63f12fb 0x24c0c46308be 0x17da4c1c06300d6 0x25cc38749858d16) (w 0x262634084f8930f 0x13b401b811d0029 0x12ec26b498b89d6 0x45c0938014931b)) (q (w 0x264640087fe931f 0x1ab435d89938fe6 0x143a4cac6970b22 0x13ba4cbc59707ce) (w 0x266e09989998786 0x25ba4cec0ff05fd 0x16e42f2499f8286 0x231c29688c89343)))) (q (q (q (w 0x14e447f49a391ae 0x14bc48e49a58a62 0x20ca4d2c9a5121a 0x269442088310a5a) (w 0x14e429b8902934b 0x24cc29a890c934f 0x14cc41b49a7934e 0x26a64d388411062)) (q (w 0x1e5238dc7f70e35 0x26b63d089ab9002 0x6543a987ed0e39 0x1fdc3b042fb85f6) (w 0x26c63f88782935f 0x1ffc4d9c8010f61 0x1a0a4dbc5ab136b 0x1d4a3f2c6fb0fca))) (q (q (w 0x1f8c3d349b98fda 0x19f42e549bb8f9e 0x26fe3fb8796937b 0x18942ea49c18f66) (w 0x26ce4d987a09387 0x1d9c4e2c7b90f6d 0x27264d78750938f 0x14324e5c7b30b51)) (q (w 0x1fb43cc49cd87da 0x65426d871d139f 0x274e33c86b693a3 0x1eca4eac7fb0d59) (w 0xef427549d78fee 0x7fc49d827093b3 0x143a4edc1d903ee 0x20043af49dd87de))))) (q (q (q (q (w 0x278640087f293bf 0x21524f1c1f704e1 0x9c2425c84b0256 0xef427949e58596) (w 0x22fc095891c93cf 0x1c7e37a871e93d3 0x27ae460812b123d 0x10d43a387af0f0d)) (q (w 0x89418e49ed84ba 0x27c6175830c93df 0x47c00a49f3823e 0x27de316869293eb) (w 0xc4a4fcc3ef0029 0xd8418d49fb83ee 0x974376874893fb 0x27fe26284ec8e93))) (q (q (w 0xc7a500c3750635 0xbbc18d4a03844a 0x281e33f85ca940b 0x212c09181251165) (w 0x159c2b784489097 0x282e173830c9413 0x283621584590859 0x1d42507c28104e1)) (q (w 0x23e400a4a118fee 0x1ee43ab48f99126 0x13641808a138f3a 0x148c29c8926942b) (w 0x24342928900942f 0x1f8c3cd4a17942e 0x286e26c8a198f86 0x27042d64a1d8b96)))) (q (q (q (w 0x15bc08e84f2943f 0xbbc00a4a21877a 0x289611385fa9447 0x9c2513c21f063d) (w 0x277c3ff4a2986ee 0x1372516c3891457 0x1ee43ce4a1f943e 0x27e61d289f8945f)) (q (w 0x1f22518c2d904ad 0x28d63de8a339002 0xc7251bc69d0d75 0x1a0426c4a398d1a) (w 0x1d1e3a3825c9477 0x8a630c822904a9 0x89c1f88a230639 0x133c0c285609447))) (q (q (w 0x1ffc4b384f88ac3 0xc7251ec6fb0f42 0x5251fc1db03ba 0x952520c14f0296) (w 0x2902521c62b05b2 0x26e43fc4a4191fa 0xd3435682ff148b 0x28244c54a4781fe)) (q (w 0x28263f687f89317 0xc14524ca450d59 0x27d609989f49497 0x1a3a526c6c71251) (w 0x4bc2794a4f8aa6 0x112400a856f077a 0x29464c584c70992 0x2932529c56f13cd)))))) (q (q (q (q (q (w 0x5da52ac6ad0d2e 0x1b4c4654a578122 0x296e31e867494b3 0x1aaa52ec5d71229) (w 0x1b1c48f49939326 0x2986363884294bf 0xe5a531c6d31191 0x1fd2532c2a3053e)) (q (w 0x299e1c289af935e 0x5d2534c7f70e6d 0x4840bc4a6b81e2 0x1ce43f6876294db) (w 0x29c61e085d894df 0x10ba539c6a50d1d 0x29de1de8a75894e 0xbfa53cc52d0d25))) (q (q (w 0x17bc53c4a7b8d02 0xdc070801494fb 0x156427584ed0a16 0x1f6253fc4c50aa6) (w 0x26c632a84351362 0xe941fc84c51315 0x1e924c5c05f03b6 0x2a0e4028a818fda)) (q (w 0xe22542c5ef0d25 0x1fb43bd4a8786d6 0x1044545c7b51513 0x972547c5ab151b) (w 0x1b8a548c36d06de 0x43a28a938fd6 0x2a5e2ea8838952b 0x257a54cc7ed0e71)))) (q (q (q (w 0x1bec3ff8a9b86d6 0x15f41ea840b0eee 0x201454d4a9d906a 0x2a4c3c24a9b8afa) (w 0x37c549c4350002 0x13f4033806f0982 0x1dec3d2840f09ee 0x2a742498a9b0de2)) (q (w 0x20b441e882307aa 0x195254ec8350afa 0x1a5c4af86b706d2 0x208c0a48000953f) (w 0x18f43554aa1905a 0x2a84015823a9547 0x10d43c286e50dc6 0x13dc27e84c101be))) (q (q (w 0x2a6c37887390f4a 0x20f410a8493080a 0x2a6a015c57d105a 0x2a9600f84111512) (w 0x114c37d87f30d51 0x1e1454f84350ffe 0x1b8c37086e50fb2 0x130406f8aa10dbe)) (q (w 0x2a9e34b882d107a 0x2aa63d286f11535 0x2aa427b8aa709f9 0xf5454e802b154a) (w 0x8da015c8350afa 0x16ac3da86f10e72 0x65c0774a9d8576 0x34c08f82eb016a))))) (q (q (q (q (w 0x5404d820b01ae 0x2a744058aa7002e 0x19b40f084b90276 0x176427b84fd0c92) (w 0xeac2038aa90baa 0x8540ed83d5074a 0x181441c857d00be 0x2a7a0cbc831104e)) (q (w 0x1b7c37087d9136e 0x37c27b44078002 0x13f4033806f080e 0x1bc43bd87a5081a) (w 0x208c1ea81971536 0x15f4418882d107a 0xcbc353406f904e 0x65e177868f0636))) (q (q (w 0x1b8c5508017002a 0x4ec21a87850dca 0x13f425c84c10986 0x2a6c37887a509ee) (w 0x209c015806f0926 0x20f441f81db07aa 0x110421b8831105a 0xfe423d848508d2)) (q (w 0x15f4359805f074a 0x1b4c4158227106a 0x29f454285170bbe 0x168a015c5ef0be2) (w 0x1fd4356406f92f6 0x25e435644078dde 0xc3a413c5ad1017 0x1fac3c2497b93c6)))) (q (q (q (w 0x2a16173830e93c7 0x13da015c02b14c1 0x18f454b4a9b8afa 0x135435483ab075e) (w 0x1e8437d87950fe6 0x12ec2be869709ee 0x17bc1ea883314c2 0x172a54bc02b0be2)) (q (w 0x26d435d4a9d83d6 0xdac2c285ab1543 0x1bae37686ea954b 0x1e02376c2eb01dd) (w 0x1bf621a86fd0fde 0x7fc2eb866d04ad 0x135433e85c6954f 0x2aa637787970f7e))) (q (q (w 0x1b843ec8585153d 0x135425e84350f06 0x20ac416883d0bbe 0x200c36388430da6) (w 0x4b408d80148dc3 0x20841738a9f861a 0xccc1a183491052 0x2ab6176868e9557)) (q (w 0x112413884cb0d4a 0x20e42ea86470c92 0x2abe41f83ab075e 0x1bbc249848d0dc1) (w 0x1fe437887990fea 0x1b4c4158aab0d5a 0x16b436388430d2e 0x1fd437787b3155e))))))) (q (q (q (q (q (q (w 0x76c1d28aab0d5a 0xfcc2f885ef00be 0x2a5c0158833106a 0x210c34b86d31056) (w 0x1ea2370c22d0d8e 0x46c4f84a978f72 0x2aae0f5823893e3 0x169a557c2ed04e1)) (q (w 0x1e8437d8ab18f62 0x15f455ac4f71567 0x12ec3638843156f 0x1b8441883ed106a) (w 0xae015883307aa 0x135a370c4bb1569 0x1f6432a4ab98216 0x2af634b86ac9577))) (q (q (w 0x16b24ebc9d70ea1 0x18142e54abf92f2 0x271c1c24ac183d6 0xebc4634ac38b4e) (w 0x191c2ea4ac5919e 0x2b2653386ac958f 0xbfc4e4c9c90709 0x202e40585a69597)) (q (w 0x1aaa566cab3133d 0xd0c1c58acf935e 0x25b60a1896c95a3 0x2b5644c8ad380ee) (w 0x1cf43bfc7b90efd 0x2b4c4874ad78822 0x7840f58a5c95b3 0x1d84377875105fa)))) (q (q (q (w 0xd0c568838b0c7a 0x1c6637b871895a3 0x59256dc2271141 0x31c06b4add8276) (w 0x181456b823a95bf 0x2b861d784d495af 0x135a571c9cf0ff1 0x1e74572c6ad0cf2)) (q (w 0x1d5c37886f50ff2 0x1b8c00047538ea6 0x1e6426b4ae78dca 0xbfc3fc86810de2) (w 0x2a6a574c7530d5a 0x2bae25d84d7135a 0x137411d8a690f2d 0x135a534c3af0c0a))) (q (q (w 0x25640b34aed8d02 0x2bc6302840e95df 0x1ab2579c5850b4d 0x1c40b24af58666) (w 0xe422c83cc95ef 0x29ca57cc5d70cea 0x9c42248afb8996 0x2bf631a86490c8e)) (q (w 0x22e2578c07715e1 0x2ba257fc8b1075e 0x1f82580c1070686 0x122c52d4b038e92) (w 0x2c1e2d686a9160b 0x1bbc37887b30ff2 0x1aa2584c7970f32 0x89c44f4b0b88a6))))) (q (q (q (q (w 0xebc2e285c30472 0x1e0436e87d30c8a 0x114c2bb8581086a 0x1aa42d383470c5e) (w 0x1fd439c87b70d5a 0x1d9c37786f10dea 0x8541c487610ec6 0x2c1a44fc39b0d2e)) (q (w 0x1bbc37a87f50f6e 0x214a583c7610ece 0x5408d884900ee 0xc2c078803502ce) (w 0x89c424c2e7061a 0x1c4c2ea8b0d95fe 0x122c2d687b50de2 0x2c3e1d581db0cea))) (q (q (w 0x2122586c1db1619 0x8ec44c484983fe 0x22c41138403080a 0x2c342ec81e11092) (w 0x1c4439b87b30b5a 0x18f435487f50dde 0xe141998349161e 0x76c44f82ad160e)) (q (w 0x1a5c58083ab042a 0x8b4557831a880b 0x18d4283884983b6 0x17bc2ea86490d26) (w 0x1a4a44fc3ab0be2 0x227c57f895b0a0e 0xe94580840506c2 0x17c42f985ef00be)))) (q (q (q (w 0x2bf2202c3ed0d2e 0x76c1168849062a 0x175244fc6350c92 0x1ecc5794af995f2) (w 0x10ec21e819695fb 0x175c01c8015079a 0x2c1e44f8aff8baa 0xe9434985070a02)) (q (w 0x17c42f7805f03b6 0x1acc26983f307da 0x2264302840a961b 0xccc50588b11172) (w 0x1bc43fa877b0d5a 0x16b43d987b50dde 0x19d426e848b020e 0xcbc138477b9612))) (q (q (w 0xb9c347895b0c76 0x3c426e420d841a 0x1dee584877b161f 0xc2a106c2810419) (w 0x125c4084b1185ce 0x1fe435683431162 0x287c26e87990de2 0x16b44aa87389627)) (q (w 0x181403b8497047a 0x22c445c88991022 0xa0c5888b13020e 0x1a3a408c2ad05aa) (w 0x21241768955865e 0x2c4e11681db04e2 0x1a3c58082e71179 0x8344088b130c76)))))) (q (q (q (q (q (w 0xf5428385010ef6 0x17cc2f7821503b6 0x8b411383ed0be2 0x1cfe37b873e841b) (w 0x25743bdc2eb0029 0x8343494811861a 0x2c3420286970bde 0x1a3c197837a841b)) (q (w 0x141c11682e712b6 0x2c562f885ef0d26 0x89c2e386051131 0x1f0458a88b11172) (w 0x135437884b90cfa 0x19b43548b090ff2 0x2c34580820d0c7a 0x17cc2f7837d080a))) (q (q (w 0xfb434b86b30056 0x101636988ac841b 0x1b4c4638ac11135 0x22e636988ce9133) (w 0x1e6c37987c31132 0x2266202810709ba 0x22643498507160d 0x76c1d284b90cfa)) (q (w 0x1acc2f885ef00be 0x89c26983f307da 0x141c2808afe960f 0x22e257fc3a50d26) (w 0x19fc08383010b82 0x18f457f8899080a 0x1bd43fc87570d52 0x13543cc879d0de2)))) (q (q (q (w 0x17bc02f81db160e 0xfb434b86b30be2 0x2b122e0c22709a6 0x140458946f58da6) (w 0x1a4c31a82890a0e 0xeac37a85d50bb2 0xfb42f885ef0b82 0x170637b87588a03)) (q (w 0xaa37aca9504b9 0x1aa2280c20d0a02 0x81458846f78c7a 0xcc23083cc8eb3) (w 0x7fc55385d70bb2 0x17c0ed8afe8f3b 0x13740788a849133 0x1bc43cc83ab0ba6))) (q (q (w 0x1a5c31e86a90ff2 0x13340aa8b128ba7 0x17641028209002a 0xe9431a85d303b6) (w 0x14042f885ef00be 0x17c42f786b31132 0x16b22e9c3ed09a6 0x1b1c44c4a959516)) (q (w 0x3c409d80ee9133 0x11242af816702ca 0x243c45580770c8e 0x1fd437787110d8e) (w 0xbac34786950d52 0xe941048015099a 0x18f431a805f03b6 0xf3401b8a84954f))))) (q (q (q (q (w 0x1e7455385d908c2 0x23623cec3a51132 0x1d4c17f48998da6 0x41c553c67b0ea7) (w 0x236257fcb010686 0x2c1e57f8b018d8e 0x2c1c586c6c71181 0x17bc2e9879d0da6)) (q (w 0xfb4269802b0be2 0x1b4c58045d387e6 0xbcc57f85010f3b 0x1d1412e4b078056) (w 0x2c5657184d69627 0x18f458bc6770b8d 0x22ac16d86751612 0x1f0c0b380770812))) (q (q (w 0x1bbc379881f0e22 0x1e5c3cd848b092e 0x24fc1d784dd143e 0x17cc2f786c7121e) (w 0x2bc444d46f387da 0x1e5c3778779044e 0x233c56288c709ba 0x2bc61f683d50da6)) (q (w 0x9c2584c7850869 0x8345784b1986a2 0x1bce2e9802b0de6 0x19f42e581e11509) (w 0x1bbc3cb87bf09aa 0x181403b840f0ef2 0x3c41ea889b0f7f 0x1b4c4638ac5119e)))) (q (q (q (w 0xd741aa827095e3 0x2bc411188111637 0x140436988d5109a 0x17c0ed83a5041a) (w 0x40407885d307da 0x1dea106c02b0de6 0x1406189830d03fa 0x1dee46a8b1b1099)) (q (w 0x218a408c6c7129d 0x20464088b1b0d8e 0x18ec343832b12f5 0x88c408850092f7) (w 0x140602f81db074a 0x1fd426a86790d59 0x102a408c6ef0f2e 0x1efa578c5ad1516))) (q (q (w 0x243c49f88ab075e 0xfb41ea85010d8e 0x834586810101e2 0xac2e98b070de6) (w 0x1d443fb8710841b 0x174e4b487368a03 0xc32379c0350619 0x41c18047bf850a)) (q (w 0x1df63f1877c960f 0x2c76377879709b9 0x16b258fc7630711 0x19ec35d4b2192ae) (w 0x2c964df87109647 0x1b6e36e86db0001 0x1b761738b1b153d 0x1cea54fc0eb0d1d)))))))) (q (q (q (q (q (q (q (w 0x2c9e38a873b8fc6 0x1b82594c14302c1 0x4ec27e46e18afa 0xf542bf8acc9657) (w 0x2cbe2e08b06965b 0x256a598caff14b1 0x582599c13b06c2 0x135a59ac4d7164a)) (q (w 0x2cb45984b37964a 0x2b7a598c02b041a 0xe121c7c391071e 0xd841c788cb0692) (w 0x4ec038895b102e 0x1c443b0816102ce 0x1ab41a48a58871f 0x1e5c3fa84d70cf2))) (q (q (w 0x106c1f4838f0dde 0x1a4c42b853d082e 0x89c11686dd1146 0x17c0ed85a1074a) (w 0x22d449284d30bde 0xac1068b2d1662 0x76c11686dc871f 0x1b763fa8a54882f)) (q (w 0xe3c080841710ad 0x2cb44928b31116a 0x834015805f074a 0xe3e3f68712841b) (w 0xbb419848178ec6 0x295625d8a9a8663 0x2c0a56fc99f1251 0x1aec14e865506ca)))) (q (q (q (w 0x14041804b2d8d6e 0x277c3d04b3182ce 0x2b5a59cc38b13bf 0x2ccc4b34ad783d6) (w 0x1e843ff8a9b09fa 0x1ec44008b338afa 0x12e455b88aa9677 0xcac194868f0d8a)) (q (w 0x2a14186828504e2 0x17cc0ed83d505ce 0x120411688a70be2 0x1a4c28b88a307f2) (w 0x76c02f89f50bde 0x228e1138a7d074a 0x59253ec3cb0bb1 0x1dc1c58b3d902e))) (q (q (w 0x2d0648088cb167f 0xe2c03b8a6f046d 0x5925a1c8d9121e 0xe2c4d14b4580ee) (w 0x1bec387875f168a 0xab45a08b431666 0x54104864b0cea 0x1a3c4ad84c90276)) (q (w 0xd4419583290d8a 0x110c23d848104e2 0x14b419983f9086e 0xc340f082850a2e) (w 0x8b41738a850d26 0xf541d289f51146 0x17bc02f821503b6 0x83401585f10be6))))) (q (q (q (q (w 0x15f459d85a69147 0x2b224fac6c7123e 0x1a4c283895b06c2 0x1b1c48f86970bde) (w 0xd241ea89f51222 0x21524fac20d1146 0x17c48d89f5082e 0x298c451820d074a)) (q (w 0x297220bc20d1146 0x40c0b348a383c2 0x44c1871313eb 0x1b943da86e30de2) (w 0x97423787450b56 0xda456882b5165a 0x177c4af86b706ca 0x232448c88df10f2))) (q (q (w 0x1b1c48f86970da6 0x1aac1568b048dcb 0x1ec43f9838b0b56 0x51437247138ebe) (w 0x13dc27e86810986 0x1c4c37d87a10ffe 0x247c1a186970afa 0x228436986c71192)) (q (w 0x17cc2f783d5044e 0x105c459802b0be2 0x2b5c48a46e5841a 0xe9433a8af90916) (w 0x8ea389c8ff07aa 0x24523a2c1eb0c0a 0x59409d8745113e 0x1fd437787110e6e)))) (q (q (q (w 0x1dc10a863d0d56 0x1a5c36988c90686 0x8da44fc6c7123e 0x1bc439c87451146) (w 0x1c4c156838b0ec6 0x1b4c4648343113e 0x17bc10a83a500ee 0x22cc01585f10be6)) (q (w 0xfb447f83f3082e 0x2b6c10686e51222 0x15cc285420d841a 0xfe42968a508dcb) (w 0x1bc602f81db074a 0x1ab2389c0ad01a9 0x227e17f87398cf6 0x1bbe37787510fea))) (q (q (w 0x1bc41f685171315 0x13f44d985aa8de3 0x291c3408ab68ea3 0x2b4c46347f58d2e) (w 0x1fd442686f107d2 0x2354106802b07aa 0x232c46c82271136 0x1a4a378c6c70da6)) (q (w 0x17bc37887f58a2e 0xf2c27946f1841a 0xdac2c2895e9147 0x1e843ff8adf1307) (w 0x2b64494498b87aa 0x18f435586971156 0x1fcc1c582ad0cea 0xf544c586fb0ebe)))))) (q (q (q (q (q (w 0xd0c11385f30bde 0xac1f983e908f6 0x262e03b87448df7 0x1a3a37dc6c70df5) (w 0x2cb2523c4c905de 0x202c3dc8347100e 0x15f434b85a70f6e 0x22d456a88b094a3)) (q (w 0x105c01583d50df6 0x1012015c3e907e6 0x89c20b802b0de2 0x105e113889a8057) (w 0xac1d287f507f1 0xae02f85ef041a 0x1bc63fd8757113d 0x8342f78a790055))) (q (q (w 0x83629886928057 0x1dda37dc9c70b59 0x14943494a5d9002 0x2b4e01585ef15a3) (w 0x1d4a56ac5390d25 0x202a3a9c34d0216 0x272417e4ad78686 0x2b6655984fc9393)) (q (w 0xd344054adb8b0a 0x19540eb8b0295bf 0xbd4237829d0d06 0x257c317827d0676) (w 0x1aa435685a30d6e 0x1fcc3d888050fd2 0x1ea440087ed0f72 0x295457587a10f4a)))) (q (q (q (w 0x142a3d4c6970976 0x2b541fc4af9898a 0x2122581c3a50886 0xd84548813b04e6) (w 0x201c3d0895f09fa 0x1edc3d887b91002 0x1fc41b78aba9093 0x298a548c6b712be)) (q (w 0x124c2d14abb86d6 0x1b8c3f58785086a 0x65c00a80170002 0x1e9454d84b90982) (w 0x2aec35d88050fda 0x237c48c85850d2e 0x5240a3813b10f2 0x1d0c4038a90832f))) (q (q (w 0x65c3db88490f72 0x246443c88ff15b6 0xf542ef81db0f52 0x2c0c2c286970be2) (w 0xfe42348441041a 0xac2f786930a72 0x29620cbc05f074a 0x161434b819715ae)) (q (w 0x65e01585ef15a2 0x2ad22f8ca8109ed 0x1e1625d86e38afe 0x1a4c48f85251252) (w 0x17bc1ea8197041a 0x24c0bc41978056 0x1ea609d84fa8f4b 0x65a3dbc2bb0715))))) (q (q (q (q (w 0x259c26a41978d8e 0xf543708b0c9093 0x17bc015820d1166 0x65e0cb8ad3116a) (w 0x1fcc35683331415 0x1a5c54d87a11002 0x263c1ea84bb1132 0x1e861d2805f03b6)) (q (w 0x2962548c3571631 0x2b4c01581970f42 0x2aee142835e8f43 0x83453186c70f41) (w 0x297a3d0c02b0bde 0xfe423485df14a2 0x24443d0805f074a 0x83443c891915a6))) (q (q (w 0xac2f786930a72 0x1b743fb8afc8bdf 0x134236ec6c71252 0x1e1436e47a181d6) (w 0x263c50583330bde 0xf540ed8ad3032e 0xae015805f074a 0x65e2ec84610bad)) (q (w 0xac2f7c6d11269 0x1ac457184d48dbb 0x13142774785875e 0x263e1a4838a9233) (w 0x1aea36ec6c70db9 0x2ba2528c59106d6 0xa940634ad3869a 0x2b6e313869295af)))) (q (q (q (w 0x18e447a87a10d1d 0x5623d0c63b088e 0x13f2581c011001a 0x57a582c3db0b22) (w 0x6044f64b19930e 0x2c940af4b2d82fe 0x97c131837a9667 0x18242dd85f89677)) (q (w 0x1400181589683 0x83c1428a0a9687 0x2d1e5a18b030422 0x1aac3e0ca090f81) (w 0x2d26194835e9413 0xb9c379c6f31621 0x132c2ca85089697 0x554266850c969b))) (q (q (w 0x2d460aa88f8969f 0x2d4e4b089ad09ad 0xd4e1a9835b04e1 0x1f2259bcb3702bd) (w 0x188434949e193c2 0x2c5658a86ac96ab 0x98c174820f0615 0x2d663fb87ca96af)) (q (w 0xc724f0c9e10bc9 0x23e25adc05d00be 0xc3458880e1006a 0x19444f64b5d85ce) (w 0x19f42f44b5f8c9e 0x2d8e258842e96c3 0x17da4bac975081d 0x18543494b658b76))))))) (q (q (q (q (q (q (w 0x2da6151823096cf 0x2dae3468a390636 0x2da25b6c05102ed 0x143418e831b16b6) (w 0x26b427d4b6982a6 0x2dbe25d83db131a 0x49c0bc8031061d 0x136c57186ae96e3)) (q (w 0x2dd6313890a96e7 0x171a5bbc7b90f89 0x6040c84a199432 0x9601280a496f3) (w 0x1f3a3ffc9ab0ffd 0x2d643cb47cf8fc6 0x2da40a98a3e9357 0x29b60458a6c96b3))) (q (q (w 0x1f0a5b4c36112bd 0xbc0b947c38fc6 0x182434947e382ee 0xc341948aba96f7) (w 0x8b418c4abb861e 0x2dfe1ba831896fb 0x17d25c0c51315f1 0xa845074b838c9a)) (q (w 0x2e1609584ee941f 0x1bac0004b87898a 0x6540508b2c8dd7 0x1d42094b898322) (w 0x2e36117831c9717 0x6425c7c32906f5 0x1e8c38e84f7035a 0x1e5c3cc87f70fda)))) (q (q (q (w 0x1e661b589948f2f 0xd7a514c3791451 0x8241874b9184d2 0x2e5615383189727) (w 0xb9c4ad82a30639 0x2e3e4ad8b8f172f 0x142a3dfc7bf061d 0x1b344a84b998b32)) (q (w 0x2e76195868e9737 0x1da25cfc3490f31 0x28a44ad47698ed6 0x12de25b80d89743) (w 0x2e8e1ed85b90bd1 0x16445288a8309f1 0xc325d3c697174b 0x256a5d4c2e7171e))) (q (q (w 0xf6c2074bab86ea 0x12c4308842c975b 0x2dde5bb8716975f 0x1a3a599cb3309b9) (w 0x29742074bb181ca 0x1f265d183af0f92 0x1f3252ec05b0631 0xf545c147cd8fda)) (q (w 0x2e0e2dd85f48fdb 0x25125a9c4bb16a5 0x13ba5d9c4f707b6 0x16442f84bb58066) (w 0x1dac39345f1900a 0x264e4c9895e8e4f 0x29425d7c3f1175d 0xd2442e4bb78d2e))))) (q (q (q (q (w 0x2eee1a488529773 0xeec21a89e30edd 0x2edc1b58a2c93c7 0x2efe2c8895e977b) (w 0x1a9a56bc05715ad 0x18dc33146a78c76 0xff61d283fc8cc7 0x16f21fdc3a507f5)) (q (w 0xe941fc45bd8752 0x13461d384d087f3 0xf321e9c3a307a5 0xe8c1e743cd8746) (w 0xf461d183d0879f 0x8c24cbc51b132d 0x18d4325423183b6 0x83e0ec820e8c97))) (q (q (w 0x842105c1d90415 0x764109421183b2 0x2e1e28c8b868427 0x1912507c1d9141d) (w 0x74c10d46458c5e 0x8760e9821c8437 0xeea172c1d505c9 0xe741f243bb8736)) (q (w 0x7c60e881f087cb 0xee232bc6310cad 0x18c432a43b98736 0x7ce0e881f28cab) (w 0x8a20fac1d103e9 0x225c52042298102 0x1dee436877a9483 0x1a4a5d1c5ff1745)))) (q (q (q (w 0x50c5824bc18a42 0x2b4e0858ad2960b 0x288a5abc26d16ad 0x111453f4a23874a) (w 0x2d7e3188b5e94ff 0x2374c6e90001 0x1b9c00046df8dbe 0x12e37c804a8003)) (q (w 0x972373c74104b9 0x1d34172425d8e86 0xc9e3ad832685cb 0x10d237cc7810869) (w 0x1e1c21a47418f06 0x10d63c484348e87 0x153223cc78b08f1 0x1f9c341454d8f5a))) (q (q (w 0x1a0e3f486828e9b 0x12a391c8010e45 0x2004193404b9002 0x11e64008478864f) (w 0x1d322a6c7f70a99 0x1ee438b474d8fee 0x1c863b587208e2f 0x1b9a383c76b0e0d)) (q (w 0x1fbc37c46e78fde 0x1b7e3f886de8df3 0x1d0212ec7f104b9 0x1fac39547418fe2) (w 0x1d6e3f5876e8e57 0x1c02000c7dd0001 0x1ebc38247018f5e 0x1c363d7870c8e0b)))))) (q (q (q (q (q (w 0x1e423b5c7af0ee1 0x1ebc374476f8f5e 0x1d0e3d787428dd3 0x1c0a399c75d0e65) (w 0x23d400a47038eba 0x10fe21f80148ebb 0x521d3c3a70029 0x21bc00a43a38746)) (q (w 0xe661cc80148ee3 0x521d2c3a50029 0x10e400a43a98752 0x111622280148873) (w 0x523c0c8ed0029 0x238400a478391ba 0x1e2646280148f0f 0x523c5c8fd0029))) (q (q (w 0x23c400a479191ca 0x1ebe41780148f5b 0x523dcc8e90029 0x4c224401590a2) (w 0x1f7643984488027 0x1122004c0090891 0x223c3ee400f801e 0x1d76447875c8893)) (q (w 0x1dc22dec1df0b79 0x21c41cc4771839e 0xea60ef83a88733 0x1e0a3c0c8870f01) (w 0x21ec3c3478390ee 0x1e2643687888f0f 0x1e423c5c8970f15 0x222c3d6479190fe)))) (q (q (q (w 0x1ebe41287ae8f5b 0x523dcc8830f71 0x52c3c44015908e 0x281c17e47dd829e) (w 0x1fc5d747e783d6 0xb8c17086f48fd3 0x18741e0842e8fd7 0x83a3f8c4b10fdf)) (q (w 0x1fde18787bf0062 0x1f9e50889690fcd 0x24007801311f1 0xf1421748019296) (w 0xe8a412c61d0962 0x23e2417c14f0296 0x17e2428c14f0296 0x2aec18c486f844e))) (q (q (w 0x2ae43cb8b6e90e7 0xf6c25d810b069a 0x1efc1af830c8f2f 0xc6a351c6870d46) (w 0xf6c45d487f9452 0xf74573488b9162 0x223e27c84fd0986 0x22c649f83af121d)) (q (w 0x53c41783a50855 0x7f418748c58296 0xe9a470c2e711bb 0xe8a472ca39044a) (w 0xddc50748e98992 0x261412a82530632 0x23b611386590c26 0x16ec32c82270bed))))) (q (q (q (q (w 0x122c06c48f18c3e 0xba401a830a91eb 0x1db41dc48fd96ae 0x172433b86a8940f) (w 0x2a4a5abc96912ee 0x13725d7c4bf097a 0x2c9426e4bc38202 0x2f160808b2582ce)) (q (w 0x172a54aca950825 0x3c433e831303c2 0x26fc4b484dd09aa 0x26fc51d82fe978f) (w 0x2a9c5744a3b9422 0x85c10c86f4954f 0xba447e830c95d3 0xb4416282709793))) (q (q (w 0x2f2e1b08396858b 0x1e1a51bc577146d 0x15e42d34bcd8236 0x74c0e88238979f) (w 0x252c162881c8473 0x26d42d34bd19126 0x2f562bb8a3717a7 0x41407b81410dd5)) (q (w 0x2f5e38c816702ca 0x2f6607b813d02c1 0x26fc4c8896709ad 0x2f6e2d387b30f62) (w 0xc425eec59b1001 0x59c11f80f103c2 0x1c2a5efca99071e 0x117c400470b8002)))) (q (q (q (w 0x2f8e09884ec97c3 0x1ba25f2c3e712e1 0x4c3c440f381e6 0x104a5f3c009001e) (w 0x1e2a5f4c077075e 0x2fae4a78009001e 0x2fb6054808701b1 0x1aea5f7c0ad01a1)) (q (w 0x5040b24bf186da 0x26443874bf380c6 0x202439381b697eb 0x2fe62dc821c97ef) (w 0x1ab25fdc6330d51 0x2ffe19e8bfd8d36 0x2f942b3856f1001 0x4c4262851509da))) (q (q (w 0x2d460ab8b509803 0x300e1cf839b09a9 0x8ea602c1411525 0x1be43c64c0783c2) (w 0x1dca605c4991813 0xe6c01483b90dd6 0x131428a850a8ee7 0x303e0148166981b)) (q (w 0x8ea5fdc62f17f5 0x1ac2608c1d303a2 0xed45544c1384ee 0xcdc5fe4aa98c7e) (w 0x113458b86a8982b 0x1c2c0894b178c7e 0x8ec5fc85ca8e17 0x305e02385e897f3))))))))) (q (q (q (q (q (q (q (q (w 0x3066035810502cd 0x135c26e83b5175d 0x11d42f24c1b9806 0x303e0358c0e88eb) (w 0x171a60bc045182d 0x10c424c4c1d8b72 0x131427844318866 0x307e19983848867)) (q (w 0x16042d5846f0d6d 0x30861b2838488df 0xe8a611c0db0e15 0x16e43f24c258072) (w 0x30a603b8166984f 0x30ae19b83630709 0x135a616c4970825 0x64a06fc0f701be))) (q (q (w 0x3c3c04c2f835e 0x304a3c0c0090026 0x1ac11f427984f2 0xd9c1c44c1383da) (w 0x59c0228c229863 0x8e611c823d02ca 0x8fa611c71702c1 0x1aea619c167164e)) (q (w 0x17ea61ac9910b0a 0xd8435d4c378cb2 0x30960ec8c249873 0x169a61dcc130471) (w 0x23545f34c3d8366 0x30fe2c2891e97cf 0x126407b8ae70f1d 0x300c03180711836)))) (q (q (q (w 0x151c2e286a88f1f 0x2b9c5d78b0909aa 0x8fc11e80df008a 0x30645fd878f02ca) (w 0x195206fc46d1806 0x1c0c3c945478fb6 0x1c0e22880a50932 0x1e3e277845f0ae1)) (q (w 0x25923edc0130749 0x2a4a60dc44d089e 0x30645e78bf317b2 0x1d0c3eb86449883) (w 0x31163f086549887 0x30645f98bd90de9 0xabc3b487191856 0x11b44f64c47856a))) (q (q (w 0x169c5e78c151836 0x1e7c3dd87fd0b5a 0x311e15a82af188e 0xd9c37ac3470de9) (w 0x30ac60c8bf317b2 0x1c64624c3890716 0x312e2d387bb0ed2 0x169c626c95702c9)) (q (w 0x308619b8c20989f 0x314615782b50e8d 0x314e32e822d0bed 0x31561ac81311415) (w 0x2a2e2d58a8b0825 0x1d8c1c78a991875 0x264435d4c3b8716 0x311c48e4c578ebe))))) (q (q (q (q (w 0x23dc4a488911802 0x303c06d811298b3 0x2fa454a816502ce 0x63462c890d00ee) (w 0x2a243dd871905e6 0x3054628870d0f6a 0x25242d687b312ee 0x160c4f64a959122)) (q (w 0x1ac4356863f0d32 0x305454a88610692 0x22442d687b312ee 0xabc4a888f71292) (w 0x26bc6154a95856a 0x31764f68c5b982a 0x24342498c5f8af2 0x23dc4a4889118b2))) (q (q (w 0xad41578951124e 0x30bc1c24c6188da 0x1ac43fe87690e42 0x317c1a4863f08a2) (w 0x2a542368c6110c2 0x252444882af056a 0x24f4617c92711ee 0x160c1b389ec98bf)) (q (w 0x300448e8aa90af2 0x249c47b89491122 0x1ecc4bb8c150712 0xe2c1a48861068e) (w 0x8e2630c7bb0ed2 0x3184486807717d2 0x2a241c58c130692 0x1ed43b487190e7e)))) (q (q (q (w 0x23dc17985ad0f76 0xd1c1b38c5c98c7 0xe3c3b1838b0712 0x1a242fa4c419882) (w 0x18441f686590a22 0x22442bc8c4098bb 0x318c23688f71292 0x2544600891d18c2)) (q (w 0x3122630c927121a 0x318455487610e22 0x25244488c01123a 0x24344a8892711ee) (w 0x30344cd8b509893 0x37c48e84c50a2a 0x25dc1c78a99162e 0x1d843b189bf12d2))) (q (q (w 0x312443083490716 0x15cc4938891121a 0x30c206fc95118c6 0xd1c5ef89ed0ec6) (w 0x22441798c3b066e 0x1eea58bc8f71292 0x10d458b8c4117ae 0x2524448818d0af2)) (q (w 0x318c23682e711ee 0x2f7c3b14b1792a2 0x2c5c43083490716 0x318c06f80770926) (w 0x2544173893d18be 0x249c54a8c62962f 0x36c6024a9592a2 0x5940b38c130d32)))))) (q (q (q (q (q (w 0x25dc1c78a990d5a 0x1dc24987610ec6 0x11b461780df0716 0x224458b8333152a) (w 0x37e49e88f71292 0x2434190807715b9 0x12bc33a86110bda 0x1964362859b1002)) (q (w 0x11a4262868f0b7a 0x18fc62389ed123a 0x1a5434c83610c7a 0x252c40583850d62) (w 0x1da44a882e711ee 0x207415687bb0e32 0x25dc60a82af0576 0x252449e85a70f66))) (q (q (w 0x2fe22f6c2b51122 0x2fcc08981ed181e 0x5940b380db188e 0x218462c890d00ee) (w 0x1c3439785ed0692 0xabc15a8c5104ba 0x23dc4a4889105e6 0x1cfc38c8951124e)) (q (w 0x25dc60a89690f76 0x24f406f85a70f66 0x3004625891c8227 0x249c47b89491122) (w 0x1da41c5834910c2 0x8e212ec5a70f76 0x97448680771896 0x44c1c58c130692)))) (q (q (q (w 0x1eec3b487190e7e 0xbcc4a880df0b4e 0x24f447b89491122 0x30544d78c2081bf) (w 0xe24537823c8227 0x9761998abc8473 0x2644543837f12bd 0x202c3dd87b10ed2)) (q (w 0x1a5c1bfc5850b4e 0x37e46b80df0e1b 0x17d418b86850d89 0xfb432c8c3718ba) (w 0x2a542c28950952b 0xd244304a958ae6 0x17b64a885ed18b2 0xd2448e8c0110c1))) (q (q (w 0x25442f6838b1896 0x1da447b89491122 0x1b622f6c5a70f76 0x2a542f68add8d66) (w 0x25142fe88d70b42 0x24f4302890d0c02 0x142a06fc92701be 0x55c28645ed96a2)) (q (w 0xf9c5f04a9587de 0x2d3c27684ef0ab6 0x23e40aa811f01de 0x266c17385ed152a) (w 0xef42134b17898a 0x166c0278801094e 0x13145f285090a1a 0x1da41c24bd787de))))) (q (q (q (q (w 0x2a3654685ac97bf 0x8ea5f0cc570709 0x12f426a4bf9842a 0xe3c3b183849803) (w 0x205e40b8166980b 0x1af258bc515162d 0x28ac35e4c0f9322 0x30861b58c138712)) (q (w 0x37c617c6cf12a1 0x1c543be841281bf 0x31061d9840e9877 0x37a624c5d30475) (w 0x7845fc4c578b0a 0x3c409d8313063a 0x1c6439f816702ca 0x169c40587bb0666))) (q (q (w 0x181434b8c5705ce 0x37c4868077127a 0xdb41b7874697f3 0x1aa435d86e90c82) (w 0x1c644bb899117b2 0x169c3dd87b30f62 0x23dc4a488910d2e 0x2fcc60c8b17123a)) (q (w 0x24742d387bb0e32 0x2fe4493893d162e 0x200206fc0df18ae 0x312a58bc49f094e) (w 0x311e2c28bf9988e 0x1fd436388ff121e 0x236c48488750c1e 0xcac5a54c4b80ee)))) (q (q (q (w 0x55453f83a50d4e 0x142c284868f02ae 0xb9c26285170d8e 0x311c363890e94ff) (w 0x236c484887518af 0x23fc03b88c700ee 0x231c62585bd14fe 0x312e03b890b10ee)) (q (w 0x1564353832b1791 0x1b1c30785bd0d1e 0x231a5e4c4c50fea 0x236c484887517f2) (w 0x312c5e488ff0ae6 0x1dc119890b05ce 0x13bc22f83ce97f3 0x1408f8c4b89da))) (q (q (w 0x299e5338abc98b3 0x37a62ecbd312bd 0x16f453f4bf997f2 0xb9c3fa8bc90c1e) (w 0x21d462b88c698bf 0x317c47f88db1212 0x315e11988771216 0x99c136837b0631)) (q (w 0x18e453f4c6183b6 0x318461f8a7f98be 0x30fe11986c705ce 0x78454280f11649) (w 0x59438a873b0476 0x256c18c813b042a 0x317e1d7860505ce 0x31861c288110ec1))))))) (q (q (q (q (q (q (w 0x2c94078830d0666 0x2ddc0b34c6385ce 0x317c1b08c6296ef 0x307a61fcc3f075e) (w 0x1e1c1c78b4b0ec6 0x4ec0ab815502ca 0x2e3c47e837a983f 0x23f64ad8b971752)) (q (w 0x307e48f836b183e 0x313e4ad813b189d 0x317e5888b4b041d 0x141c631c65d0bf5) (w 0x2cf2632c60f0d26 0x2e3c1c28b3d8276 0xd8459d8c5f0666 0x2e3e11986c7189e))) (q (q (w 0x311c49f4c3f987e 0x23ac44289390d8e 0x313e40b83889273 0x221c53f89391229) (w 0x8ea443c233187e 0x30645734939964e 0x315a5f9cbf317b2 0x221e06f8bf9110e)) (q (w 0x4b439d8c071509 0x8540b287890e2a 0xc6409d815702aa 0x202a603c2e712b6) (w 0x319e2c28c3f8d2e 0xccc5148c6991b2 0x2c94078830d0f7e 0x301c17388d510da)))) (q (q (q (w 0x2b145e2cbc5109a 0x21b43028a7f1192 0x315c1198887119e 0x1a3a443c0df17f2) (w 0x13145e4863b0c72 0x307c4644a7f85ce 0x29fe1198a7f0d8e 0x2f125c7c573171d)) (q (w 0x2e3c4678ac50c0a 0x37c4438c5714fe 0xd24564488797f2 0x2b16567838494ff) (w 0x75c60885d30b95 0x4c5f545d383a2 0x24e40b24ac9929e 0x2b3e60787b09273))) (q (q (w 0x2e3e262851709d9 0x5924e3c9c70b4d 0x12542d64bc5964e 0x37c36988869793) (w 0x7740ec830a910f 0x59c4ab85aa97d7 0x4c4099801492af 0x211c1ac8bea97f3)) (q (w 0xf9c1f787da908f 0x301e262899a8fb7 0xe2a607c6950d51 0xf4c21549af935e) (w 0x47c5fc4a0d941a 0x2c7e1c78b1e97f3 0x10922dec6390b79 0x13ba60fc42d0066))))) (q (q (q (q (w 0x270426b4c57823e 0x148456d4c6b8b4e 0x221e06f888718db 0x143a637c5530d4d) (w 0xe9a638c3ef02ae 0x26d435b4c73899a 0x1a5c35b4c758b4e 0x31e636380de98ef)) (q (w 0x215c0988b471509 0x232c47e836b14fe 0xc325a3c9290d2e 0x244263dc1311636) (w 0x8cc0ad8c47168e 0x232c49188e310fa 0x221e4438c791252 0x3082491c62714f1))) (q (q (w 0x26d44af4b478b0a 0x37c36988869843 0x221e0398c2c81bf 0x16aa616c2b31861) (w 0x1f5a623c48d0b06 0x1dae32283bb0ed6 0x26fc31f83b512c9 0x1f6432b4c7992ee)) (q (w 0x35c01680d48fb3 0x31fe15c838a98fb 0x1422640c21f0631 0x25dc5724c838b36) (w 0x9ec0f84c85937e 0x196430885f483e3 0x17d436e85f6990f 0xd0c35546dd8d66)))) (q (q (q (w 0x322e1e0820e9913 0x16a2646c4970b55 0x48c1864c8f892a 0x22c09381789923) (w 0x19dc33e8b729927 0x171c33c8a1a96e7 0xfea50dcb730d5e 0xf6c5474b7380a6)) (q (w 0x25e64bc85a8992b 0x325e18e805102e9 0x26ce2d389b309f1 0x2d4150866f01a5) (w 0x2cec0e5837b0876 0xbb418f86c30b3e 0x2d6c1fa805f00b2 0x2d6262850d0a16))) (q (q (w 0x2b7a1fac1530a15 0x200a337c5850d2e 0xd344af8697080e 0x115622a81949933) (w 0x2ae41a686791015 0x326e2d387b3137e 0x17c15385f30461 0x327630d8692854f)) (q (w 0x143264fc60f0d25 0xe9a650c1531472 0x12041fd4ca380fe 0x1334286850b194b) (w 0xe42e8820e994f 0x32ae30d820c9953 0x32b60b9804f02f1 0x202c657c6791365)))))) (q (q (q (q (q (w 0x322e1e18c8a9963 0xeee36d876d0775 0x83a3b6cabf0d61 0x254a55fc30f0f7e) (w 0x8142eb4b6196c2 0xac2fb4cb38c92 0x15fc2d54cb58bea 0x254c4d68ae0996f)) (q (w 0x32ee2dd85d69973 0x175265ec4030bd1 0x2e5265fc6090b76 0x13142864b958552) (w 0x2c09b8aba9983 0x8545d14cc38006 0x2d061178b40998b 0x29761738a5d12b5))) (q (q (w 0x8c2663c3af1785 0x2a842d34cc980b6 0x18242dd8cb49543 0x13f44dd85e49997) (w 0x13f44dd85e8999b 0xc6c18c813b042a 0x33463108bc0999f 0x28725b3c52116cd)) (q (w 0x16e42ff8cd3875e 0x149c1e084ea99ab 0x336628989fe99af 0x2e4a14fc29f0461) (w 0x55c6604cdb825a 0x337e1d784dc99bb 0x33862ba84c11365 0xd1c13cc2790715)))) (q (q (q (w 0x15162a284d699c7 0x1d5a672c5bb0d1d 0x1a5c3a64c239846 0x13ac01b84ec99cf) (w 0x33ae4df84d499d3 0x33b6316861707f5 0x3092677c71902c1 0x33c6189830d05d6)) (q (w 0xe62679c62904ad 0x15fc4d94cf5824e 0x4bc1e184f299ef 0x2096045882499f3) (w 0x17d267dc34914cd 0x42c17f4cfd87d2 0x3406144820a99ff 0x13ba681c09302e9))) (q (q (w 0x12c460f4d058782 0x25cc52a4d0787da 0x149426a88e30f2a 0x34261cd839f073a) (w 0x342e1d0839b1539 0x1f0c685861b11d5 0xe6c1cf84d50f36 0x17043e34d0d8bfa)) (q (w 0x142c240850c9a1f 0x344e28b850a9a23 0x13ba68ac7690715 0x95268bc4ed08be) (w 0x1e3c2764d1985b6 0x25c61f989708f1f 0x227268dc2bb0711 0x1742854d1d8c52))))) (q (q (q (q (w 0x131428b8d1f8a12 0x348e1e685d89a43 0x1b72692c05b0a19 0x1cc0b246dd8cb2) (w 0x34a629c89f69a4f 0x10ba695c07d04a9 0x34be1e98d2d893e 0x34c609583c109e5)) (q (w 0x45c17584cd01dd 0x13242764d33829a 0x34de2648d049a6b 0x347a69cc3330345) (w 0x4641cc4d1f8996 0x34f630b86929a77 0xbf2569c69715a5 0x28cc2f44d3f8686))) (q (q (w 0x350e26689cc9a83 0x34ea6a2c9b70d79 0x2bc06c4d3b8252 0x17726a4c4af1a8f) (w 0x11f42134d4b83c2 0x35360a8850f00fe 0x14226a7c57f0b4d 0x14bc6984d5187f6)) (q (w 0x4ac28c89fe9a63 0x354e1b0832093ff 0xc726aac4cb0a15 0x34042ea4d5785de) (w 0x35663448d018bb2 0x94a6adc57f11cd 0x46469b4d5d844e 0x357e03f81769a6f)))) (q (q (q (w 0x325a6b0c69311ed 0xe4405a4c97829e 0x17c2d78177063e 0x53c66e8d2100a6) (w 0x358e0df8172816b 0x358647b861b1ac1 0x17726adc1c71ab5 0x164427b4d658c92)) (q (w 0x1b1c37088fa9acf 0x238c46f839d1ad3 0x14dc292853111ce 0x333a6b0cd6111ee) (w 0x1a5c1b0874d05be 0x1e8c54b880712be 0x1b1c47d857d1536 0x333e1d0839f073a))) (q (q (w 0x17f41068d6911bd 0x23ba667c39d199e 0x1b1c47d4d69993e 0x237c6b48d091ad7) (w 0x333c477860f041a 0xdd418f4d0991ee 0x3436686889c9adb 0x1434240805f19da)) (q (w 0x1a3445786930a16 0x54c18f831b12b6 0x11f42cf4ced8a4a 0x31c41f784270d86) (w 0x2d6411884cb00fe 0xa8c18a861513ee 0x343218ac5250d26 0x149434989f78c52)))))))) (q (q (q (q (q (q (q (w 0x2d6668488e311ee 0x9146538cf51509 0x14940a98227044a 0x1b4c36388fc994f) (w 0x22bc6538cf582a6 0x1684349831516b2 0x23dc46f8ced0a4a 0xc5668488e31ac2)) (q (w 0xb9c34989f7115d 0x54c46f8315063a 0x342447188f70a4a 0x49405a8d3a862b) (w 0x131427784eb0252 0x238c47b8525041a 0x239a05ac3151a12 0x347205ac0b50da2))) (q (q (w 0xc562fe88eb1a16 0xc7205ac0b511ed 0x4ac18749f7844e 0xcc01b817496b3) (w 0x1440298ca0994f 0x343621d859e9a13 0x10565a784150d25 0xc1268ec99114a1)) (q (w 0x103c2e0806114d6 0x1f9c46d87c70ef2 0x8342fe8627062a 0xe740f588f70a62) (w 0x83218ac5bf0736 0x29ae47b87e78c52 0x83a18ac315113a 0x2d643df803914d6)))) (q (q (q (w 0xc5445782e70256 0x23da18ac5bf016a 0x212c5054d618da6 0x134c1a18349115e) (w 0x3584461484b8666 0x23da18ac3151096 0xc5618a88eb1956 0x2052425c6971a39)) (q (w 0x13f42078d5b00ea 0x1ef43e289730efe 0x17f4535889d1a16 0x2a141068179115e) (w 0x23ac46d88f70a62 0x34ec1e580330786 0x52c41788e3184a 0xc5409d8153029e))) (q (q (w 0x2d41cd8871073a 0x329c64e83d0862b 0x1dfe18a80b507a3 0xe7c1ce8a9b1ad5) (w 0x14dc3d4877e902b 0xe7c1ce881511ce 0xc5460188de8eff 0x1dfe3bf87a3137e)) (q (w 0x238c0a9852507a1 0xf4618a80b50efe 0xf4c21b86c30b3d 0x2a5463886210996) (w 0x105467683991782 0x54c653831511be 0xf4436880b50a72 0x2d466788e2816b))))) (q (q (q (q (w 0x2d5205ac6d111ce 0x2d46b443158a72 0x5da05ac3d10a72 0x23da1ccc5350126) (w 0x61407740b5816a 0x175a1e8c4cf030b 0x7fc54244158c92 0x1ea61a183848eff)) (q (w 0x1e1a043c087084d 0x31ca3c3c117024e 0x2056287850b07ee 0xc2a417c61b15a1) (w 0x2792438c1ff05d2 0x8d4207489d857e 0x25f2475cba307b6 0xe410549e58d2e))) (q (q (w 0x300e2ea828514d7 0x17942f4829b0435 0x32762dd886e98e7 0x333e1738131061d) (w 0x1baa676c69718e9 0x1bb2685c0fb021a 0xbfa68ec4c9023e 0x132c64147eb8fd6)) (q (w 0x1a5c1a686ac9907 0x356e1a586ac9a77 0x35860a9851f0a1d 0x276264ec60d1939) (w 0x1b1c44a49d98ad2 0x7440ea8d3e9ad3 0x1a0c54b89609a7f 0x75c0ea84bb0afa)))) (q (q (q (w 0x29e22b80a68d07 0x13f26b5c4bb1365 0x35be1ed8ba31376 0x2ea26b8c6970d05) (w 0x59c0b280f10276 0x35d62be89b29ae7 0x4c418683331015 0x35de34b857d05ce)) (q (w 0x21146bcc3491015 0x21e42be86971aee 0x27142d34d719ae2 0x35ee1b08c5c9aef) (w 0x15f46b8813b12b6 0x35f60938b929ae3 0x2ec26bfcd7101bd 0x1dc42de8bb1865e))) (q (q (w 0x7dc112822704e2 0x3606173888d039e 0x55c43e84bb1669 0x4c409688790ee2) (w 0x360e07080f10276 0x4ec602cc0502c1 0x360c422834901e2 0x35a26c2ca5d06c2)) (q (w 0x32143884d699ae2 0x21e46b8c34902c2 0x21146c287710266 0x4ec07880e11b06) (w 0x1dc1d785d29b07 0x185c3048865110a 0x2f1460845d38bfa 0x17f4314886500ee)))))) (q (q (q (q (q (w 0x3ac1958aac9b0b 0x16ec116877104e2 0x222452e83190412 0x18143018361110a) (w 0x1cec3b3823b070a 0x1dc0b287150e2e 0x74444681cf03a6 0xb9c18683330f7e)) (q (w 0x2ab609d8d83150a 0x9541c780611ae5 0x28a41c28a0f0ec6 0x73c18c83610652) (w 0xccc1be82e7111a 0x25ec2de8a9e9ae7 0x16c10f82270ee2 0x21943bf81fd1ae6))) (q (q (w 0xc346c281cf155a 0x4ec6c18a850f7e 0x35a443e4a9f85ce 0x21d431386930a42) (w 0x2a7e3688881153e 0x25b2556cb271821 0x304603b8b2787b6 0x2a7c6b4c6d310d5)) (q (w 0x35ce1b98c80953f 0x3c425d8143166d 0x2a444ad82e71576 0x223454f8b971636) (w 0xf5465e4d83839e 0x27142888bc30b5a 0x1fec2b98a33139e 0x2af45ed87f30ff2)))) (q (q (q (w 0x148443a86c7112a 0x1b444408d8310fa 0x18a4349825700c2 0x74c08f80e510f2) (w 0xa0c199836103ae 0x21141948271050a 0x256c58d8abb01e2 0x73c5cb888d1522)) (q (w 0x2a7c18e82271112 0xbc6794cbd85ce 0x89465e877119e7 0xb9c58d8abb063a) (w 0x9c414282831522 0x2e5c0e7895b0652 0x177265ec88d153e 0x174c59288850756))) (q (q (w 0x2d9c43a807714d2 0x330c118814310fa 0x7440e984d31ae2 0xa14146831d02b6) (w 0x3c4422832904e2 0x256c1738b1b1576 0x2a444358cbd10ca 0x73c54f8b97111a)) (q (w 0xf6c6a0875e8ba7 0x21d443e83850c06 0x75c0e98a790fea 0x1dc556816694d3) (w 0x17f43138875155b 0x1dc4117888914d2 0x174c43c811f0266 0x2aec0788cbd10ca))))) (q (q (q (q (w 0xccc5488b1b10d6 0xc745cb888d039e 0x2a7c4ad836105ce 0x29a60788aac8ba7) (w 0x17f4534862710e9 0x3602122c24510ca 0x2a944404a6983fe 0x313a2d9c48b0b66)) (q (w 0x34a552c0710576 0x220206bc0d7033a 0xe24368875f186a 0x15c2d980d7055a) (w 0x203c08d877100a2 0x21941228693154a 0x2d2c185831d14d2 0xb9c2e9830d01e2))) (q (q (w 0x2e8444a869706c2 0x256c4468b97039e 0x2714579419d953e 0xe1436887671102) (w 0x22540ce88450692 0x22340e782051742 0xb9c2e9830b06c2 0x22520ceca9f12b6)) (q (w 0x1b4436388811afe 0xc745348865033a 0x174c1868b4b0616 0x2a7c4ad8b9705ce) (w 0xf6c2f4419d9ad2 0x2e120e7c1d703a6 0xeac1d788790a62 0x25a43a685cb0972)))) (q (q (q (w 0x7460eb81d103aa 0x1f2c0e78cf510f9 0x189c442887503a2 0x208c2fe86290c36) (w 0x22544448697033a 0xf6c37041cf8d8e 0x21e443e887503a3 0x1a4c10685250a72)) (q (w 0x6744118889039e 0x1b4444086c7112a 0x1e54078898c839f 0x1b4c09d87e51752) (w 0x21e443e86830976 0x754349820d0a4a 0x1a5c0ce882303ae 0x1b4444086c7112a))) (q (q (w 0x14320cec1cf0c1e 0x4cc46e41cf82a6 0x7560ab89ee83a7 0x301a0cec19d1121) (w 0xebc2e541d78a2a 0x16ce09388e0848b 0x174e0fe802f04a5 0x339a341c373144d)) (q (w 0x8b45b247718976 0x208e2c28bda901f 0x59a422c9d309f1 0x34240bb486580e2) (w 0x21e6346830e90eb 0x21f626285151a09 0x1ada440c4610799 0x16b2442c6970afa))))))) (q (q (q (q (q (q (w 0x88c6314889892e 0x21c61a888708447 0x22362fb848307f1 0x23760a7807d02dd) (w 0x353a470c3c109e1 0x2af444a49d3938a 0x17043fe83430d8e 0x67443388911a7e)) (q (w 0x219e307820c833b 0x2244369819d10d5 0x21ae2be85a6833b 0x14ea3d2c5350f49) (w 0x22460b9816f0126 0x2a6a44ac14302c9 0x11be237846b0cf2 0x1a4a36ec60f0db9))) (q (q (w 0x54c0b94a698c52 0x2ab60a68d42953f 0x27325b2c0390799 0x147c0b94c078a46) (w 0x5dc1c8831e986b 0x2d605a882c989f 0x1e1a416c4c51a25 0x14bc69b47878256)) (q (w 0x2ab62918aac98c7 0x1fa23f8c5270fe1 0x14d441247e98a6a 0x88e3098222904b) (w 0x2f5a5f4c60517d1 0x132462c4bd78a2a 0x22a404088f898b3 0x117c23181a4997b)))) (q (q (q (w 0x118e2dc8a9c834b 0x3ce0ce80fd01e5 0x3f610c80630475 0xc121ddc19d0775) (w 0x23ac2e54a139426 0x1e6c519877d0f86 0x16e425d8ae10f2a 0xc0468785ca91d7)) (q (w 0x5844c38960953b 0x330e09387dc930f 0x339e33d86811629 0x33d601c85d1079d) (w 0xc43fb807d074d 0x1792687c1d90d1a 0x34de2dc8d1387b6 0x13e23c0c93b0f01))) (q (q (w 0xf845494d3f827e 0x6744b084f7027e 0x35061ed84fa9527 0x13526a1c4cb0a21) (w 0x2c2c26a43bb8776 0x1bd2585c977137e 0x135c26a86ad0052 0x1bd60ce8977137e)) (q (w 0x67436d8709021d 0x53408b8172821f 0x35c609d8d6e9ad3 0x13c20e9c2e703a5) (w 0x10e422283a30ae2 0x16142bf89289aff 0x1b3c63389509b03 0x36162988d838666))))) (q (q (q (q (w 0x7640958d0f1afd 0x4ac6c28a0a9a1f 0x886110824e9b0b 0x36162988d851265) (w 0x4ac03e814f02e9 0x34ac6874d879b0a 0x7fc1ac81d304aa 0xe4c12581789a1f)) (q (w 0x343c0498c588727 0x36141c981ff04aa 0x88413843938256 0x35fc223807d113a) (w 0x77434682eb0f1e 0xc3c1ab835106b2 0x36140e9812b0626 0x343e1d38d7e8443))) (q (q (w 0x884121839502f1 0x4ac5058d850256 0xf3c03e8a429a57 0xbac68b84ef0746) (w 0x74c095830d0d1a 0x8840ff81d91b0a 0x290c62c4d7f9a56 0xe4c1268d871a1e)) (q (w 0x7fc6958d7f06b2 0x74c6c2822103b2 0xd1c35641d38256 0x16c02f850e8443) (w 0x13c029850e849b 0x2d361f68b4c8727 0x13e2043c3c3010d 0x13c2687c1430b12)))) (q (q (q (w 0x6745964d2b8d12 0x2e260ce8b88965b 0x2ba25afc19d16bd 0x67436d4ae9833a) (w 0x60ce80008db7 0x2eba36fc19d0dbd 0x6743754baf833a 0x2b9e0ce8ae68dd7)) (q (w 0x1d1a374c19d0dd1 0x6743a44747833a 0x2c4e0ce8b128e93 0x223a373c19d0dcd) (w 0x6744f6488f833a 0x31460ce8c5093db 0x1c2a5f9c19d17e5 0x6743b9470b833a))) (q (q (w 0x1fae0ce87ea8ee7 0xe120cec19d1a15 0x188c3494d0b86d6 0x210428c89269aff) (w 0x145c29888349b0b 0x89412a48359b0a 0x20ca6c3c07d1b0b 0x23e26c4c9110a4a)) (q (w 0x167a6c5c1150242 0x18745384d8d8a9e 0x364637487469b1f 0x37606d80dd036d) (w 0x6de60582b913d9 0xc7215cc8351b11 0x18342fb4d89930a 0x19d2306c5bb044e)))))) (q (q (q (q (q (w 0x2f7c4044d938cc6 0x69a4c1c36b1306 0xa0433a4bdf8316 0x15f45ed42898512) (w 0x334e2dc8cd29b2b 0x10d26cbc57d19d9 0xf5c2054d998dd6 0x5542854d9b891a)) (q (w 0x7ac1804d9d899a 0x368622d84269b3f 0x9426d1c63f13d9 0xc6a6d2c2550062) (w 0x2be26d3c68d02a6 0x2ac0684af982a6 0x261a6d4c083058a 0x5045734dab8286))) (q (q (w 0x43e06d810e9b5b 0x36be2bd85751611 0xc6c557c21f155d 0x2abc43f4db1863e) (w 0x42c44f4aaf863e 0x1b1244fc9771422 0xd0467f4db39452 0x36d61d68d9899ff)) (q (w 0xf0c094852f09e5 0x36e609984f09b6f 0x175a560c67f1581 0x18d421e85d516ca) (w 0x36044af443d8c72 0x36ee02983f896cb 0x1d726dec1eb047d 0x1bcc186868f01ca)))) (q (q (q (w 0xc726dfc6390c76 0x54443a4dc182a6 0x5dc070817890eb 0x37165af86b89b87) (w 0x1ae44af858b16bd 0x3726369894a9b8f 0x35426e5c7f50879 0x5da6a8cd21098a)) (q (w 0x332418d4dcd82a6 0x332418c4dcf8632 0x5e2664c2e712b6 0x1d246224dd18252) (w 0xc841ea8b2a988b 0x175c53585d49657 0x374e261874c94d7 0x5d25b6c05b16d9))) (q (q (w 0x24c26eac14d0232 0x18dc65a8dd78da2 0x4541d24dd98c72 0x376e0dd81710242) (w 0x22526eccdd91295 0x183c4a54ddd80ee 0xb6c40d4dd99bb2 0x24ec4ed85d69037)) (q (w 0x18e431a826f04d6 0x377e173831893b7 0x252a6f0c29d13d9 0x1e8418e4de38d8e) (w 0x1b444a547a185ce 0x206e443881a9bcb 0x74649281d11215 0x37644a185250a72))))) (q (q (q (q (w 0x2a2440d48879262 0x37644a185ff0ec6 0x372c49d83af150e 0x246c156890b0a7a) (w 0x56c4a58de3129e 0x37944988dc911aa 0xcd419f87489037 0xc7c1b08bda9bcf)) (q (w 0x22f408389870276 0x148449287a10afa 0x379448d89311036 0x206e4a58de3129e) (w 0x246c40d8887107d 0x37946f1894f1296 0x13f41a18b389037 0xc7c173813b117a))) (q (q (w 0x372446a82ad0632 0x26444b38952910f 0xe243af898792e6 0x15f41ed888706c2) (w 0x14b4492890b110f 0x3794498881b0a2e 0x250c6e488d5055a 0x378c4a7894b1bb2)) (q (w 0x2ba240dc94b0d26 0x246a59cc2e105c6 0x14c4292853903a2 0x32520e8cdd91286) (w 0x2bfc45e4c958afa 0x372c48d80df1bcb 0x221c6e5c9250a2e 0x37644a182ad1216)))) (q (q (q (w 0x1a4c0e8883f114e 0x206e6e488d51036 0x148448d87a11bc9 0x74441f881b0a5a) (w 0x375c3498dc911aa 0x1e861a389ec83a3 0x2d820e8c1d11295 0x378c4a7481b87b6)) (q (w 0x50c4b541d183a2 0x74633881d0910f 0x2d862868b7302e1 0x206a5b9c05f1a49) (w 0x175a40dc9731466 0x18e431a82470482 0x17c1fd4d2583a2 0x1d74096835e9bc7))) (q (q (w 0x2c44542868f01ca 0x9bc31d826505ce 0x7441208dc90c72 0x1f42120c1d1044a) (w 0x2b42137cba31a2a 0x1d764a581d1048e 0x252c0e882470d25 0x37a617c838a9a2b)) (q (w 0x26fc4b484d90b96 0x16e43e887cb0ed2 0x24ec2ff83af1746 0x345429c8d251216) (w 0x246c3ae89250976 0x372446a82ad041a 0x252c10a8dd91286 0x90445e81d1048e)))))))))) (w 0xebb 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(18,9887797135016103903245),(21,1121523314164293729),(37,124824173590529663033212935),(55,549498534677430352),(67,65289853509024612403519621),(83,9887945740058838016004),(90,548888),(107,62870636581021727692275848),(110,1288081174635388947),(111,8412530502476195242009),(121,14942159953224739758086),(126,89464348038143194538647559),(135,163423802254450953630540414980),(137,8523358267),(194,66196437058138960729112723),(203,1044961022799618212),(206,15089819494550180372486),(210,7564052382712339865754),(219,144294679032498808326202026140991415001134),(231,972895731106496665),(232,15772033190),(233,8265100717857529208985),(234,118209446748295),(235,968391031363379333),(248,10773389459995748507652),(249,10773348923201055662084),(250,10773348927599370608644),(261,810742502202318980),(262,136904768659609),(263,1026915284316102788),(264,1026919682362613892),(265,1026919682631049348),(269,1324083581899038726),(270,1324114368627269638),(272,208915397091373),(273,127006881996969),(276,1040442026653720711),(280,1035923583082487942),(284,31434469665959508711882760),(288,129204764418217),(290,107598235323386772274618404),(294,999917878961823879),(302,25502916735),(311,255046176679795873352295776294),(316,1711543784623800365),(324,1071984268623061157),(335,1035925232349929606),(339,131404995559591),(348,1121515609998917656),(354,8633945523490613641361),(370,1801471740275482642),(381,18135842874291025357209612),(394,136904567234713),(403,124826092160020613624643610),(408,1126004373065261210),(425,8633945525139679756445),(447,69827176439873),(455,3449113),(457,999917878961578119),(460,8301940149613870915734),(465,887298196832829572),(466,896305396087570564),(467,950348591616016516),(468,124804368744580),(476,11953868503918762827780),(477,56494218272293882227500336080090087428),(486,954875284611965060),(487,1026932878649892996),(488,8080475631340185878675),(489,1026937276964839556),(498,12027736550504854511622),(506,999917878962176153),(508,963883583378350214),(509,1035941177416278150),(510,1035945575865442438),(514,136901277777972),(515,27985395772),(522,1044961022799356068),(523,1040437078246555688),(536,1513259508011958288),(537,990910129817288852),(538,15053020595190753755202),(540,923326993851793540),(542,1058473471150555336),(543,932334193106534532),(546,986377388634980484),(548,119860593524899),(554,10478097448975510773780),(561,107598235332395619655786537),(567,945892588104301574292467490895),(570,108202698242201286787850310),(572,124825649582289029129879566),(603,8301827554674377588872),(616,981902380739747986),(640,2531609),(674,1531276106215890964),(675,1783486482179801134),(678,15385134048311459332122),(688,9224371956933029240979),(729,99517144965253),(734,15436906723),(736,3547445),(745,8560104494653659848837),(758,9150584978438899777668),(759,139654687866976),(760,1724948482110406726),(774,130857387729065),(802,1639370194458083372),(805,130307430383788),(810,1648378493358686254),(811,1648386740299874350),(817,1144045712428351662),(823,69825498357789),(833,106114617516182),(849,9408969986663605567636),(851,139654822838458),(877,1751936540138848260),(878,140204444541154),(879,1769950938648330244),(880,572010484829167686),(881,53332153090118),(882,972895731106103391),(883,1751958533056086060),(884,1823994134176776196),(885,1842008532686258180),(886,7748447747163028619411),(887,229252201357332),(888,235299515310100),(889,103366241173637),(890,567611260901206969603140772922492585132038),(891,25503309946),(892,14352044320389790793794),(893,21542740048),(894,9924825742699498405954),(896,3318029),(897,24483625863555102978187268),(898,3318031),(899,3547409),(901,207993875794555023565875363844),(902,8523620417),(905,62870636653085369849487502),(907,3514649),(908,3547417),(909,3416349),(911,3514653),(912,3547421),(913,3383583),(915,3547423),(917,3252517),(921,3350823),(924,25501859891),(925,3481897),(927,3547433),(928,14499618272979467206722),(929,14942340130748496445506),(930,89464237222577360865640456),(931,1819512527466643500),(932,1842030525603495980),(934,1878068121400131634),(936,3579091736498750930966),(937,46732801359901),(940,125906699329709),(941,3252549),(942,129204495917209),(948,3547457),(949,32946918275626545650696196),(950,59380138115132),(951,3318097),(952,15385156568508351029298),(953,25390246441303524251942918),(957,7084401004151520624668),(958,3481929),(959,125906229469332),(960,1026940575633997924),(961,900800198816596040),(962,3984951630218375274556),(963,815235655193903188),(964,864771401797632064),(965,1143994578694602878),(967,67707889651730002742575252),(968,963850593599782998),(971,3800421139085892427805),(972,69824827367484),(974,16711139392),(976,2150158270771006118245676865765422),(978,8301940149613870915732),(980,175926223028277),(982,1035908187637710950),(983,684627416702812184),(987,1441187618913329169),(988,1008886589873487968),(991,99517749108884),(992,3121509),(993,3481957),(996,2109625644956453574011460675485704),(998,3449191),(999,3481959),(1004,1765480330611507246),(1005,579421832775745762476176982148),(1006,864775251229179968),(1009,972865490711134341),(1010,1860053722890649650),(1011,136903493230745),(1012,1040455222470844551),(1013,51177427936563469212387987540404125700),(1014,1044962122310475847),(1015,8449581680390435315848),(1016,1031448024021803144),(1018,136904768676053),(1019,8412530547011919970441),(1023,3137877),(1024,136354073264332),(1029,67076719624252),(1031,1071984270167023791),(1032,229253879201852),(1034,69823657410009289765077124),(1035,176473294143496),(1037,124825428261900238379884582),(1041,572010484694761492),(1042,1031448023216103557),(1043,67076719509564),(1046,1121518367436087446),(1047,136904567349401),(1050,119311306506264),(1058,115465033918161135642271766),(1059,106115020120092),(1060,115464960131176044106907710),(1061,227057674674241),(1064,136349710737540),(1074,1261030437329993745),(1075,136904701550745),(1077,193522570109015),(1079,1044962122311188649),(1080,1031430430090764457),(1081,7084364973704698101908),(1082,972895727750684807),(1084,116010624778388),(1086,1031442526463664276),(1087,9408893417772754944150),(1088,1067469673342738564),(1090,1720444884026662999),(1091,423386198426460168),(1092,193520556646417),(1093,8486403092793753395252),(1094,574474002033391393989526339718),(1095,983027757818548728225922727940),(1096,5030592243528567645568295047970964),(1098,153937466564616),(1100,139654687866944),(1102,8633945523490613698722),(1103,1878047777884643357),(1105,8449599696438547349637),(1112,9371972920119111884869),(1116,136904499298368),(1122,574469467638996422422275620996),(1134,761196308224704647),(1136,8449599694789079015572),(1138,7785287196512965771396),(1140,7859263343234412232836),(1141,257522661737848336671320866857),(1142,1148546563343458440),(1144,140203236565161),(1146,6493974569610130817105),(1148,136349240836228),(1150,9371972915724757041302),(1164,972895731307806868),(1169,16711852233),(1180,31433584114150981452873736),(1193,12618036868861838114889),(1194,1017928977325973682),(1195,3579091732646768836616),(1196,18858385502),(1197,12752167062),(1198,846776247090651269),(1199,210015244501054),(1200,1540282755446382614),(1201,6383316631413488566420),(1202,1711554782625964100),(1203,1720444882952806462),(1204,3416421),(1205,3468379737509561810952),(1206,436896997308571656),(1207,1540284404713701398),(1208,9408879927867479834831),(1209,3383639),(1210,12654934849062871531528),(1211,3416445),(1212,209463475421264),(1213,75867068865325044331724948),(1214,67077457846366),(1215,549494686386733133),(1216,7564052382712138514580),(1217,69825498456124),(1218,1071984270166614182),(1219,124826276812127629019258942),(1220,1540282755446104086),(1221,89464237222577360865640473),(1222,186922815889428),(1223,175926222913565),(1224,3383679),(1225,4686022493256701952060),(1226,69824827342908),(1227,1013428127551529110),(1228,7969952822025367224453),(1229,7969952822025367494789),(1230,11363464594523139842073),(1231,1540284404713701401),(1232,13208364209916567396422),(1233,977386677893398592),(1234,119302649348120),(1235,119307280056392),(1236,119303454654488),(1237,2941269),(1238,2810197),(1239,209461327659056),(1240,274854729019115366590001463342),(1241,436900846740586518),(1242,3137889),(1243,210562987049040),(1244,3449141),(1245,2941271),(1246,13134550210373355077668),(1247,3416405),(1248,2892117),(1249,8707894651363880632489),(1250,3514721),(1251,21542740062),(1252,2398355985748044693540),(1253,228704928907344),(1254,8523368657784919367830),(1255,3449173),(1256,25692699239116720285319180),(1257,28790497367),(1258,28723593276),(1259,2892085),(1260,8302007727800893153481),(1261,1058473467928977508),(1262,8191327264457543041159),(1263,2810177),(1264,14056914437307206746182),(1265,2150183033198643116711202311913476),(1266,69826236915806),(1267,8117540287063462060180),(1268,1116976830227316788),(1269,9371635122109512581172),(1270,262470492037476332793191841836),(1271,97867877499015),(1272,103366241001619),(1273,117110606307475),(1274,1261037034399662085),(1275,127005539770518),(1276,7933005284632488460420),(1277,846776247359185044),(1278,11946606655),(1279,990910129817165977),(1280,140200686010518),(1281,104464947265671),(1282,12751913107),(1283,14315051745353585434628),(1284,196271013724220),(1285,12617949332),(1286,574473094970082794893887996036),(1287,1053947328648847525),(1288,3416373),(1289,1535760461839237140),(1290,25692699239112873404039188),(1291,119307279974472),(1292,12581165904211053658180),(1293,940867074691396281538810707988),(1294,257522057164249056065618214932),(1295,436895898468384788),(1296,7969952819276588228755),(1297,69822882570171711531171972),(1298,1071984270166769833),(1299,104465350074518),(1300,1148546560659128482),(1301,3137857),(1302,210560839303216),(1303,3514709),(1304,1044941227764777096),(1305,3383655),(1306,2941285),(1307,1720444883154198590),(1308,14161330326),(1309,15384967400829514850324),(1310,15237582613719651172374),(1311,1335446),(1312,1143998428126150782),(1313,905329639316308104),(1314,3121461),(1315,137454121820307),(1316,20737638460),(1317,549472143445098516),(1318,136903559987286),(1319,1017935026519163058),(1320,1720444884831887425),(1321,7969952819276588228756),(1322,12618144956902162473030),(1323,7969898751338826875025),(1324,136903559659584),(1325,1071984268623085677),(1326,12752167047),(1327,136903425769556),(1328,136899399237656),(1329,136903425425472),(1330,869298093920936096),(1331,69823350947900),(1332,16711876777),(1333,71335183677961894102401192),(1334,7969898751339095335045),(1335,2629929),(1336,8560320698775009566884),(1337,1017933926403367090),(1338,8560262140434176311432),(1339,8560262144832491298952),(1340,136904768659657),(1341,1387154318989631508),(1342,8560320698775009263749),(1343,67074571878429),(1344,3449175),(1345,3137879),(1346,12148048020),(1347,175930383802416),(1348,3449161),(1349,31435650401713008532815880),(1350,3837359660480806305800),(1351,31435650401713008532832264),(1352,8633945525140149616802),(1353,31240779577655527425639675988981227375052806209540),(1354,972895731106521223),(1355,3514711),(1356,3449129),(1357,12618144956902162448454),(1358,257522057164172478927826354196),(1359,972895727750684820),(1360,572024229395677246),(1361,208923115077692),(1362,2398355975300804935697),(1363,46733271146516),(1364,1878058225996832845),(1365,89464348029142593159110694),(1366,1040449724912705683),(1367,77077654932437604500783254),(1368,27649646686),(1369,23019135070),(1370,436900846740586566),(1371,572010484829143110),(1372,1531270608053510173),(1373,7084410011351044554900),(1374,25502408764),(1375,8412530547011919970436),(1376,107598124516805045628854313),(1377,436900845264027708),(1378,549498532529684540),(1379,1044961022799618244),(1380,1144034165945630846),(1381,2398355985748044693524),(1382,436900846740488217),(1383,1589840494832894014),(1384,136904768675993),(1385,69824693051421),(1386,136904768561305),(1387,13825794191),(1388,436900846740488214),(1389,16711876809),(1390,136354475802751),(1391,549492487161815069),(1392,1531279404348096585),(1393,3121493),(1394,1711554781082255380),(1395,1787965337157812228),(1396,2150190453584585897409895756611588),(1397,4685909891720541683732),(1398,186922681393172),(1399,436900842579329032),(1400,3837359660480806305860),(1401,23623360609),(1402,25502916730),(1403,1261030437330010129),(1404,999917878962200729),(1405,1017933926738911410),(1406,27918327905),(1407,46733606690841),(1408,136902083592256),(1409,117658684162199),(1410,12618144960200697258009),(1411,11363577184513824161817),(1412,14610298737421724516418),(1413,1878068120527716429),(1414,136901278285876),(1415,186926976639044),(1416,12617949348),(1417,1783483730447679532),(1418,549485889286799380),(1419,136354073288905),(1420,1544748417559986184),(1421,8633927506343123763357),(1422,229253879201812),(1423,154485746286640),(1424,18858385488),(1425,1720444882952634419),(1426,382843353399721992),(1427,3800466176181677531144),(1428,153937466564628),(1429,103370500236973927715029079),(1430,262466865186185465618499870747),(1431,15975263202941212065817),(1432,1955580071587468181512),(1433,3136252751050656874504),(1434,382851049981132820),(1435,3136315801445440061448),(1436,2150190453584401461496005454520324),(1437,139650863194285),(1438,176481749901320),(1439,22065294554938933353062422),(1440,1121523316177813639),(1441,117657945956485),(1442,1261048030589820950),(1443,572017632325673008),(1444,864796144500572316),(1445,12617949317),(1446,8523409192380991725769),(1447,118761685827731),(1448,136353871487108),(1449,423386199433068564),(1450,136904567357641),(1451,1878060425221546020),(1452,959366238378950809),(1453,13356122247),(1454,1116996073828835462),(1455,314470321470415540720478142508),(1456,38219686411668413205998678092641648788),(1457,8560302678878136598664),(1458,14094456504275717333054),(1459,136904701567177),(1460,210019539738718),(1461,8486452625797618516102),(1462,972869339471618183),(1463,3800421139085892173844),(1464,7969808689242353901701),(1465,972895731106242695),(1466,136904970149960),(1467,196264503443464),(1468,1279072325979054100),(1469,136904701681880),(1470,127006345150639),(1471,140200686010534),(1472,1013431976379195542),(1473,1071984270167023814),(1474,7969952822025031950489),(1475,968391031027835033),(1476,47189743978924118719482548885188149265),(1477,99135754491495030840434705),(1478,127005539614855),(1479,1121517267924459668),(1480,864795044049420444),(1481,1031423832416747653),(1482,16040476847),(1483,12148138134),(1484,9408852906269715611798),(1485,16644841598),(1486,1017928977191755954),(1487,69824827367453),(1488,9408893419422022385814),(1489,13208332683068834390054),(1490,4686022481711024578582),(1491,572004986935320598),(1492,1144019870616305812),(1493,140200686035094),(1494,99135754595085519187116040),(1495,262468981064678267941168398340),(1496,8338788611661828890771),(1497,103372308197990951555842121),(1498,7969952822021810364549),(1499,210015244443713),(1500,1035913683047817277),(1501,900805692213436477),(1502,69824827367472),(1503,210015244443710),(1504,136904768676041),(1505,1531270607113789465),(1506,163279154626568),(1507,126037453485805520191922244),(1508,193520556679185),(1509,869298093987987519),(1510,64079746868077093224218708),(1511,23623114843),(1512,1116998822943662096),(1513,25703489630),(1514,69825498669118),(1515,9408956488511255027847),(1516,153937332346899),(1517,4685909895568832315412),(1518,9408956492909435797708),(1519,544759510679549845812714553484),(1520,4686022485558174400572),(1521,8117540287063797440669),(1522,9408812373322977894601),(1523,981897982156210240),(1524,99135643833552435346219033),(1525,12617949347),(1526,62871559003799854209179781),(1527,53199119357155448965939336),(1528,1720444884831944763),(1529,14647975849154721423385),(1530,3137817),(1531,1724930338490368022),(1532,959366236432547868),(1533,3113067),(1534,25501859899),(1535,25501851677),(1536,186923084324932),(1537,584377824689863841435209760933),(1538,2398355985746165415956),(1539,8523364151435908554902),(1540,12433582936723997425730),(1541,262470492148165809933201719312),(1542,999917329072070806),(1543,25503424620),(1544,3800466176181677662233),(1545,4685968442362645954608),(1546,25501900859),(1547,13208337187768711176199),(1548,1261054627659587589),(1549,1711554781082427469),(1550,13134568226422474448964),(1551,8560262142083443769477),(1552,194072325898302),(1553,169876224393236),(1554,108312969494662),(1555,15237560100670256332850),(1556,1261048030589820948),(1557,21475369019),(1558,175926222905361),(1559,16644579454),(1560,175926222913583),(1561,31433842382078812268691464),(1562,8302003195060381991060),(1563,1148545463832068262),(1564,1720480069539807326),(1565,10367538587771379154952),(1566,193520556564503),(1567,69825498693692),(1568,99135754586070623149162501),(1569,269902968788186869195566759980),(1570,33551602663459632861003820),(1571,193520556695625),(1572,13171443665532405186568),(1573,68916741670855888258367620),(1574,194065480204296),(1575,7969862725840342794376),(1576,14905446628855839596585),(1577,127558852821167),(1578,117110941851805),(1579,7969952822025031950483),(1580,8412688192242479177875),(1581,532539),(1582,69825498693694),(1583,1026924081281597608),(1584,382843356084420668),(1585,1031441426146336915),(1586,9187518998430524686487),(1587,8523620412),(1588,1144019864978456636),(1589,436900846606368788),(1590,16711868617),(1591,139654822863034),(1592,999917878962102407),(1593,886453928013460644046087454726),(1594,572024230268117086),(1595,210015244632158),(1596,229254953082957),(1597,70730019575680607756501149),(1598,7674638256168252850309),(1599,1441187618913361937),(1600,104465551450281),(1601,1148538315999994054),(1602,229253879136276),(1603,1148544913740734662),(1604,1711434935858372661),(1605,7859218307238809895077),(1606,1585320401457192977),(1607,1585320401457225745),(1608,846776247694631065),(1609,7969898762884168753285),(1610,314468205850262746365067599880),(1611,972875386315767943),(1612,572008833883742237),(1613,436900846606131229),(1614,127008962560169),(1615,16711999704),(1616,972895730300928153),(1617,63778253305456582278062212),(1618,1035950523265114246),(1619,972885831676248197),(1620,1049447026616762533),(1621,136904567333017),(1622,972865490711117959),(1623,553996086789464086),(1624,436900846740406294),(1625,1044961022799421613),(1626,9187550532977523703905),(1627,193520556761168),(1628,31133566520765790011670601),(1629,1062977070912282788),(1630,9150490364358582894632),(1631,1121526065091354820),(1632,972895731307823254),(1633,7084364959959796064320),(1634,13208620914545437368393),(1635,12544240880419002884121),(1636,1035932380047982760),(1637,1121527164602982497),(1638,272378244514564324466885181462),(1639,117110136406173),(1640,136904567349449),(1641,257522661737839327822798422036),(1642,31133566480230643780583444),(1643,8449622216635707965641),(1644,1013430876867567764),(1645,1031423832416821381),(1646,972895731307823239),(1647,1531279404348022804),(1648,53332421566486),(1649,208928684646445),(1650,1126026915805282482),(1651,46733271130132),(1652,990910679573217413),(1653,229253879316548),(1654,69826371133534),(1655,238045945315348),(1656,887312492832915590),(1657,9187271275161513533573),(1658,1049450876786745509),(1659,53332153090070),(1660,8117540287063193264261),(1661,69823350947869),(1662,8781695141208057831625),(1663,11363577191111095369757),(1664,70126147164355531113824388),(1665,7969898756286629200020),(1666,8449581680390569533588),(1667,70126220946839223790018693),(1668,972895727280791687),(1669,175930383802428),(1670,1144037465621381325),(1671,1540281106178916377),(1672,972895731106570390),(1673,108202919607636519910301769),(1674,129207113228457),(1675,972894631594926228),(1676,1044928033423761544),(1677,1441187619047546897),(1678,959366236768223379),(1679,999919528296767623),(1680,1121518367436087431),(1681,574473397570472581674774593668),(1682,129207985643689),(1683,1261048029516054545),(1684,136902687924377),(1685,1022438075987951764),(1686,8560262141533687939208),(1687,4706083593994918282795631124742276),(1688,8449599694788474871961),(1689,968373436022988947),(1690,990910679572709523),(1691,108202919607636520111628361),(1692,8117288054694580748349),(1693,208915732537373),(1694,136904701575337),(1695,12617996332616565071891),(1696,12618036865013211799574),(1697,999919528229519510),(1698,4685968444013859700798),(1699,62871706577752443885592712),(1700,7563957791726800871560),(1701,1062977070777794597),(1702,534855084371945943980223701127),(1703,23623114839),(1704,616563660990074482535658275016),(1705,97867676172351),(1706,999919528296767638),(1707,11141300371),(1708,70126147096801536703266948),(1709,208915396993069),(1710,1044962118485704840),(1711,7969898751338826875015),(1712,1013431976379072665),(1713,8302007697010741919892),(1714,1044961020786090148),(1715,1540300897388216390),(1716,7969961813278951940243),(1717,436900846740611094),(1718,140200685912214),(1719,31133566520765789206003734),(1720,45640750174646680762785830),(1721,106114818891945),(1722,572010484829143062),(1723,28790497374),(1724,549492487161913373),(1725,105011884073054),(1726,1031423832416788613),(1727,136904567357609),(1728,139652338819167),(1729,136352395403361),(1730,1044931881915711623),(1731,1044931881915850887),(1732,1071984270166507670),(1733,1116979029519540358),(1734,1144037465621504206),(1735,1031448573777617060),(1736,262463237744553761983627837444),(1737,628944875140655635248625090734),(1738,4685909891720541618196),(1739,69826371133527),(1740,262470492037476332790507159556),(1741,99135754568063921825587268),(1742,122060287959187),(1743,11363649242107862130708),(1744,66801121450496542247518344),(1745,2211045120615058287348242096439340),(1746,1044931881915957381),(1747,118211661512857),(1748,38883833842328280688153713251624009861),(1749,423386199433093140),(1750,14647012045846229434372),(1751,119687567288493311217205314),(1752,8633932004994613264534),(1753,77078245444454833737531554),(1754,17614096571487847391846150224063021060),(1755,990909029500002437),(1756,8117526774614708363397),(1757,963883583378350217),(1758,89464348029142593159110664),(1759,1058449278673240198),(1760,118209446723737),(1761,972865490711109768),(1762,63473212966837899439544735333379162156),(1763,7748194942240954458372908090081324),(1764,1925313),(1765,41376988309532134519945689472237379609),(1766,972895727750684808),(1767,1035932379846656168),(1768,7969952794534355206277),(1769,15385134050510213890067),(1770,7969961830870668173448),(1771,16712032352),(1772,1925351),(1773,4381493223491685054086858595696774),(1774,1261055729318830105),(1775,12752167078),(1776,2251609936497372893390938420232236),(1777,1035941177416278183),(1778,1058444874183352345),(1779,15089914069593136472110),(1780,11806208970290171781141)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755731,get4 s2755731 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755731 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fd448d82411bc9 0x23544a581d1048e 0x91e3ae883f1b92 0x22f46e48aff11a9) (w 0x1d763ae883f0482 0x14b41a1826f1215 0x250c156875d1236 0x23540e882151bb2)) (q (w 0x24ec12088bd1b92 0x91c492894b1a4a 0x2bfc48d42419a2a 0x253c4c18930848f) (w 0x252c1a186c70da2 0x23aa137cdc911aa 0x372c41f475d8c06 0x1a4c5e089310a4a))) (q (q (w 0x134427a86710da2 0x9bc45e82e70d1e 0x18e4223863b09a6 0x2c6e488a711aa) (w 0x74413582410462 0x1cd2135c94b1bb2 0x1dc2be823d1036 0x1a4c4858dcb0c06)) (q (w 0x24c410a82ad14f2 0x250c363894f0da2 0x246c338820d107e 0x252c6ec81d104d6) (w 0x372446a8241114e 0x18e431a85d683a3 0xf6c56a890a847b 0x250c106891b0dc2)))) (q (q (q (w 0x249431b8639196a 0x906363894f15a2 0x375a135c3431305 0x1ba439842418482) (w 0x28cc09f8c7304df 0x1d44032806d00ee 0xf6c2ff8c950f62 0x250c24585ab0b72)) (q (w 0x242c65a86750afa 0x1fd453c8931124a 0x18e431a86370a52 0x90441f81d111e6) (w 0x2f546e24671929e 0xb9c52e8dbe8fa3 0x338c19987d106c2 0x25dc63c8991157a))) (q (q (w 0x1eec3d987b10ed2 0x44c33a848b0b5a 0x18d431b8cb51286 0x23540e888f30c72) (w 0x246c4a786970da6 0x375c36386930ce2 0x122c3018a8a8227 0x19d42be80771286)) (q (w 0x24c4492890b196a 0x18dc29487f514f2 0x20fc0e886390c6a 0x19d23e8c94f0482) (w 0xeac3e8843d083a 0x24ec4ed85d5114e 0x18e431a86370226 0x44e34986c703a2))))) (q (q (q (q (w 0x90441f8671048d 0xbf220ec6d311aa 0xb7c24585ab13ae 0x249434786750afa) (w 0x14a43fa84df1262 0x253c0e886370c76 0x175436988d50686 0x8f40f086350c72)) (q (w 0x44c45e841d1276 0x22f412386c70d26 0x20fc36988d50226 0xf3c27541138482) (w 0x254c33e8d1283a3 0x22144028a810f9a 0x12ec26a423d8afa 0x44c31488a68483))) (q (q (w 0xd0c62f88bc848f 0x1b4c46a82650666 0x44c30d82470466 0x9960928172848f) (w 0x1b4c46a82470f31 0x3542123c6c7129e 0x189c22384430b3e 0x44c30786d10d22)) (q (w 0x91e12389250d8e 0xd0c3d98bc71179 0xf3e40585a70666 0xf3a20ec585129d) (w 0x17f4123891b075e 0x186c49d8b7511aa 0x24c420e894f0d2e 0x1b4c08986c70da2)))) (q (q (q (w 0x91e4e3838a8227 0x2b821e7c5730499 0x10f6354841d95c6 0x8fa221c1eb05f9) (w 0xfea223c38b14de 0xebc26c463580b2 0x172c0f885c68c6f 0x171e17082fc83e3)) (q (w 0x18e62c0864f0d6d 0x18ee08383af1475 0x13da338c3af1801 0x161e1ed84c10b0e) (w 0x31423e8c6e70fa5 0x31441c547d38dd2 0x79c15a823e907f 0x126e604849a83cf))) (q (q (w 0x229e0f683b70b95 0x1d2a45ec4930b59 0xaf403680650dbe 0x44e089894a857b) (w 0x16d23a5c0770825 0x51437544b38966 0x1741fc48d5827e 0xda41b2874691d7)) (q (w 0x242e01984f291e7 0x179a451c12f1145 0x5d214cc299053a 0xcc1e645e78252) (w 0x24962918d029237 0x24c6616849113d9 0x26f2132c1bd04c9 0x250e570893b875e)))))) (q (q (q (q (q (w 0x18cc12d82e50fc9 0x2a4c1f0847484b7 0x4573825b1612 0x651989730976) (w 0x282a12dc6410d55 0xd0418242e586b2 0x884322447583d6 0x96e1a3825a8c67)) (q (w 0x10921c0cc510701 0x8bc2fc494b8c22 0x1a5461c831a929f 0xdcc0ed8270937b) (w 0x44c18d831d06e2 0x276e173831c93af 0x2c4a537c611186d 0x1a7c5f842b18562))) (q (q (w 0x1a7c19286ba9517 0xac615b82b08d3f 0x2c4a15bc33b0b8d 0x8722e3c36306ce) (w 0x8721c1c38306ce 0xf5c1ed84350e66 0x135422986b0843b 0x360449a43bb8776)) (q (w 0x2a4e0a484fa8e67 0x2dd60ee81db0631 0x2fc635884530c89 0x1752549c3dd1525) (w 0x9c2600c5bb0c0e 0x44c58d42718226 0x2a460898a909637 0x283a1a9c11306a5)))) (q (q (q (w 0x44c5144a0f8226 0x2e860898ba09453 0x23b243fc11310fd 0x44c00448ed8226) (w 0xb1608982c48013 0x4a007c113001d 0x44c63d40138226 0x1f6e08987da9813)) (q (w 0x36c244ec1131139 0x44c6d94c2d8226 0x30e60898da8986f 0x7d2089c113155d) (w 0x2a4418941f584f6 0x2d40a4810e84f7 0x31ee4df8ae0955f 0x2d8a4d6c9ad1a81))) (q (q (w 0x2cda64ac0930c56 0x7ec20a4d0380c2 0x7ec6b244158c3e 0x16e42e44d158c3e) (w 0x305e60b8c729a4b 0xbf26b2c3430d61 0x41c45b4da98cf6 0x36a43564db1906e)) (q (w 0x7740ec830e9b53 0x325629a8c949b67 0x32026dfc5b90b95 0xb9c1ae877b1452) (w 0xb3c127477b90da 0x13c18c8a2903ee 0x28a458d89fa9b8b 0x15fc45b49fb86f2))))) (q (q (q (q (w 0x280e0a78a029b93 0x372e08a81210f71 0x375e16182cf04e1 0x275a6ecc1ff1621) (w 0x37ae1898de583ee 0x44a6f6cc9d128d 0x4b43d741139452 0x15323d7c8210236)) (q (w 0x13c1274def8d32 0x6fc0e3880c9be3 0x20361b88270838f 0x27dc345861310dd) (w 0x37d617389f69be7 0x37de4fb868b10dd 0x375c12a4df98c32 0x189444e82569bf7))) (q (q (w 0x2032438c1ff10e2 0xec46da480d86e6 0x195614e8654913b 0x27dc20d82ed1bf5) (w 0x36d631582271bf2 0x25d61ed897509ed 0x21a2439c2e710e5 0x2e8a6fdc1d9150a)) (q (w 0x17e24ddcd411376 0x14cc349488d911a 0x4044204dfd8c5a 0x2c6c5054dff90c2) (w 0x25444fd8319043e 0x380636889fb85ce 0x22fa701cb5b0bf1 0x38044608e058d92)))) (q (q (q (w 0xde43994e079bf6 0xc3458d821f0632 0x13d47038dc905ce 0xa0c51447339bf6) (w 0x1e2a703c319049e 0x16f4364868f01d6 0x256c52e82270656 0x1dfc55d887306be)) (q (w 0x7f417387bf061a 0xdf40788b9b150a 0x382e2bf89329c13 0x383643181011085) (w 0x29060788ba91482 0x382c54281fd0d8e 0x38261be80f11c12 0x23046e4ce051b91))) (q (q (w 0x3c42c887331c12 0x36c19b86f49c0b 0x26cc40586510f66 0x1a5c25d8ced0b4e) (w 0x214206dc6e107c6 0x12ec5d345b38b66 0x2ea4705c13b1c13 0x383e078837d0d66)) (q (w 0x13da708c13b174d 0x1b4445f4e139116 0x36c45d4e159c1e 0x185c6fb40db915e) (w 0x1b841ea8e1101b6 0x271443540db8976 0x385406d88b69177 0x36e70788bf1c0a))))))) (q (q (q (q (q (q (w 0xde470089b31269 0x87c5cb83190276 0xb9c25d830d1636 0x38063df81129bef) (w 0xe9a707c8511741 0x38462de868f01d6 0x28a452e8319044e 0x7f452086a31742)) (q (w 0x1dfc6fb8a850f7e 0x29061be80f105ce 0x36c5208b0d117d 0x36e0788dfb1c0a) (w 0xd8454b88070d75 0x1a5c09d831912c2 0xd6458d8ba9043e 0x2906173830d0d66))) (q (q (w 0xb9c3df89d71751 0x1e8c4bb825c9c0b 0xc34702813b12c2 0x1acc07882e70b22) (w 0x101620288be9c2b 0x1dec46c4e159c2a 0x20aa3bdc18d06b2 0x21345d081010fba)) (q (w 0x35cc54847dd91b2 0x7f43bd87dd1c2f 0xb9c542830d0f7e 0x1b2c45647dd81e2) (w 0x38543ee88bf1182 0x36e0788dfb01b6 0x164403083af12e9 0x6fc3d2816f121a)))) (q (q (q (w 0x25143bf893d0976 0xdac6ca46cb9bea 0x1b2e2d986cb1266 0x21043d2c143174d) (w 0x36c25d86cb0fbb 0x25d625d87a48d97 0x1b2e36581231082 0x2c5270acb9f10c1)) (q (w 0x385258ac6970692 0x371418e46cb8d96 0x46c09688f9044a 0x254444982e713f6) (w 0x16cc70049fb8d96 0x23e22d9c89305ce 0x45c42889ef93de 0x16ce17385b3024e))) (q (q (w 0x115c00c83e30001 0x65427d86b102fa 0x1c844b987fb0322 0x1e7c3ca8a2f0b12) (w 0x12ec26b8b3716a6 0x23dc4a285b90003 0x13ee09d877f127a 0x28a40fb8d031c0d)) (q (w 0x4ec27d82270632 0xccc44982e70976 0x282c44982e71c02 0x2d0c09b44fb90c2) (w 0x134c681c0e10b13 0x19dc4ea4dc589ea 0xccc26b8001145e 0xc2c0a188f70976))))) (q (q (q (q (w 0x44c6fa81f7128a 0x16cc42084fb1b8a 0x1b2c4a889fb10c2 0x617380db1126) (w 0x53c1bc8ba70f15 0x2e5c18c813b0296 0x2a1458d81fd043e 0xb9c0918c911bf6)) (q (w 0xa846f8815889f7 0xb9c58d821f0632 0x23941d489548b67 0x381408d812d06f6) (w 0x2e5c18e81db044a 0xb9c3598e0b12b6 0x1ccc6fb46cb86fa 0xc242d947339bf6))) (q (q (w 0x19cc12a45b38236 0x243c1d5862d0852 0x19ce2dc8cd3143a 0x185c12a86690bf5) (w 0x28a449f8673128e 0x29741128b5b009e 0x37640f081f702b2 0x12ec27a85b31622)) (q (w 0x13d4581811b05ce 0x2c440fb8ba08ce7 0x76c1128b1b0f16 0x4b43398b97063a) (w 0x13ec36587330236 0x417380db0976 0xb9c1be8aba89f7 0x25ec70846cb89f6)))) (q (q (q (w 0xc64399c21f044e 0xc340fe86cb14ba 0x1b2e173877f150a 0x53c0938b150029) (w 0x3842c480e10976 0x36c27a84d30d96 0xdec5ba401589f6 0x54133c26704da)) (q (w 0x216200ac6b306fa 0x12ec58a8d950da2 0x36c00a895b06c2 0x21ca00ac4fb0002) (w 0xb9c186877f0e66 0x243a2c4ca8503fa 0x185c316894719a6 0x28a4507893f04aa))) (q (q (w 0x2974112804f0652 0xc343df81e10b12 0x12ec6fd877f150a 0x381c3c5458985ce) (w 0x384173812702d2 0x5a607081590612 0x2c443c581f71451 0xb9c18c81691696)) (q (w 0x2dbc3c1416981c2 0x134c09b87ad1a52 0x1cce0938b428d97 0x89c070813b0d96) (w 0x36c1be858902d2 0x13d400084fb002a 0xc0a7813682d3 0xd7c5f5478381c2)))))) (q (q (q (q (q (w 0x1e0c0b4826104da 0xdf406d84d30b12 0x5a600a84fb0002 0x14f2130c37d1675) (w 0x177434982570842 0x1a3a210c6230d92 0x98421085bd0d7e 0x13d4269811701ca)) (q (w 0x1a54613426185ce 0x1a3c3c08ce70f2a 0xe8c3d684d70bb6 0xea42228439087e) (w 0x8940ed84bb11ca 0xa341308cf3063a 0xc2419482710506 0x76c55d8df50666))) (q (q (w 0xdf44ad8b97063a 0x2ec43c5426185ce 0x7dc2de811304e2 0x9845a58b111bb2) (w 0xc740ed82251576 0x5a46fa895b172e 0xdf400084fb002a 0x2432000c2e701b6)) (q (w 0x26fc26c83af1486 0x25442c889610f46 0x23e4112804f16fe 0x12ec09d82e50236) (w 0x376449e895d05ce 0xb9c6f5401586b2 0x9860fb880c82d3 0x540b4811b13dd)))) (q (q (q (w 0xb9c46b835912ba 0x1dec2c88a40802b 0x5a61738dfb061a 0x258454b880712bd) (w 0x1e2452e83610b22 0x29740ac42e58276 0x7dc27a82e5101a 0x13d42d98b110ce6)) (q (w 0xb96096811b0246 0x1e22184c84710d9 0x2c6c1128b1104c2 0xb944ad8b97063a) (w 0x5a408d812d0612 0xb9c06d818d002a 0x2dfc4a840158002 0x2a44356821f0d2e))) (q (q (w 0x282c44982e70666 0x5a626b8a2f0ff6 0x3843c1873311f1 0x235c0b484f509a6) (w 0x203451341698976 0x2c42130c3571522 0x5a4130c2611bca 0x5a6173889311ae)) (q (w 0x4ec2c4859116a5 0xb946618d0285cb 0xb960b484f509a6 0x1efc548880d1901) (w 0x385a184c2e7061a 0x185c365442185ce 0x2d2c09b816b0d26 0xc2407087830842))))) (q (q (q (q (w 0x4ec0b484d305ca 0x2dd41c68bea85cb 0x2332172c2e510da 0xf6c4638dfd1a9e) (w 0x1fec35686770bd2 0x26fc5178a330f66 0x12ec19984d70f2a 0x3944aa82708613)) (q (w 0x37643c481f70b7a 0x2aec1848b4b1622 0x2e5c4ad8df511a2 0xc7411281db042a) (w 0x76c13082e702d2 0x400a82e5063a 0x22da000c0db05ce 0x22fc44586e10da2))) (q (q (w 0x5a66e48b52802b 0x36c70588c10276 0x36ec12a42618002 0x9c41678db505cb) (w 0x21bc34982a90906 0x1a2c18f8617130a 0x384a154c31d05da 0x20144148a811a52)) (q (w 0x12ec5db85910f4a 0x22fc43482610552 0x2eda184c4f50002 0x1b8c45b438d8be2) (w 0x20a4694888b0d92 0x22fc25d81690286 0x1b044c241699182 0xc2446081690c2e)))) (q (q (q (w 0x22fc06d831d063e 0x520b4c2610002 0x35d445b4015844e 0x22fc25d80151bfa) (w 0x56000801484c3 0xda41b286f50f65 0x5142be8d950b4e 0x37f441488b7027e)) (q (w 0x1a5c13080151a52 0x22fc45780db0976 0x5c37440158002 0x2c3400a816881b7) (w 0x22fa00ac001117e 0x5420241698da6 0x19742fb40018002 0x9862b28800802b))) (q (q (w 0xc2625d89ad15c1 0x2cb2202c7a31a81 0x7041cb44fb88ae 0x107620e86ac8acb) (w 0x24d22c4c2db103d 0x2c6c18945b38d8e 0x10dc69745f18246 0x2704570467387fa)) (q (w 0x175c01b88808d93 0x7dc13846cb8bb2 0x1b86186831305d2 0x286426a46f59636) (w 0x19dc3fd86a88e67 0xed426a8733145e 0x2c7c0b243b58c7e 0x1dee61d81648e67)))))))) (q (q (q (q (q (q (q (w 0x2b823c0c22511f1 0x15b41304783945e 0x191c1df85dc84c3 0x136417b85ca8adb) (w 0xbde4df89690e9a 0x18ac3d6c41d1219 0x375c17248298976 0x37cc17689850906)) (q (w 0x1eb2172c22713ee 0x1b344a886970976 0x2eda3d6c0010686 0x425d82f71006) (w 0xbde2dc89510d2e 0xeac64a8aff1081 0x385217bc00105ee 0x36921ccc399037e))) (q (q (w 0x27dc51182ed1bae 0x382409d82271bf2 0x24f444982f7128a 0x24f441487ad12a2) (w 0x254434b80010686 0x11ec1fe42f78d9a 0xaa23d6c42b085e 0xf8466642a9844e)) (q (w 0x235421a458d8b1a 0xbde36882f69053 0x20141728a811765 0x2e9c2c88bb70276) (w 0x12ec486889309ea 0x209442848478c3e 0x12ec3ee88470732 0x19841fc42f785ee)))) (q (q (q (w 0x1b4417b8b9a8733 0x198609d8cf685ef 0x1ecc6a747dd8976 0xebc434c811108f) (w 0xa242678b1690e7 0xc6c35f86c10d1e 0x16f40fc88f905de 0x18ac4768d8704ae)) (q (w 0xb3c439890d0126 0x1f7449e88930226 0x21041be83430db2 0xbdc499800115fe) (w 0x1de45d6890c8d7f 0x95c40880610126 0xb3c68a81fb0756 0x224c4788113128a))) (q (q (w 0x210435f87dd0c3e 0x24cc36c8aff0686 0x44e17b837d0002 0x12ec67b8ba71269) (w 0xbdc35fc13b0d8e 0x1e6449a46c18226 0x21ce00087dd8686 0x27b4689829b1745)) (q (w 0x1f2c1548d9b128e 0x204432088970ef2 0x19dc34b86990d36 0x13d420e83af0f0a) (w 0x243a1dac4bb076a 0x56c05a83b51a52 0xd0c439826b127e 0x1b0408982f70002))))) (q (q (q (q (w 0x24d21dac1130d8e 0x44c25d86c70f4a 0xed417b883705ee 0x2bfc1358a608d37) (w 0x44c1da869b0002 0x1a6e5ad83a4876b 0xe323c2c4bb1971 0x269c1ed88738976)) (q (w 0x20da440c6230d26 0xaa449688810f4a 0x220c25d84f5126a 0x44c1da86c10d8e) (w 0x360455a46c185ee 0x243c172894707b6 0x188c25d84f5112e 0xed435f8d290d8e))) (q (q (w 0x1b0413582f70226 0xa41dd46bf8002 0x26fc4bb881109ae 0x33dc3d981470292) (w 0x14f41ff857f0b4e 0x12ec27a84d30d7e 0x188c34983430b7e 0xed43608aff016a)) (q (w 0x44e00082f70226 0x369217bcceb1005 0x1b5c46b43b58cd2 0x233235fc9330777) (w 0x220636886c18da6 0x2f2a35fc1130d7e 0x222e356895f0666 0x30bc457c4bb1ae9)))) (q (q (q (w 0x1afc08988d70276 0x26443fd888a91cb 0x3c426b8795145e 0x12ec27a84d31122) (w 0x326c430488b8d2e 0x15f416c888b037a 0x210436785a112a2 0x235c00086bf11ca)) (q (w 0x21ac4a8488b8226 0x41c26b89bf0f66 0x444586cf0976 0x21ae35f811311ae) (w 0x31aa322c7d10c89 0x19443a386e9021a 0x319c19d834b1b2e 0xaa446881470292))) (q (q (w 0x230c00084bb09ea 0x4ec46c857d10da 0x44c43588d9115e 0x1b4c43586c70d7e) (w 0x9ac4a8400190d6 0x1afe57385c68227 0xe123e8c6cd1265 0xf6c3714817902e)) (q (w 0x7640ed82508dc7 0x21bc20d825490d7 0xf846cc488b844e 0xb0413843e187c6) (w 0x5413842c1859a 0x22460858862802b 0x2e2a364c6c90b45 0x38418e48af892e)))))) (q (q (q (q (q (w 0x23b633f8a1c91cb 0x50c2c88b1912c1 0x22761cd889c91e3 0x17ea478c07711e1) (w 0x1fc47c49558cb6 0xf1410485d892bb 0x6540518b8892f7 0x269e2ee893c8147)) (q (w 0x26f24d6c0350421 0x140418249bd8d0e 0x23c608388f08a03 0x24324aac3e912a9) (w 0x25724e0c60f0c22 0x196c67e495d8116 0x27be3008d2493ab 0x9c24fdca2b1645))) (q (q (w 0xf6c6b34a1998a6 0x289e3038cba9447 0x17aa031c06302c9 0x78c17e45eb8f9e) (w 0x27ee4fd8aca8f9f 0x1342515c55b0315 0xbfa076c0ed0aba 0x146c5a6455d9646)) (q (w 0x29862cd8d429483 0x35f257cc51915f1 0x18742b64b0385ce 0x255630889548adb) (w 0x3752231c60108c5 0x18444ea4b0d8a32 0x2c7e1cf8bae93ab 0x35425a6c4c11a1d)))) (q (q (q (w 0x2d40874b6f8a2e 0x2abe0a18aae821f 0x1b8237acdb30de9 0x1c61c46e197d6) (w 0x278e1cd89e296eb 0xf82445c6191115 0x184c17243e1873a 0x8761ee821c85cb)) (q (w 0x1d725c5c5ff1a6d 0x7145ba475d875e 0x227e1a6889e96eb 0x8725d6c14319ed) (w 0x120c475421d873a 0x23ae3068c9d05ca 0x1296252849d0011 0xc025d7c4bb18d5))) (q (q (w 0x27ec1c24bb183d2 0x1fb63f686bc93f7 0x383a399c0710e65 0x224c1738b030f7e) (w 0x2f2e04181709767 0xc6a5d2c1431749 0x300c5134beb8d16 0x1fb427b4a278b76)) (q (w 0x1af23f6c36b0b22 0x1a2c326832106c2 0xf5409d85f90bf6 0x25cc4c88a9b09f2) (w 0x19642fb4c038afa 0x309e0ed81df112e 0x27ea61cc3411305 0x1c440e49fb86d6))))) (q (q (q (q (w 0x1dc0f58b309877 0x4fc61183009663 0x1c143984c2385c6 0x320601a84f28e0b) (w 0x352648c3cb14fa 0x11cc6f042c5858a 0x327662883889937 0x182e2dd860b14e1)) (q (w 0x2caa150c2a104e1 0xd8432685fb130a 0x300c33c89670d6e 0x2cae4c889730afa) (w 0x300e1d483a510dd 0xc820cdc19b01a1 0x184c5954cb985da 0xb8417f4cbb844e))) (q (q (w 0x334e08e88f89987 0xcfc18282750715 0x3c00983a284eb 0xf1e1e583c70892) (w 0xe7e1ce839f09ed 0x211444784730a8d 0x17418f447389fa 0x1941ee896a8a8f)) (q (w 0x18e0a2806287bb 0x259a675c14507b9 0x11cc42284f9053a 0x33ce6f4823e88e7) (w 0x11ce4b9899108e5 0x33ce3b4873f19e5 0x2d436d87090221 0x2b9c0a4888e8223)))) (q (q (q (w 0x33f634082fc8e13 0xbfa521c0931485 0x1c3c50889731312 0x289a681c1610e22) (w 0x7dc1854a278c0e 0x2074039890c9a1f 0x2a6e3408a9a9a27 0xc6418d82151ae1)) (q (w 0x210c608890e9a4b 0x140628081669a53 0x2432697c34101fe 0xecc2e54d379bba) (w 0x340a0f6c60503da 0x4d26a1c0f10286 0x7ac6974d5181c2 0x35c638888949acf))) (q (q (w 0x221a224c449074d 0x123421a48878b22 0x124c6d74d758926 0x1d0c6284d7d8b4e) (w 0x365624687429b0f 0x365e1b482af0711 0x10ba164c2c904e1 0x34126ccc52f0122)) (q (w 0x51c3844d9b8a5e 0x1ac46a4709911e 0x36ee03589f49b6b 0x26444b9846f0b55) (w 0x37163b98d9e88df 0xd161a282b50715 0x1ada6e4cd5909d5 0x8bc2fd46558caa))))))) (q (q (q (q (q (q (w 0x76c52188768d6f 0x1af61b786bc90ef 0x290e3188b8b1281 0x2e8c3a0829b0fb1) (w 0x37b23a0ca431716 0x1baa3ecc3d507b6 0x10a2521c10301ea 0x1e2a5c5c6250782)) (q (w 0x18945384dd5823e 0x164433c89529baf 0x37864c8897314a2 0x10926f2c1291ab1) (w 0x305a6f4c42f00a6 0x129c0044c1784de 0x1b46204deb893e 0x5141f184fc9883))) (q (q (w 0x34fe2618d3e87c7 0xcc2259c1c30965 0x89c6ef433186e2 0x29464018a509bbf) (w 0xf6c443c077110d 0x354e10a8d529bdb 0x2b12603c153180d 0x1a0450e4df18686)) (q (w 0x7ac30283af153a 0x179e04585e6943b 0x2e4a281c5031471 0x1b1c4a44a398266) (w 0x196c5c14a9d929a 0x37c61b58df09707 0x25226f9cc1f0745 0x16144f24df78da2)))) (q (q (q (w 0x37f64978df98c5e 0x582700ca7b09ad 0x37dc6fe4e07820e 0x198c1444a9d953a) (w 0x198e12f8437094e 0x13aa6fbc63d1911 0x2926f2c4f31bca 0x2d6c1fc40a588ae)) (q (w 0x17e418e865b0a0e 0x17c19044578bee 0x37f61f3850880bf 0x1dc3a28295047d) (w 0xa1c5354e0983d6 0x146c6fe4e0b8bae 0x307c1d34dfd8b2e 0xf9c6fe8c711b3a))) (q (q (w 0x12762cb851b093a 0x167a626c0771899 0x155e287850d0aae 0x167e1e086250bb9) (w 0x383e0ab81550745 0x6e0b2801b02c1 0x111e15a8347088d 0x384625a82d501b1)) (q (w 0x13cc27785510ae1 0x1f3e1a587ce8aa3 0x2c7a709c68d1a2d 0x137426b803f003e) (w 0x302a70bc16102ce 0x4c466c42b38566 0xbbc0aa80ee99b3 0x1d846854e19899a))))) (q (q (q (q (w 0x244a31dc63b1c37 0x20bc47e4e1d8da2 0x8945b686c30722 0xc744ad8787049a) (w 0x3812126c2e702a6 0x256c12687bf1452 0x21ec48882b902a6 0x2eda126c2e702b6)) (q (w 0x1b4c46482b997a6 0x247c36889130afa 0x1762126c6c7049a 0x9ac48946c38c12) (w 0x297c12688b30da2 0x15fc561424d94c6 0x15fc40d87b09167 0x3840ac481b996e))) (q (q (w 0x29a46f688a091fb 0x14f441986c7123e 0x93427a83ff0b42 0x14f464f89169143) (w 0x93427a83ff0b42 0x3572450ce1d1142 0x11646c94b6d8c2e 0x343c4064459886e)) (q (w 0x32de4ad82e70842 0xca4507864b0ce9 0x13f445a830d061e 0x36042d387b112e6) (w 0x1a4418c86c71676 0x11ec09d83d51996 0x10dc241802b01d2 0x384296805d07f2)))) (q (q (q (w 0x19f431b402b86fa 0x77c2fc4691943a 0x2dcc6f948b583b6 0xfb45568523084a) (w 0x340630d8d009997 0x99e44986c704cd 0x77c0ed800d1119 0x7640ee8b58911b)) (q (w 0x77c0ec85d683bb 0x2be4652850c9a1f 0x329628c84c502a6 0x363a238c47113d9) (w 0x34ea6aec1df03b2 0x11ec1fd4a45948a 0x23e436982669b1f 0x3600680070022))) (q (q (w 0x65e0ef81d9032d 0x13ca0efc1070d21 0x16645c042678ad6 0x33662b58cd88d23) (w 0x364e07b81050dd1 0x37626f9c51709dd 0xb9c3474e1f8842 0x388e29684ea9c43)) (q (w 0x13ba133c52b04cd 0x16c5bf4e258252 0x1e4202dc2e71756 0xc323c8c14b029e) (w 0x25dc3584e278256 0x33d42774e298ec2 0x345e1898cf59a2e 0x110a6d4c9771b51)))))) (q (q (q (q (q (w 0x1ce650889770e72 0x13526d4ca111b51 0x24ee4df89691276 0x1a3434986271a2d) (w 0x373a68bc5311c4e 0x2aec1af886704d2 0x2afc5b88395033e 0x345c18382850a62)) (q (w 0x32a434943079956 0x345c142830709e6 0x247c4f587e70a62 0x18a468c43079182) (w 0x86c38280c086bf 0x9ba060c06500e6 0x57c620821b01ba 0x30438c877d0086))) (q (q (w 0xa6c39381b908ee 0x33343d587a706c2 0x50c4cf8d251ade 0x17fc1ed82e71b02) (w 0x8cc42188fb0b72 0x14b4487893f1182 0x145c4948529126a 0x302455d4043923e)) (q (w 0x17ec0af8b9501e2 0x1d443dd83d50e32 0x3061738497191a 0x17ec027802b0f15) (w 0x9c41608b9504aa 0xaa430b8529126a 0x236411382e70a2e 0x225c4608ddf101a)))) (q (q (q (w 0x1e2c03d835e8057 0x9a419486e1023e 0x243c060881f0056 0x89c30b89290a5a) (w 0x377c40682a90276 0x145c6c088971182 0x952015c529126a 0xac03080730b12)) (q (w 0x185c296890f044e 0x7dc5348043128e 0x230448f81ff03fa 0xae4a883071086) (w 0x353a021cbc5047d 0x1dc44a87190f76 0x243c49489351156 0x210c29685290a2e))) (q (q (w 0x3061f98b8280f7 0x1fd206ecc9f128d 0x24a406f81b98c36 0x3743138d2884d3) (w 0x22ac42182690d26 0x2304183802b00f6 0x25442f7891f12a2 0xe42e882108057)) (q (w 0x9a61e0821080f7 0x143441684811591 0x218c09d85670ade 0x22642628d2f02ca) (w 0x1a3a137c0770e22 0xb7c2e6826318de 0xd418082110416 0x7843498cf501e2))))) (q (q (q (q (w 0x36a2160c95105e6 0x284416043018686 0x22ac0f084c504de 0x25444218adb121e) (w 0x784180889884df 0x35f42d642c192a2 0x27d407a814515ce 0x1c443d9816702ca)) (q (w 0x253413789290582 0x243c455807711f6 0x1b4449a884315b6 0x33a4134426f92a2) (w 0x26b4279426989d6 0x320203dc07b0c42 0xf046ac42c18072 0x844134807b060f))) (q (q (w 0x2f7c431407b8582 0x138c36988d91a5e 0x9a642184c9098e 0x3c444c83430a01) (w 0x186c6e4826909da 0xa14143890f00ee 0x844105807b04c6 0xbcc0f0826f0582)) (q (w 0x1ee4a888431156 0x243c03b83011ae1 0x236428b89291086 0x9a6455852d03c2) (w 0x9be06c847f01a1 0x1b4c13442c18382 0xc0630d8ac684d3 0x1ee4a8826900f5)))) (q (q (q (w 0xd0c4878da90809 0x834494862701ba 0x5d425c84c50276 0x4a4018803909de) (w 0x37646c853103c2 0x842134c3071a09 0xbcc36980dd1956 0xc1e1a189c881bb)) (q (w 0xd7e24b86fb0f6d 0x1ea202cdeb085d 0x254203dc95101ba 0x1d4206ec07b0fce) (w 0x37ca23bc57b091a 0x138e2628039006a 0x26222c4c62d14f1 0x173618387a913be))) (q (q (w 0x1e9c20486570bd5 0x25ac3a88477128e 0x84c3ec88eb133e 0x86c1398c2d1686) (w 0x17341b083670b8e 0x2b9c37487e10e62 0xf7407a81030dd6 0x360448781431a06)) (q (w 0x18a43fa85891252 0x78447d894d112e 0xd0c421823305e6 0x25442f786d311b2) (w 0x29a203dc0dd00f6 0x1ec01540dd8a2e 0xbb4138402b923e 0x12041e3407b93ae))))))))) (q (q (q (q (q (q (q (q (w 0x131440a850d0a9e 0x1dc5e287448437 0x15bc2b3800887bb 0x3fc1a683048813) (w 0x6a42aa818a8b9b 0x17ae2648c568317 0x16b42d3846d0931 0x18866c085a68933)) (q (w 0x1b0a32bc5951aa9 0xf0c71246c38b76 0x1bee2b384ec8dc3 0x13b2133c12504cd) (w 0xe92382c4c9023e 0x82a393c03501c6 0xcc47447a792c6 0x99c656817909da))) (q (q (w 0x30c2019c1bf0ad6 0x12343a189ed18a2 0x338c2d68bcf0926 0x25dc3b387bb182a) (w 0x99e38887170e32 0x19c434c86330d51 0x1f54249848d1612 0xe22319c977137e)) (q (w 0x1da467186718b8e 0x314431985ad0f76 0x35d2319c977182a 0x18cc3d985ad179e) (w 0x2d140a086e90dd6 0x99c5f98bd91832 0x10dc220857084cf 0x1bae2be8c3e8c67)))) (q (q (q (w 0x1f563ed83e70011 0x299a3eccc4d0b55 0x1f861a487db86d6 0x2ef23f3c7691a35) (w 0xff46d048158576 0x23a62928d3c912f 0x331a4b1c0030269 0x15f45a949ad95c6)) (q (w 0x277e25d8bac9393 0x3ba1b8c3711971 0x156434742f185e2 0x156607080e30a16) (w 0x154c10d80e90d1d 0x13142ac84ed09de 0x191c60040e98b76 0x3a22acc3c70437))) (q (q (w 0x347c1fd40e9800a 0x19457349eb9906 0x8046eb406d80da 0x1ab467787fc94d3) (w 0x145c26285089593 0x2b6e3248c008a13 0x328a571c7d50a1d 0x10dc6864b838116)) (q (w 0x2f161d684d4977b 0x1aea060c6070181 0x1041f246558caa 0x168a020c40b0826) (w 0x13521f2c581091a 0x14325ecc105163e 0x55418e4bdf87ee 0xfac5c54c0185de))))) (q (q (q (q (w 0x4742784b8b8102 0x2ed2616c3c10992 0x4a44854bb58252 0x30c62bc89ec9217) (w 0x348441680e10749 0xdac60245098a12 0x258e0058962987f 0x1e82219c3cb0865)) (q (w 0x30ac1c4838b06ce 0x33a42848b8e8f43 0x2ae2284c4c50a2e 0x1eec2e0810b14f6) (w 0xa8253dc7b3137e 0x14143624b8f865a 0x11be2be846e8a0b 0xa8619482830541))) (q (q (w 0x89c30b85d31509 0x177c3a045d383fa 0x1b162be8bd28c2f 0x1d0609e81410d7d) (w 0x1b9a5e9c13d1b59 0x253a373c36706c6 0x133c52743f187e2 0x133e2678a72949f)) (q (w 0x29ce17383290619 0x39453980eb12b5 0x282c070895a81cb 0x394347832b065e) (w 0x9c2072c2e70b76 0x442dd822d1966 0xb9c47240eb81ca 0xa34188432b81d6)))) (q (q (q (w 0x2482146c2050bae 0xa3400a48e5976e 0x4407280eb0656 0x2e4a00ac2e70b76) (w 0x396104897b0d96 0xc4413884d11739 0xfe436586490882 0xc104897b0bae)) (q (w 0x203c0ed822f074a 0xb9c2dd85f70bea 0xfc41d140eb802a 0xa342ec80370d96) (w 0x5417385bb040a 0x16ec1178e02851b 0x19942ea432b85ce 0x16ec19583a309a3))) (q (q (w 0x16ec07280eb002a 0x19942eb40e585ce 0x16ec07580e503b2 0x3ae6ae888c81cb) (w 0x131c1e38ac7001d 0x174190832f0d1e 0x9c417385f307f2 0x3ac2dd8c531966)) (q (w 0xe8a195c65b01ca 0x1342197c5d914fa 0x17e4117832f184a 0x3ac00a85bb0656) (w 0x824197432b81ca 0x17dc2fa822f074a 0x39407580150b76 0xcac1e084d087f3)))))) (q (q (q (q (q (w 0x3962dd80e507f2 0xe942ea86650be9 0x541978209184a 0x19942fb432b8b76) (w 0x16ec19581db1a1e 0xcbe1fb894e8657 0xe8c1e4865b0011 0xa341388afb09a2)) (q (w 0x17e42fa88b5045a 0xcbc195801505ce 0x28621fbc5bb01ca 0x17641e4800915f6) (w 0xb9c14683a50412 0x16ec197832b002a 0x5607283f707e6 0x1c0ec81971a45))) (q (q (w 0xcac1fb83ed002a 0x181c2dd80e5065e 0x3965db88aa802b 0x65e4808bb7121d) (w 0xa364068a910eb1 0x2ea2195c1571719 0xf2617387bf10fe 0xfde3a9810b19cd)) (q (w 0x258a1fcc0d30395 0x131c27784eb0ace 0x13be25e8dee89a3 0x263a2ecc2ed141d) (w 0x14bc2f345f38576 0x17d61e08ada8bcf 0x1ac414b844f13d9 0x338c60a838b070a)))) (q (q (q (w 0x36e46ea84f08ea7 0x1432278c91f1182 0xfee0ea89f707f6 0x31da3accbd909b9) (w 0x1362407c95f053a 0x15a4400488d9426 0x9fc05248b58ac6 0x1e460a98790814b)) (q (w 0x2dd20ecc1d90e4d 0x149c4ec472784c6 0xa361b9828c929f 0x31121fbc34d07ed) (w 0x193c2c649d98c62 0x116623084588b1b 0x11da0edc1db1995 0xebc49d446187ae))) (q (q (w 0xf266d983c888ef 0x1cca447c39f111d 0x3d461147338576 0xe7e1cf87089277) (w 0xaca384c3491165 0x34445b0425984b2 0x6de12c81b68567 0x279a12ccbfb0ea5)) (q (w 0x18f46a54753823a 0x25dc1d58d651b52 0x61c19848b38686 0x86a0c3c6a506a6) (w 0xbbc1e8421b877e 0xf461a38c7e8663 0x2e42111c2230de9 0xe9c0e746f584be))))) (q (q (q (q (w 0x1a6435641cf874a 0x284e4068318941f 0xc4a4cec34d1339 0x47469a4a19824e) (w 0x2b1e1b58be094e7 0x1a2c176841504e1 0x2b6e19289d8882b 0x36f25b0c4bb0c6d)) (q (w 0x19fc5974b758c0a 0x7ac0ef8a1d0f3e 0x23b450a41df820e 0x131c2b18cd68cff) (w 0x23b614e87468ac7 0x115e113888b08ad 0x1c3c38c87bb08dd 0x222e100825688df))) (q (q (w 0x2b5250acb43157d 0x41c6d546158c2a 0x2e4630883fc965f 0x21e25c9cdeb084d) (w 0x2e760958bb50062 0xb9c09381170d35 0x142c2ad81889753 0x12f425f889c976b)) (q (w 0x357a5ecc4dd09ae 0xf225fdc1510a46 0xa9c2824c23942a 0x141603b8aee854f) (w 0x59a577c9bf108d 0xe2a622c1611b6a 0xad41a386411c52 0xa3c232864a989b)))) (q (q (q (w 0x192e2be880e88cb 0x281a52bc1c514ad 0x2fcc3384a078df2 0x315e5f985c68ce3) (w 0x373a637c14309f9 0xb541644c7f972a 0x320625d8ba48593 0x22da077c17b01dd)) (q (w 0x5a445686d106fe 0x2c4a0b4c8c10d2e 0x2446ed48ad97e6 0x1b1c0b448b787de) (w 0x35640188a7082d3 0x26bc12d48c18d12 0x111a12dc347056a 0x189c10641e583ca))) (q (q (w 0xae62be82b8888f 0x2ad43d98679080d 0x1ecc45e44079a9e 0x12341eb8a8e935f) (w 0x26be63c89ae87af 0x2bc624683d915e1 0x13062ba84c11569 0x31e61f985971ac1)) (q (w 0x82a651c2af1625 0xefc4128663192a 0x2f2a331c61d0ada 0x6c1f041218242) (w 0x168c22786a8904b 0x2f2e60d8c0a889f 0x267c0a18d3f1049 0x1a1c15348258afe))))))) (q (q (q (q (q (q (w 0x28046b6851107ea 0xa9e1ba81531b4e 0x1a0e34184150635 0x1d2a343c08d1115) (w 0x5a445f474b875a 0x1d2e249874a82d3 0xc32242c4850c69 0x256a31ac2eb022e)) (q (w 0x5a23c8cb030f22 0xa4503488b9522 0x22fe2bf87d88053 0x9f40c78021014d) (w 0x29e2ce8bdc8043 0x5a20c7c15117bd 0xb9c5ac46a38d46 0x2ae433c8826940f))) (q (q (w 0x16b43d989bf069a 0x266609789989523 0x2a9a4c9c6971325 0xd46804b59820e) (w 0x189c1e08d0514e2 0x41c5a94bdd8a5a 0x2f7e2be8bae96a7 0xcec14e80471b21)) (q (w 0x3ec0868aa10696 0x1a5c3758ced1366 0x12ec2be8bdf156e 0x291652285cc808f) (w 0x1a842cd856113f1 0x1a86229876a8ac3 0x29223b5c59b1aa9 0x15a44f34a49869a)))) (q (q (q (w 0x2ade018842693cf 0x24621f5c3eb0849 0x5344924c9599e2 0xb8c6e94925822e) (w 0x18441f68c1e85c7 0x144027831e9953 0x383c1d284249967 0x1f5265cc15702aa)) (q (w 0x146c0aa8b4f0cae 0x279e29389e69997 0x62e1ad818b0341 0xaaa62acc5502d1) (w 0x612061c22b0186 0x80c50c418585de 0x2a0454d82fc8407 0x221440488050b82))) (q (q (w 0x21ac20a84568557 0x16ec3048c530cd2 0x8bc2a38b40882b 0xbbc1838c2506c2) (w 0x78400a816905be 0x175c135802a860f 0x540b486dd0a8f 0x4a435c6090b76)) (q (w 0x2bec29e44cf899e 0xe8c1e583c50012 0x19243238271099e 0x196c62985a110d6) (w 0x56c30485bb196a 0xf1600a816915fe 0xac0d382ab10ad 0x175c5138e0b03c2))))) (q (q (q (q (w 0x157c5628a7f0c7a 0x137c1e38ce50d2a 0xf541b084e909ca 0x2d0402e83210a7a) (w 0xf1411783f1065e 0x196c36e864d0b42 0x16ec65a84150686 0x5a457f815b0c12)) (q (w 0x221448842ab802a 0x1a3c3f984c71322 0x1a5c57d86a51912 0x1924015800904e2) (w 0x1b0c68083010c7a 0x1b7432682ab197e 0x32d420a865b18a6 0x5a457f86090b76))) (q (q (w 0x19242a342ab802a 0x1b7415582ed04e2 0x2bfc30485bb18a6 0x3aa155c01502d2) (w 0x2bfc155887b0a2e 0x3ae00a81690c12 0x14c4155c26b1085 0x934419430182d2)) (q (w 0x21a2180c301078b 0x32d433285d50756 0x5a41a185bb0c12 0xaac0b443f1802a) (w 0x16ec07580150dba 0x14941358928899f 0x3ac18083f1099e 0x540b485bb0dba)))) (q (q (q (w 0x1eca075c6090d26 0x3392180c5a71b52 0xcbc61282ef099a 0x22121f8c6090b76) (w 0xfc446584bb05ee 0xf34131843b0d4e 0x175c53583ab0072 0x32d432686650baa)) (q (w 0x16ec36e88d90c12 0xbde36988c9002a 0x37721f8c4151afd 0x232c44288090e32) (w 0x32d444d864d0a2e 0x16ec36e88d90c12 0xbdc106882b16f6 0x16ec65a83f1118e))) (q (q (w 0xbde36980eb0c12 0x2f7220ac1071319 0x26fc20a88c9098e 0x334446588851006) (w 0xc5410d882b17ce 0x196c46c83f105ee 0x540b486dd0da6 0x18242dd8cb50c9a)) (q (w 0x19ec64440eb81d6 0x1fec2eb82ff0c7a 0x1e7c51781e10b82 0x41c25d84d9111a) (w 0xd0c3cc42f78686 0x23343ee8920899f 0x540b485290a2e 0x137e2dd86dd0da6)))))) (q (q (q (q (q (w 0xc146d8852511c9 0x1ff43f985c11322 0x244c1a186971912 0x13960b488cd126a) (w 0x1fb44218107123d 0x32243f989731322 0xbf4182867b0d02 0x377442145298686)) (q (w 0x264438b8197176e 0x3920cbc74f0eae 0x14a43a781971322 0x24a434b8df081cb) (w 0x232a072c16901ca 0x232446388d911e2 0x5a4072889b1056 0x139429985370a3a))) (q (q (w 0x32fc361863d03c2 0x182436e86d3002a 0x1fca072c4df0b76 0x233436e89351096) (w 0x65e2dd86d30da2 0x1a9c07683070d1d 0xf34078843b1302 0x78401c8263111a)) (q (w 0x18f42eb8a6b144e 0x26a41ff81971912 0x182449084bb05ee 0xfdc42c86970686) (w 0x16ec36e89351226 0x1b4c26f86d1119a 0x540b480e50756 0x1dc388816681db)))) (q (q (q (w 0x20dc6d889031476 0xd0c076882f0a42 0x1b4445288cd1226 0x5a426f80e50756) (w 0x182434986d3002a 0xfc430640e581d6 0x228447f40e581ca 0x3b60f58b5681d7)) (q (w 0x317a0cbc3470e91 0xbde52e8b3b1692 0x233c46481df118d 0xfc61998c66860f) (w 0x2df221dccaf1af1 0xa5410e44df86e6 0x1e0c3ab421d92fe 0x1d543e18942852b))) (q (q (w 0x5ca272c757145e 0x37c0b445298376 0x14de0a188be8a67 0x151e50e867d0cfd) (w 0x1b1c49a87391c35 0x157e072892b0686 0x1b022ddcb671205 0x18ec41b455f8abe)) (q (w 0x1fd448988e90b76 0x1b1c49a83430c1e 0x18263cc89208b77 0x39449583430b76) (w 0x157c45286c7126a 0x19a422b455f8d82 0x1a6a22bc2270bee 0xa845128a0b01c2))))) (q (q (q (q (w 0x37d46ef82e70cd2 0x201454084fc8b77 0x88c5db859107aa 0x3840aa8abb1242) (w 0x16ec12a804f0752 0x174c6fa813b08ae 0xb9c44182271bbe 0x233436389350d26)) (q (w 0x20621eac60f0da6 0x17ec552866701ae 0x8bc17b804f00aa 0x1ee434d883706d6) (w 0x2afc07880e102d6 0x1a4c173888301ca 0x1b4c46686c7126a 0x5a41ea88a50c1e))) (q (q (w 0x2b2441b40558abe 0x30fa06bc0f1024e 0x1dc49c416b8276 0x244c53c89030c0a) (w 0x5ae09d816b0202 0x5ac41b85250c11 0x216455d8319042a 0x233436389350d26)) (q (w 0xf54452860f0da6 0x2a140f082e70666 0x219c25d824c82d7 0x31944908159174e) (w 0x35c0b58b1b045a 0x140018b4b0666 0x2334441813b00aa 0x1a5c072892b0da6)))) (q (q (q (w 0x157c0b486c7126a 0x2d2c1998a6680ab 0x46c67d8858845b 0x2e341b0822d0f72) (w 0x2334173895b0792 0x1ee434d86b6845b 0xb9c4418abf01c2 0x2df458d816a81c3)) (q (w 0x2d2c19982a101ae 0x4ec02a866901c2 0x24d434b83d5045a 0x5a417386c70da6) (w 0x394441892b0abe 0xc1c41540558c1e 0x386075891081af 0x15206bc0d71135))) (q (q (w 0x15f436440558da2 0x22ec3fd40eb8976 0x26343ff888482d7 0x2bfc08388d91196) (w 0x18140f58546845b 0x1ce43884307875e 0x8741ee43d58686 0x1dc0a1804319c2)) (q (w 0x234c2be81eb0c0a 0x102467440438d2e 0xf760988c22843b 0x2ffc1a780f311d9) (w 0x31d467585051542 0x230c426816b1016 0x3ce2be869711a6 0x25b20b5c2e707b9)))))))) (q (q (q (q (q (q (q (w 0x3cc0b581690086 0x56c30787f51196 0x233c03b823300aa 0x14f2021c0e50da6) (w 0x5a406f869309ea 0x183c072804301ae 0x56c36980550b42 0x2762021c23307fe)) (q (w 0x15f455840d7853a 0x183c3fa88cb1976 0x1b4c021889b00aa 0x183c29e869281bf) (w 0xe92079c0550b42 0x21bc19786691b4a 0x300402a860f196a 0x300c1da8a2487bb))) (q (q (w 0x1a4c4fb81d50a0e 0x3cc60083dd0d16 0x10c44d841701be 0x1b4c436860f07fe) (w 0x277c464404382b6 0x2d9c465805501bf 0x29e43698043118e 0x1b4c3078043118e)) (q (w 0x10c30a882a8087 0x2b6c35640f38da6 0x1fec4af8885101e 0x19043ca8a2f1322) (w 0x12ec246843d15c2 0x3ae34b857d01d6 0x231c0758ad11195 0x20ac433824d01e6)))) (q (q (q (w 0x3942ef88cf0086 0x10e36980550c1e 0x14ca079c60f15a1 0xea422b43b595fe) (w 0xb9c2e986930656 0xf761138c010c1e 0x1a5c02a837f0085 0x21540968bcc8087)) (q (w 0x10f665c89cc882f 0xed40b483dd1155 0x236402a80e515fe 0x13d436986c70086) (w 0x12ec5778ae087bb 0x14e41268929121e 0x24fc02a886701e6 0x327c363804301ca))) (q (q (w 0x306460a87d281e7 0x1da438c87fb0712 0x1e7c517813f028a 0xd84078898d166a) (w 0x5a425d895b0792 0x3c450a445795fe 0xb9c22b813b166a 0xed41ee84bb02d2)) (q (w 0x3944a688fb15fe 0x1b4c46c823300aa 0x1b1c02180f31086 0x139c27084f0876b) (w 0x5ac54282f709d2 0x3cc36980e505e6 0x247c28b802b0466 0x327c3638043076a))))) (q (q (q (q (w 0x5a41ea889482d7 0x243c494807702d6 0xed448f852d0a2e 0x210c64f80e5127e) (w 0x1b1c02188d901e6 0x2d0c04b40e58da6 0x2db417282db009e 0xac296851704a2)) (q (w 0x327c3078c27123e 0x394455822701e6 0x383204bc6c70086 0x2ebc47e841b0446) (w 0x16ec6c0822904aa 0x5a449482a90ba6 0x134c57f83dd0a7a 0x3944558227012e))) (q (q (w 0x236464f80f31086 0x1b4c3638043184e 0x10e30780550b42 0x156175811f0621) (w 0x5c40908079074d 0x3964e286f0812f 0x9e2079c21d1895 0x1c4438b89770ece)) (q (w 0x32540b4416b868e 0x22bc23b8778843b 0x8a626386fa8447 0x204213cc30d02d1) (w 0x307a154cbc70666 0x2422442e5894a 0x232c1a4885685ef 0xbde00782f6861b)))) (q (q (q (w 0x2f621dacacf0b4d 0x15cc41643d5937e 0x106e36988c687bb 0x11260b280f500d9) (w 0x27b222bc06d02c9 0xf0c3d644a5897a 0x139e1648c7c89c3 0x13aa1acc35902d1)) (q (w 0xd5c18543c7878e 0x19e463a44e9840a 0x70416e8d4689e3 0x15bc28a87528a0f) (w 0x157e1778a008a8f 0x35322ddc6f302d1 0x14c6c745d387ce 0x1214056871301a2))) (q (q (w 0x12163268a5a81a3 0x37922fdca0f04b1 0x5a2304c52f0782 0x4c40b4460d99b2) (w 0xc9e0bf83268263 0x1c42307c06d13e9 0x5a230ac3430dde 0xd0c55341238246)) (q (w 0x1b1c38688aa8c77 0x5a232dc6d31136 0x166c4f5466592b6 0xbac0b4459b8882) (w 0x19a630a816685d7 0x2f1233fc6991015 0x2d2c0b4468f937e 0x29fc33d8aca8d2b)))))) (q (q (q (q (q (w 0x1ff457246a58682 0x1c840ca46a78f3e 0xd740b446b78d4e 0x7de0fb816886bb) (w 0x5a2185c30b02d1 0xd440b4430f861e 0xd5e1ab816886a3 0x5a2095c12b02d1)) (q (w 0xc4c0b443118622 0x4d617981348627 0x4e2096c12d02d1 0x46c0b4413985e6) (w 0x45e08b81688237 0x5a208fc11f02d1 0x4cc0b44127824e 0x7f60fe81688267))) (q (q (w 0x5a2173c2e702d1 0xd540b442e985d2 0x7fe0ff816886ab 0x5a2102c20502d1) (w 0xbcc10542098412 0x84617982108417 0x5a2109c2f30425 0x2c6c0b446c19622)) (q (w 0x1b2654281688d87 0x5a236ecbab02d1 0x2e1c0b446f3970a 0x1d4e3df81688df7) (w 0x5a23c1cabb02d1 0x2e840b447bf96ba 0x1fb65cb81688fbb 0x5a23ffcb7102d1)))) (q (q (q (w 0x1fdc0b44819978e 0x20b650581688fef 0x5a2425cc5902d1 0x30240b448679336) (w 0x21ae5fc816890d3 0x5a2436ca5d02d1 0x34c40b4486f9926 0x2236678816890f7)) (q (w 0x5a244dcd3302d1 0x1e1c0b448a199b6 0x1bb637681688f0f 0x3562455cd1d02d1) (w 0x75c0b448af85e6 0x1dfe3bf816883af 0x5a245dc9ff02d1 0x74c0b448bf999e))) (q (q (w 0x23966b4816883a7 0x5a2474ccc902d1 0x276c0b448ed9606 0x23f6702816891e3) (w 0x5a2210c42102d1 0x1ebc0b4487190e2 0x9ee13d81688f5f 0x5a249ccdd902d1)) (q (w 0x27c40b445f18be2 0x256e5d981689287 0x5a24b6c97b02d1 0x32dc0b4497b9c4e) (w 0x266e1798d009303 0x35420eec1dd02d1 0x1c140b449cd85e6 0x276e71081688e0b))))) (q (q (q (q (w 0x5a24f5cabf02d1 0x27cc0b445eb8bd6 0x16e02d816893e3 0x5a23d3c2f30f4d) (w 0xa340b44015802a 0xf261e48168851b 0x13424f9ce1f02d1 0xbcc4b144d185e6)) (q (w 0x27d651c816892c7 0x2302331c2f30cc5 0x21e40b448c185e6 0x27de5d4816890f3) (w 0x5a24ffcb9d02d1 0x281c0b447918f22 0x15602a8168940f 0x5a2101c20302d1))) (q (q (w 0x18d40b44417882e 0x9a617982688c6b 0x5a2492c92502d1 0x2f8c0b442a98552) (w 0x5a627481689417 0x119a179c2f30c11 0xc12233c0af077e 0x40c5d8430583c6)) (q (w 0xba41aa831089d3 0x1ca40be86da85d3 0x28562aa81888c13 0xf1e28984c5078d) (w 0x2432019c52b0065 0xcdc0cb452b9852 0x286622d8800832f 0x334a4bcc9791a75)))) (q (q (q (w 0x1f0450d4a1d99f2 0x14545f247c1983a 0x50c21d4a1b898a 0x289633c8d788877) (w 0x26742e087fd0d61 0x235a4cec67b0682 0x289e26283bd1c46 0x23e24a7c4c5129d)) (q (w 0x146c2628a9519d2 0x253c6654a398daa 0x25424a7ca390022 0x388c078834313f6) (w 0x16641de89e7144e 0x1c146ce8ccb0ae6 0x253c262851b0022 0x131428d8ce88023))) (q (q (w 0xef436888f8877b 0x4428d84c5152a 0xef634b8dc68023 0x1b4445a84c51bf9) (w 0x3ac49e40118022 0x251436788eb12a2 0x1c1644984f507fe 0x1ec412084030b45)) (q (w 0x254c3d18973137e 0x1c144a480010976 0x1b3c02389508003 0x251447b8949002a) (w 0x24f40758c2e8807 0xd6441640eb8806 0x21046ff84150807 0xfc44a8441581e2))))))) (q (q (q (q (q (q (w 0x20722d1c95b105a 0x5e44288c8d0106 0x42c43081bd02e6 0x263407884150b46) (w 0x1e8c4b989bf0f62 0x3ac3ae8953127a 0x15fc29d80011152 0x13d41ff84d30b42)) (q (w 0x1b5c49940018976 0x37fa000c00101d7 0x58e0b180f10806 0x1abc1ec827f09f5) (w 0x28cc2f481950322 0x19e433e871b12ee 0x57c59b87110e1e 0xccc1ac88611bfe))) (q (q (w 0x1efc420821500ee 0x180c149822b0276 0x19943c883191152 0xa344f9894511d2) (w 0x224c47b8a9d002a 0x20620bcc2e70002 0x26fc663886106b2 0x24f430283af0e22)) (q (w 0x1dc0ad81628527 0x1efc4c041638526 0x224c21082e703aa 0x249c0b182939152) (w 0x249a0b1c1790002 0x24ca149c0010526 0x136436b89bf15fa 0xebc62482450cfa)))) (q (q (q (w 0x20b2201c60500ee 0x4ec4eb835701e2 0x784185441585ce 0x25444eb83570806) (w 0xb9c47882150dba 0x5e449e84150276 0x3aa0b1c29302c6 0x254433283611046)) (q (w 0x210417381531402 0x24cc0e48c348527 0x3c440c87b315e6 0x24f41d786050526) (w 0x224c3f6888b02f2 0x249c0a98a0112a2 0xb9c0b188410002 0x23e408b827a82f3))) (q (q (w 0x5e445481d503ee 0x1fb44eb888b0406 0x224c0b1884102a6 0x58e1738001124e) (w 0x26425680b10589 0x344406383fb1002 0x72428f865702ee 0x98c12f84cd1126)) (q (w 0x54c47c82ef13ae 0x5cc0788bda82f3 0x24cc2c2831b06c2 0xbbc500895102f2) (w 0x2f6a0eac15311f2 0x1c4a101c5850216 0x9ee12f80c71432 0x144423e84870e25))))) (q (q (q (q (w 0x2b40d4827b07e6 0x54c0b68099030a 0x5ba0c2c8f9099a 0x21841ad81851b16) (w 0xd8450089510406 0x7540bc89330636 0x275c12f8c010462 0xb4c0a988f905de)) (q (w 0x23e417783ff13ae 0x3084646418582a6 0x362c0b7808f103a 0xd840c2820310c2) (w 0x5e449985850636 0xbbc500895107fe 0x21820c2c15311f2 0x24cc0c281bd0cde))) (q (q (w 0xbbc500895102f2 0x5e60a983ff11f2 0xac41b68339064d 0xec405d8ae7019e) (w 0x2f643408679097e 0x1c1c4df8ab909ba 0x16943dd87b30f62 0x1d408584970b0a)) (q (w 0x33e1ec8bd88177 0x180c4df8a890822 0x16944a287b30f6a 0xa9c6b68573045e) (w 0x22a403a80bb12a2 0x125c01e815311ee 0x218408581c5103a 0x6160e48933037a)))) (q (q (q (w 0x6160c283911405 0x35b440e80bb12a1 0x5bc454805100f2 0x134c0c6813911ba) (w 0x2ee01e800b11ee 0x7ac09cc60508ed 0x176c2d2893d0f66 0x1e9c0d083cd051e)) (q (w 0x144424b8a2b177a 0x5b403c8053103a 0x22a400583ff09a6 0x147c49985850d66) (w 0x5bc078882280f3 0x2034345835b00f2 0x140c18f831d06c2 0x147c499815306e2))) (q (q (w 0x1e6449817910ea 0x98c40e8bd117dd 0x1ecc4df80ce8343 0x125c03a8c8d151e) (w 0x1ec30180f10342 0x144115894502de 0x161403c8057045e 0x2ec430803d1126)) (q (w 0x61443a851f1266 0x30bc454815302f2 0x3c41b0882280f3 0x35b446e8a0312a2) (w 0x147c4998079044a 0x54c0bc818510ea 0x2ee131818a80f3 0x1ec18f8d8314c9)))))) (q (w 0x5bc01680bb101a 0xc00288931b16 0xb63378c2e800b 0x147c499800510c2) (w 0x1603c81530fc6 0x125c0de8a9110c1 0x72449981c5103a 0x5800a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1116998816299130953),(2,614083246369485224142801805365),(4,119860593524869),(6,163),(7,119860593524871),(8,123709488275657),(9,119860593524883),(10,15504023604),(13,153933305790469),(16,1207024627612819469),(18,9887797135016103903245),(20,2150158272584468679683760567369749),(21,139649050722388),(22,1116998816969957405),(25,8301994188960907337876),(32,6653437518339196800118881595760708),(33,2040039),(35,38387305919405101037404213),(37,124824173590529663033212935),(42,959370085729984564),(45,140200685658164),(47,896320791397974151),(49,1261055727171215367),(54,14647043593583743614985),(55,549498534677430352),(61,869290397138174102),(67,65289853509024612403519621),(75,35893435875760034625076810092987433105),(81,5760466794301891623963564903137297),(82,1207024624592855044),(83,1148554259388358860),(90,548888),(96,127008962699471),(97,8781505959783715446919),(104,569512871704852527901645709457),(107,4095636594410694066220),(109,1824030971037630470),(110,136903627808937),(111,7822284231713457963033),(112,1121513969188143188),(114,194067829268500),(116,571997517233665424539738456211),(117,16644579424),(118,15385071003414905135145),(119,7748434234164989026331),(121,564565947767651439914572292244),(126,89464348038143194538647559),(135,15717068780757343856017412),(136,25388475337673277540712452),(137,1144050651304042549),(139,84122639949876),(141,86321663205428),(143,117107988783156),(144,65287897924442826694860933),(145,86321931657268),(147,84122639835188),(149,117108257234996),(150,86321663090740),(152,117108525670452),(153,117107988668468),(154,5756068780064155664437),(156,15385039467770273931300),(177,1116998816164814900),(180,1031430429486719028),(181,18858123309),(195,8080543201828881580189),(199,8523368657784918974599),(203,1842030526073380910),(205,467994533489602041545992814728),(206,15089819494550180372486),(210,7564052382712339865754),(219,17614096561584327188257083269163991089),(220,136904567349461),(227,1013398437112283152),(231,65289927088808932613865604),(232,564567156804165031984178462852),(233,8265100717856723771444),(235,968391031362986036),(236,896314743211597958),(237,574474001627545014367587459225),(238,117108928356404),(239,3726625148993387438105),(242,3837215526049128972293),(243,89464348029149190027550728),(246,13134536697924534214661),(248,7221260807318735326679160785797124),(249,10773348923201055662084),(250,10773389486384832880644),(251,95119098552372),(254,92919806599220),(255,125905424130100),(258,125905692565556),(260,125905155432500),(261,774711505958502453),(262,136904768659609),(263,1026915284316102788),(264,1026913085091250229),(265,1026915284114505781),(269,127008962617545),(270,65289927318511755197464628),(272,208915397091373),(273,2109620691987296771853490812387345),(276,986407079945412756),(278,628938224572367735905099096089),(280,1035923583082487942),(284,31434469665959508711882760),(286,38387453524891685003911241),(288,186922815889476),(290,107598235323386772274618404),(291,436900845264011312),(294,136903425990740),(300,940931147243236946980230406204),(301,549494684238848041),(302,25502916735),(304,1117016417478754461),(306,7969952812676565639318),(307,262472607915901564627768909849),(308,4706086069875033720002935811768373),(309,69825498456117),(311,7637744768020833730696),(312,102266259734690),(314,11807303351597028188180),(316,103366039601204),(324,1071984268623061157),(326,1031430430359044148),(330,1391667815899611209),(332,13208337187768711503919),(335,1035925232349929606),(336,105016045478050),(340,15385052987366054592564),(341,9371630589918488993816),(345,4665489063924366819391797042790548),(347,169328750534692),(348,69825498636353),(350,12130544221903226470881691335905116169),(352,62569032400989367489888392),(356,102266460979345),(369,15385134050510213914643),(370,70125999554385140944257157),(371,1466420),(372,842263300809064500),(373,12013690932),(376,7748474768760792842387),(377,574473397349116154738472329269),(379,981900731069595794),(381,18135842874291025357209612),(384,436900844928409636),(386,11363464594522804396052),(387,3726625148993387438100),(388,3800484190580992712726),(389,103366039732276),(390,963875883843239997),(391,97867541938228),(392,846774597487591476),(393,103365100077108),(394,136904567234713),(405,127008022872199),(407,1044962122311327879),(408,986374640124461203),(418,1441187617906696221),(424,106115557187636),(425,869298643609600157),(426,103916399468596),(427,106115557072948),(428,106115556941876),(430,103915459944500),(431,3578997148810605830161),(447,69827176439873),(448,1000352269719158944143560359977),(449,792370484953813609180878397446),(454,572004986935361601),(455,3449113),(457,999917878961578119),(460,77077839584549018143350918),(463,14648255077280830267396),(465,887298196832829572),(466,896305396087570564),(467,950348591616016516),(468,124804368744580),(474,572017632325910590),(476,11953868503918762827780),(477,16644841536),(478,945824577209174883543120560172),(482,136903425425432),(483,69219305198682468769243342),(484,105563183808564),(487,972895728220299359),(488,175926222888977),(489,1026937276964839556),(490,126034427787417572067147782),(491,31435650401716857226207240),(494,1121514519010656351),(496,262474421489161483201370275844),(497,12618036868861837647879),(498,1585336894332985417),(501,70125667467950870096281735),(504,12684615777),(506,999917878962176153),(507,5704687645),(508,4543774792309250213739999916032136),(510,1035945575865442438),(514,70125741290952663082532997),(515,436900846740488252),(516,995412629462950021),(523,7822090597270244720668),(525,136902620020800),(526,4501460464282242719804),(536,1513259508011958288),(537,8449599695888791535749),(538,15053020595190753755202),(540,923326993851793540),(541,3579091736497743962137),(542,4706091021635264689054720682377348),(543,932334193106534532),(545,11363649245956354228265),(546,986377388634980484),(547,136903493492889),(548,983009018693486863787871092757),(551,14021110830164813267021),(554,10478097448975510773780),(555,119996218102232281298157586),(556,76775349870719781284741294),(560,436896997912944662),(561,13134545706772720951337),(562,15906668685),(563,584376917663376681140766351505),(567,1265581320789745743),(568,2150170653798176453410861072367660),(569,8376949633909195151592244694401028),(570,93091014645392451370721300),(571,15385052987366054633508),(572,124825649582289029129879566),(578,1044949474571313261),(588,12988021090697735634960),(589,262472305868950137102397882384),(590,8560302678328783478946),(594,2150145892881844370974055009206316),(601,68010268698602296885616785),(603,8301827554674377588872),(608,53332421566534),(615,69824827367477),(616,66196658576715272812552245),(623,127006546477231),(624,4706088545755149238312969694134405),(625,1121514519010779269),(626,11400556267444791484452),(627,62871005538427247334113413),(628,11363433067675876794373),(631,1878052727767605274),(632,572017632325910611),(640,2213847999418284015624),(642,3579091728799551922196),(643,7674768878700193783944),(644,9187478468785342161058),(660,7969700589106730533009),(661,10331293683938851233812),(665,8412152194057900466201),(667,3579060207452598640665),(674,1531276106215890964),(675,7933059331129169125523),(678,15385134048311459332122),(680,67707815851237960280408212),(683,76775054659769705311027350),(684,8523427206229543993549),(686,945879281988037223645469646868),(687,140200685781139),(688,5172559208745083154613084496306308),(689,1031448024424554697),(690,7121298999746992775313),(694,125907840344228),(707,12618144960200965808201),(708,136903493492905),(710,38387232159456451411697686),(717,9408875425917187055816),(719,8707894644217054830756),(721,9150616468997177876532),(729,136904231075936),(733,103366039478324),(734,15436906723),(736,3547445),(739,1783483730917580844),(742,1387137824704405529),(745,65289927291497307480203399),(748,105015374389413),(755,959377231817392261),(757,972894630654926900),(758,9150584978438899777668),(759,139654687866976),(760,6420205617060791918644),(761,1441187617638162449),(762,1040457422299799725),(765,114859759144431400910331964),(772,10810089280713934290948),(773,1040457422299799716),(774,1013428127953821748),(775,983009018693486863787871059973),(778,154485746212884),(779,59485508650031222213458178638443257922),(784,193531093893217),(793,123160135065756),(794,103364361871412),(795,12544240880419607224340),(796,14093884496543895789647),(797,46733606690836),(802,32947139744644019507281964),(805,1720444883154165807),(810,115465919361883271307444302),(811,1013430327178879126),(813,136900472741928),(816,83019638169682),(817,628943061641223229214865694773),(818,12751913012),(820,292763114515103752),(823,69825498357789),(824,53174799168554637821301394886822797337),(825,315820256432433954840263435291243008016516),(831,53332622925884),(833,8449478084952004509846),(835,8560320685028630929541),(839,1878047779361235017),(840,1148541614467752086),(842,12617556020),(845,896314193254432900),(847,1720444882952626235),(848,4021840607618468773892),(849,9408969986661927780404),(850,292768064196550676),(851,237500216344596),(859,382838955621646348),(862,1720444884026638383),(863,262463238002884740209226858500),(864,12617809972),(865,851275997957562420),(866,210565000339543),(868,11007066164),(869,70126147164364328548991125),(877,1751936540138848260),(878,140200685781044),(879,1769950938648330244),(880,7969952822025367265413),(881,463924093772251209),(882,972895731106103391),(883,1751958533525987372),(884,1823994134176776196),(885,69825498636348),(886,7748326147773932134452),(887,229252201357332),(888,235299515310100),(889,7969952822025031721012),(890,105565801275548),(891,25503309946),(892,14352044320389790793794),(893,968391031027605556),(894,9924825742699498405954),(896,3318029),(897,24483625863555102978187268),(899,3547409),(900,436896996973330461),(901,207993875794555023565875363844),(902,8523620417),(907,3514649),(908,3547417),(911,3514653),(912,3547421),(913,3383583),(915,7121222419309793493125),(917,3252517),(921,2398355975300804952081),(924,1878056573977665577),(925,3481897),(927,3547433),(928,262463238002884740209696759812),(929,14942340130748496445506),(930,89464237222577360865640456),(931,1819512527466643500),(932,1842030525603495980),(933,812120101421570639296444309529),(934,1878068121400131634),(936,3579091736498750930966),(937,97868145918004),(940,841831266384576189692098322438),(941,3252549),(942,3800484190580992712745),(948,3547457),(949,1148538315999994006),(950,59380138115132),(951,3318097),(952,15385156568508351029298),(953,25390246441303524251942918),(957,31435023117832309941911560),(958,3481929),(959,125905423990836),(960,1116985627528806532),(961,7084410009700300652596),(962,3800484194429417726025),(963,689132665597231156),(964,864771401797632064),(965,1143994578694602878),(967,67707889651730002742575252),(971,3800421139085892427805),(972,69824827367484),(974,16711139392),(976,792313664997628419433094979632),(978,572004986935320601),(980,175926223028277),(982,574473699433001609407595872390),(983,5608481308422950846488),(987,1441187618913329169),(988,1008886589873487968),(991,1116996071815430196),(992,267426484357436309217093320724),(993,3481957),(996,2109625644956453574011460675485704),(998,3449191),(999,1387137825644060713),(1000,17114792032),(1001,2150098845719447346883892655210500),(1002,8043748802220925706402),(1004,29319919473868719998050326),(1005,8523358268),(1006,1148512473852330036),(1008,8523358237),(1009,972865490711134341),(1010,1860053722890649650),(1011,1950094376940412945),(1012,1040455222470844551),(1013,51177427936563469212387987540404125700),(1014,11745280052),(1015,8449581680390435315848),(1016,1031448024021803144),(1018,136904768676053),(1019,8412517030714137452596),(1023,7969795168547397214260),(1024,136354073264332),(1029,67076719624252),(1030,106115691282594),(1031,210015244501039),(1032,229253879201852),(1034,572004985794273297),(1035,2398355985746165399560),(1036,126037453139026698543071284),(1037,31435871776156540690047014),(1042,6937277362911205783909408464011289),(1043,67076719509564),(1044,2150158273491163044391430960373764),(1046,12617678900),(1047,136904567349401),(1050,119311306506264),(1055,122113314174702019414540329),(1058,115465033918161135642271766),(1059,27918082135),(1060,115464960131176044106907710),(1061,8412688192242478899252),(1064,136349710737540),(1074,1261030437329993745),(1075,7969952822025367101492),(1076,7859114711802325475380),(1077,959348643239198748),(1078,12751790132),(1079,7969898751338826735668),(1080,69218419633342799179481140),(1081,572004987136688193),(1082,972895727750684807),(1083,869287647755051080),(1084,116009483796532),(1085,8449599694788474642484),(1086,1031442526463664276),(1087,1148515773058400406),(1088,16710893632),(1090,1720444884026662999),(1091,4685864848026679713817),(1092,193520556646417),(1093,869298643609600052),(1094,887312490618208308),(1095,119998505593084561550655492),(1096,9371648620261259255829),(1098,153937466564616),(1099,38219787826193520468763713548881821830),(1100,139654687866944),(1101,968358592548855860),(1102,262470492295739760873408970758),(1103,229253879078941),(1104,1031422181739896884),(1105,8449599696438547423365),(1107,107598235323386772274356229),(1109,959351393092788276),(1110,5679337158002905117586178705793049),(1111,70126147096801535897665589),(1112,9371972920119111884869),(1113,15385629518486028427317),(1114,1117016417478811854),(1115,4381532849361518494536726897410193),(1116,136904499298368),(1117,990910129816936500),(1118,193520556679241),(1119,117108995498036),(1120,4706086068968265568331063597539381),(1122,574469467638996422422275620996),(1130,15089828501747556081668),(1136,8449599694789079015572),(1138,7969961801733610037300),(1140,1035932379578171444),(1142,125904350126132),(1144,11141300276),(1145,14905541226988472623148),(1146,6493974569610130817105),(1148,136349240836228),(1150,139648044269620),(1157,8117540287059971874949),(1164,972895731307806868),(1165,954875284611965065),(1169,16711852233),(1170,7933005268139210072116),(1176,435579043897361968613270922097335309008913),(1180,125906699231284),(1181,391842307055493139),(1185,103364630306868),(1189,8523368653936024666308),(1193,12618036868861838114889),(1194,127007486189734),(1195,3579091732646768836616),(1196,18858385502),(1197,9408956496203809456180),(1198,1117003218775326857),(1199,210015244501054),(1200,1540282755446382614),(1201,702645114753835061),(1202,1711554782625964100),(1203,1720444882952806462),(1204,3416421),(1205,3468379737509561810952),(1206,8560320698774203703348),(1207,1540284404713701398),(1208,9408879927867479834831),(1209,3383639),(1210,572004987136647193),(1211,3416445),(1212,4685909895568496697373),(1213,959370086669557812),(1214,67077457846366),(1215,549494686386733133),(1217,69825498456124),(1218,1071984270166614182),(1219,124826276812127629019258942),(1220,1540282755446104086),(1221,89464237222577360865640473),(1222,186922815889428),(1223,175926222913565),(1224,3383679),(1225,572016532612694076),(1226,69824827342908),(1227,1013428127551529110),(1228,7969952822025367298181),(1229,75264081897717704300724277),(1230,4538385466629990621209),(1231,1540284404713701401),(1232,13208364209916567396422),(1233,977386677893398592),(1234,119302649348120),(1235,9150648037628500541540),(1236,119303454654488),(1237,2941269),(1238,14056873894463186116633),(1239,454916894383251529),(1240,274854729019115366590001463342),(1241,436900846740586518),(1242,3137889),(1243,210562987049040),(1244,3449141),(1245,31133566489237843035340822),(1246,1720513056432185438),(1247,3416405),(1248,15638257736),(1249,8707894651363880632489),(1250,3514721),(1251,21542740062),(1252,4685909891720541290516),(1253,228704928907344),(1254,5756068781163868618805),(1255,3449173),(1256,25692699239116720285319180),(1257,28790497367),(1258,127008761307337),(1259,106114818867350),(1260,4095636594410358423596),(1261,137454121795636),(1262,8191327264457543041159),(1263,53332153114649),(1264,14056914437307206746182),(1265,262473514794756239832910438404),(1266,69826236915806),(1268,1116976830227316788),(1269,8412517030714137411636),(1270,262470492037476332793191841836),(1271,13134568225872583925796),(1272,117110606028852),(1274,1031441424602669108),(1275,896305396557455412),(1276,7933005284632488460420),(1278,11946606655),(1279,7969952790684990742580),(1282,12751913107),(1283,117108995465268),(1284,196271013724220),(1285,8117540287063797243956),(1286,574473094970082794893887996036),(1287,25502113852),(1288,3416373),(1289,869292596161462434),(1290,121508518396059),(1291,119307279974472),(1293,1148536116775346377),(1294,614084758375580238029186572422),(1295,436895898468384788),(1296,7969952819276588228755),(1297,12618144960200697331785),(1298,436900846472011805),(1300,140200551743650),(1302,210560839303216),(1303,3514709),(1304,1044941227764777096),(1305,3383655),(1306,2941285),(1307,1720444883154198590),(1310,15237582613719651172374),(1311,1335446),(1312,1040455223679312073),(1313,15089733919008555704326),(1314,571986292150345753),(1315,137454121820307),(1316,169882734207005),(1317,549472143445098516),(1318,136903559987286),(1319,1017935026518900883),(1320,1873567272162484289),(1321,7969952819276588228756),(1322,12618144956902162473030),(1323,7969898769480768733329),(1324,136903559659584),(1325,1071984268623085677),(1327,136903425769556),(1328,1148538315932745878),(1329,136903425425472),(1331,69823350947900),(1332,8449626716386238996613),(1334,7969898751339095335045),(1335,1148544912062988454),(1336,8560320698775009566884),(1337,990910679572783251),(1338,8560262140434176311432),(1339,8560262144832491298952),(1341,1589817401732931613),(1342,8560320698775009263749),(1344,3449175),(1345,3137879),(1347,175930383802416),(1348,3449161),(1349,210015244501051),(1350,3837359660480806305800),(1351,31435650401713008532832264),(1353,1540278906820042759),(1354,972895731106521223),(1355,3514711),(1356,3449129),(1358,107),(1359,972895727750684820),(1360,572024229395677246),(1361,208923115077692),(1364,1878058225996832845),(1365,89464348029142593159110694),(1366,1040449724912705683),(1367,3209967671400791711748),(1369,23019135070),(1370,436900846740586566),(1371,65289669010057028514914437),(1374,25502408764),(1376,107598124516805045628854313),(1377,436900845264027708),(1379,572024229194113084),(1382,436900846740488217),(1384,136904768675993),(1385,69824693051421),(1386,136904768561305),(1387,13825794191),(1388,436900846740488214),(1390,136354475802751),(1391,549492487161815069),(1392,1531279404348096585),(1393,549711271869839665271319838870),(1395,1787965337157812228),(1396,2150190453584585897409895756611588),(1397,4685909891720541683732),(1398,186922681393172),(1399,22884917335),(1400,3837386691424822042692),(1401,23623360609),(1402,25502916730),(1403,1261030437330010129),(1404,122060220833945),(1406,27918327905),(1407,46733606690841),(1408,136902083592256),(1410,12618144960200697258009),(1411,11363577184513824161817),(1412,14610298737421724516418),(1413,1878068120527716429),(1414,968391028141875336),(1415,186926976639044),(1417,1783483730447679532),(1418,4685855845774891655188),(1419,136354073288905),(1420,1544748417559986184),(1422,229253879201812),(1423,32039670540121858879045636),(1424,18858385488),(1425,1720444882952634419),(1426,382843353399721992),(1427,3800466176181677531144),(1428,153937466564628),(1429,124830151204883445431672919),(1430,262466865186185465618499870747),(1431,423386199433322521),(1432,30528070408622419048865812),(1433,3136252751050656874504),(1436,2150190453584401461496005454520324),(1438,176481749901320),(1439,22065294554938933353062422),(1441,117657945956485),(1442,1261048030589820950),(1443,572017632325673008),(1446,188022595969049),(1447,118761685827731),(1448,136353871487108),(1449,3468379745757778092054),(1450,136904567357641),(1452,46733271146521),(1453,13356122247),(1455,314470321470415540720478142508),(1456,12544240881519320178708),(1457,8560302678878136598664),(1458,14094456504275717333054),(1460,210019539738718),(1461,8486452625797618516102),(1463,75264118773201901591314632),(1465,972895731106242695),(1466,89464237222577361335427080),(1467,196264503443464),(1468,1279072325979054100),(1471,140200686010534),(1472,1013431976379195542),(1473,7785431311701242953865),(1476,47189743978924118719482548885188149265),(1477,69218862422775455957721223),(1479,860284847150874779),(1480,8597146621932096512134),(1481,65894427067769522454855813),(1482,16040476847),(1484,9408852906269715611798),(1485,16644841598),(1487,69824827367453),(1489,13208332683068834390054),(1490,4686022481711024578585),(1491,572004986935320598),(1494,53332153090073),(1495,436900846740611092),(1498,65289927304999857340768406),(1499,210015244443713),(1500,1035913683047817277),(1501,900805692213436477),(1502,139653010940109),(1503,210015244443710),(1504,136904768676041),(1505,1531270607113789465),(1506,1531270608053706825),(1508,193520556679185),(1509,63145226081519237826628251850025484304),(1511,23623114843),(1513,1787965337627713540),(1514,69825498669118),(1515,9408956488511255027847),(1517,4685909895568832315412),(1519,572010484829167636),(1520,4686022485558174400572),(1522,9408812373322977894601),(1524,99135643833552435346219033),(1525,15235268758),(1526,62871559003799854209179781),(1528,14021164861263834480684),(1529,14647975849154721423385),(1530,3137817),(1531,1724930338490368022),(1533,968384431541919879),(1534,25501859899),(1535,25501851677),(1536,14429765779),(1538,2398355985746165415956),(1539,1040449725517078681),(1541,262470492148165809933201719312),(1542,999917329072070806),(1543,25503424620),(1544,3800466176181677662233),(1545,4685968442362645954608),(1546,25501900859),(1547,487301631484059930168359169164893738811396),(1549,1711554781082427469),(1554,108312969494662),(1557,21475369019),(1558,8449599694788474675347),(1559,16644579454),(1560,2150175607069564678944540112306220),(1561,31433842382078812268691464),(1563,9408965508355497230498),(1564,572010483352510493),(1565,1116971875176751113),(1566,193520556564503),(1568,99135754586070623149301765),(1569,269902968788186869195566759980),(1570,123622995624126564679229460),(1571,193520556695625),(1574,55529699647529),(1575,7969862725840342794376),(1576,14905446628855839596585),(1578,117110941655092),(1579,5679337158002905149120721946222617),(1581,532539),(1582,69825498693694),(1584,382843356084420668),(1585,1031441426146336915),(1587,8523620412),(1588,1144019864978456636),(1589,436900846606368788),(1590,16711868617),(1591,1540282755446259737),(1592,999917878962102407),(1593,886453928013460644046087454726),(1594,572024230268117086),(1595,210015244632158),(1596,1040455223410811033),(1597,1878056575655624777),(1599,1076486767530885288),(1600,4686022481711225905177),(1601,1148538315999994054),(1602,229253879136276),(1603,1148544913740734662),(1605,7859218307238809895077),(1606,1585320401457192977),(1607,1585320401457225745),(1608,70126147164368727669645445),(1611,972875386315767943),(1612,572008833883742237),(1613,2251609936497299083896645445173292),(1614,122113314174702019548758057),(1616,972895730300928153),(1617,119687567144357779625836585),(1618,8486470664937689784454),(1619,972885831676248197),(1620,8523368657784785150085),(1621,136904567333017),(1622,972865490711117959),(1624,436900846740406294),(1625,12751806599),(1630,9150490364358582894632),(1632,972895731307823254),(1633,1387141674538803220),(1634,13208620914545437368393),(1635,12544240880419002884121),(1640,136904567349449),(1642,31133566480230643780583444),(1646,972895731307823239),(1647,1531279404348022804),(1648,53332421566486),(1649,208928684646445),(1650,1126026915805282482),(1654,69826371133534),(1657,1072087508490764745174706987016),(1658,70427898945374174726889620),(1659,53332153090070),(1660,8117540287063193264261),(1661,69823350947869),(1662,1387154318989631524),(1663,11363577191111095369757),(1666,8449581680390569533588),(1667,70126220946839223790018693),(1668,972895727280791687),(1669,175930383802428),(1672,972895731106570390),(1673,1117002668414541833),(1674,125907236135081),(1677,1441187619047546897),(1682,57430543936511419664228425),(1683,1261048029516054545),(1685,1022438075987951764),(1686,8560262141533687939208),(1691,10331293683941938372633),(1692,8117288054694580748349),(1693,208915732537373),(1695,1540282755445891091),(1696,12618036865013211799574),(1697,5497553120163201982489),(1698,4685968444013859700798),(1700,7563957791726800871560),(1703,23623114839),(1705,97866601717799),(1707,11141300371),(1709,208915396993069),(1710,125908377215139),(1713,8302007697010741919892),(1714,208914457567285),(1715,30527775260712291088408584),(1717,436900846740611094),(1719,31133566520765789206003734),(1721,106114818891945),(1723,28790497374),(1724,549492487161913373),(1725,105011884073054),(1727,136904567357609),(1728,139652338819167),(1730,1044931881915711623),(1731,2150158270771006118245676664365097),(1732,1071984270166507670),(1733,1116979029519540358),(1734,1144037465621504206),(1737,14942245541958624911366),(1738,1002763471934451529142858489922),(1739,1441221704109383721),(1740,70125556787483128968192145),(1741,8449568167941815607444),(1742,122060287959187),(1743,11363649242107862130708),(1745,2211045120615058287348242096439340),(1748,229252201357348),(1751,119687567288493311217205314),(1755,990909029500002437),(1757,1261037035473543173),(1759,13134550211474074664996),(1760,118209446723737),(1761,972865490711109768),(1762,419244659253953566905695262797196106547206),(1765,8264848494286016135264),(1766,972895727750684808),(1767,1035932379846656168),(1768,7969952794534355206277),(1776,15237582618667453587521),(1777,1035941177416278183),(1779,15089914069593136472110),(1780,8560262142083443753095),(1782,4685936913317500362777),(1787,1711498158716493877),(1788,8523702369),(1789,10939957300),(1791,1116978479696093205),(1792,12545173125540996358164),(1795,1261054628464893974),(1796,732891939054826197901163962393),(1798,9371648634557662142485),(1800,7416370328337436999816),(1801,972894631259168916),(1802,1116978478018388033),(1803,841883855432524203454439301140),(1804,118207835963539),(1806,136903425523796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755731 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e650889bf1c01 0x25240008005124d 0x191c30e85d48003 0x18742024005877e) (w 0x33e36889268177 0x249a0bcc7c31b7d 0x9ac52c41858da6 0x22cc408418b924e)) (q (w 0x1c3449041a18686 0x29644938a4d019e 0xccc41641d5924e 0x6160c288ca8407) (w 0x1fba117c1251b35 0x318c6ae8b830a5e 0xa3e22d857084f7 0xbda149c61d05e5))) (q (q (w 0x9ec153c45b093e 0x1bba158cc63098e 0xac414942c5869a 0x117423d82f68527) (w 0xf0431289c30856 0x2e0c26386890a5e 0xa4c13d8c631aba 0xa4c153887a8527)) (q (w 0x9ee63184c704f6 0x2184162857f1395 0x1fc1d242939266 0x266a153c42f084a) (w 0x23e41d4842b0126 0x1bcc6318d5d074a 0x14bc13d86e10782 0x3c414942b18c3a)))) (q (q (q (w 0x10ac1f7831503aa 0x8bc37982b100fe 0xa9c258848b1a0a 0x14bc13d86e10c3a) (w 0x8be6ae83c118c6 0x19ac2cf82430639 0x4d404a89cd01c6 0x15c42638d05005e)) (q (w 0x109422d84b1096a 0x187411783c10856 0x1a1c4e68682812b 0x18741178d5d101a) (w 0x38e16c83c11a2a 0x23401788c11a09 0x19ac2ee42438782 0xf040178035085e))) (q (q (w 0xe9213dc87d0c3a 0x9ee6ae827b1b3a 0xa4e2b681e11489 0x1a94153c1ab02b9) (w 0x1c7446b87170322 0x17344dc86cf0eae 0x134c149802b0d8e 0x15b40f0887d01e2)) (q (w 0xa3c21780610ae2 0xf0430e80110a9e 0x2d544208861069a 0x9ee04a822f04f6) (w 0x86e21b821b07f9 0x19d43fe863d1ac9 0x82c2e6824b0b82 0x120c36b828911ae))))) (q (q (q (q (w 0xff420c82430c66 0x25430e83c10f5a 0x2184117884104f6 0x764672424b83c2) (w 0x15c426385531a0a 0x86c12583e9116a 0x25420ecc27b012a 0x1b34377899d14a2)) (q (w 0x1b5c46b834d01fe 0x17741fe863d0c66 0x218449381d90c16 0x187411783c11082) (w 0x18ca0ecc27b012a 0x76402183fd0da2 0x15c204ac09504f6 0x1a2404080050fe2))) (q (q (w 0x258c2688d0504d2 0x8bc1e080950006 0x324409a40958c3a 0x13ac27986890992) (w 0x187411783c1012a 0x204696800e812b 0x131c45783a7000a 0x13ac4518a730d12)) (q (w 0x25430e83c11aba 0xe9c24f8b8a826b 0x357426482f7115e 0xfaa0ecc61d0782) (w 0x175210dc00f093e 0xea4212824b8cd6 0x764682811d074a 0x15bc2b3821b1aba)))) (q (q (q (w 0xf0430e8095026a 0x9a412180ba84d3 0xf0404a81350ace 0x25b421f40958c3a) (w 0x8a434482f70436 0x35740988a531a0a 0xf0404a85eb0c3a 0x13ac25885708177)) (q (w 0xe9421c83a7084a 0x2542f5861d1aba 0x37a205dc0bb0782 0x219a09ac21b094e) (w 0x2ea10dc96d0d12 0x25410d83c1026a 0x1a2c34d40bb8c3a 0x17ac6ae861d0436))) (q (q (w 0x2192114c3c1012a 0x24cc40e82439642 0x8a42158cbd1082 0x3c42b1822f0d26) (w 0x12d424584c71a0a 0x86c05d84451bd2 0x187404a85eb1aba 0x90c42042298782)) (q (w 0x90e499881d1152 0x11146f482290495 0x2542f5821b0176 0x25630e83c11aba) (w 0x2ee26484c705ed 0x10a4028804f0641 0x17e02e805e8437 0x8a632482050bb9)))))) (q (q (q (q (q (w 0x762125c1311a55 0x12144be41d9898e 0x86a134c69718ea 0x2d94015405f80be) (w 0x268a10dc3611452 0x28a440689510e1a 0x134c1ff8d5d00be 0xf0411485271266)) (q (w 0x29c434580950a5a 0x274c3fd427b8c3a 0xa3e19986b10513 0xc4202ac8f900aa) (w 0x249c02a8133051e 0x177431e868b0a2a 0x149c296893304f6 0x187453883c1012a))) (q (q (w 0xf0430e85dd0cd6 0x20b41998cb080ab 0x34ac2aa88ab0276 0x8241e088f9023e) (w 0x24cc2be8b1700aa 0x14b428a89270a4e 0x8ac509427b812a 0x8da115c2e711d2)) (q (w 0x268c15d823f0bc2 0x86c63b827b0456 0x1eec3d8873f1322 0x8a46ae857d0b56) (w 0x25140f083c10c3a 0x122c28a8927002a 0x207403885271266 0x1540ff88a9096a)))) (q (q (q (w 0xffc04a89a50a5a 0x159c125423789a6 0x9ee3338c368497 0x10ec147c6cf11ad) (w 0x92c430827b0ae6 0x3574342823712a2 0x24cc26983ff134a 0xf0430e82290a4e)) (q (w 0x14b458b8515124e 0x3c41214237812a 0x25dc10186b08487 0x18f412185ad0f66) (w 0x122c25a82370baa 0x14b42938933045e 0x7fc1e0861d012a 0x15f44be420380aa))) (q (q (w 0x303c4ed42378d2e 0x249a121c7b312ee 0x24cc28a824b9a9e 0x9ee04a85270a5a) (w 0x17c47c84c90485 0x9ec3d889910436 0x175431e82e709a6 0x15410485150406)) (q (w 0x35741e0861d0452 0x254293852d1266 0x235c11b8c2e8437 0x31fc1638674846f) (w 0xb9c00a828d11d2 0xc6414f86748487 0x541e0805f18fe 0x80c10d85cf05ce))))) (q (q (q (q (w 0x9ee30e805503fe 0x90c13d8a290db1 0x3574101821b0b9e 0xf0430e82290a4e) (w 0x254296805503fe 0x80e2bf892680ab 0x14b429389330a2a 0xa246b2421b812a)) (q (w 0x18f411b82438c7a 0x24cc30e83c10bba 0x14b428a89270a4e 0x36a11bc055012a) (w 0x82c4b983e31276 0x1ec414e89d90e8e 0x31d419d834b05b2 0x1bac13485a71542))) (q (q (w 0x1a5c0f0894911ee 0x20042348b170afa 0x36c140826881b7 0x21842b3856f162e) (w 0x254434b857d15be 0xffc4d2861d0d9e 0x249c293893309a6 0x25429680550a2a)) (q (w 0x15fc1804269846e 0x78413489a30686 0x24cc26983ff046e 0x145429689270a4e) (w 0x2ea11bc055012a 0xf044708d2b000a 0x2d0c5b540bb846e 0x27540ec800314d2)))) (q (q (q (w 0x238469580bb000a 0xf046ae821b1a86 0x8dc28a8927045e 0x1541a1852d134a) (w 0xffc04a84d31346 0x23e465e8d848177 0x2b7c4308c2d0466 0x1b3c4a886970afa)) (q (w 0x149c499820105b2 0x2ec02a8515124e 0x254296861d046e 0x2efc5fa816083b3) (w 0xd841ba89510286 0x1a2c12f8dce8437 0x17d410d86490baa 0x22bc47080f10416))) (q (q (w 0xf0430e823703b2 0x145449380550176 0x14b426983ff134a 0x36c4a841d9812a) (w 0x34ac26380050d9e 0x76401a820711c2 0x269430e83c10176 0x149c49984d307fe)) (q (w 0x25428a852d124e 0x255a002c23700aa 0x17c24584b51876 0xd343758c2e806b) (w 0x36e08e805f90c2 0xd202fc05f124d 0x1b3c4a8857d101a 0x36c02f812f11f2))))))) (q (q (q (q (q (q (w 0x357445480f1124e 0x24cc26983ff134a 0x192434585150a4e 0x145388d2b0bba) (w 0x15411b83c10c3a 0x268a01ac0950a5a 0x134c1ff80350486 0x145449385271266)) (q (w 0x177404a852d00aa 0xd61e0861d000a 0xc643438c2d0f01 0x14b46ae880d01c6) (w 0x34ac3458055012a 0x1774324823714e2 0xb6430e83c1000a 0x290a002c0bb006a))) (q (q (w 0x209201acc4500c6 0x15f44224055969a 0xc4202fc99112e6 0x16145454095840a) (w 0x196c36888a48177 0x147c1fa40db9152 0xeb4249840a81c7 0x13742268e16825f)) (q (w 0x11b41a185fa83b3 0x82e5878310840f 0x359440885c51b51 0x33fa10dc9770686) (w 0x136c34086791492 0x200211bc6f1145e 0x5e43cd42438b2a 0x5e666f83af0bfe)))) (q (q (q (w 0x13d44868a1713b9 0x146c259426982a2 0xa0649c80da84f7 0xa262d38c471861) (w 0x2104149c6d1106d 0x17dc1cc85f8853f 0x26fc4bb89648563 0xb4e2788c6a858f)) (q (w 0x8da024c049081d 0x2fdc35d42378216 0xd4450a889a85e7 0x77444683a306b2) (w 0xbde09586fb1176 0x7241c9854f0ae1 0x544656817504ca 0x1bec22f85190256))) (q (q (w 0x54c0ba42659176 0x36a19cc127064f 0xc4364425784ae 0x24ca19cc1270672) (w 0xce60ea83390a4a 0xce40e4851f153d 0x23e219cc1d5024e 0x72428f835191ca)) (q (w 0xe54472435b8daa 0x1ee449985250c6a 0xce60ea833906b6 0x174c21685d107a5) (w 0x544287800308fa 0xb6406d435b80fe 0x7fe0ff80da85b3 0x21d21b8c6d31265))))) (q (q (q (q (w 0xce41b881c90a3e 0xbac18741c983aa 0x54c36e4339822e 0xe4e40686648723) (w 0x8721ccc28d0cc9 0x876095851904ca 0x21c40fe89f91419 0x24c31588771462)) (q (w 0xe8e1ff89250a46 0x16840e981631239 0x7541d186d3121a 0xe8e0e485a103a6) (w 0x125c1d788191395 0x58c48643a58c0a 0x224c0a98398874f 0x148c5fd83508733))) (q (q (w 0x24f41cc81d486a3 0x99613282f68733 0xbde291808b064d 0x222c193c1530fd9) (w 0xbdc48643a99126 0xea410e891d02c6 0x14320b1c12703aa 0x224c4868a1713f2)) (q (w 0x287a10ec8f902a2 0xc2a17bc3af092e 0x45c17b821d0d1a 0x24740e4831301e2) (w 0x155a10ec1d504ca 0x9a44fc8bbd06b6 0x54417b890d142e 0x1684078811711f2)))) (q (q (q (w 0x99448e88930392 0xe640b1881d03aa 0x5340a888f884d3 0x5d41d28a16829b) (w 0x36c0e482690b0a 0x7540a68265123a 0x25440b1881d043a 0x88a134c3990746)) (q (w 0x226a111c605075e 0x6f447c84cd176a 0x243450b835100fe 0x83c13182690446) (w 0x53406d821d03c2 0x7540b18265123a 0x7241d183990b7e 0xd5c1c941c9903a))) (q (q (w 0x58c0a688930392 0xd441d3414d83aa 0x99448e814d038a 0xe4436981d502c6) (w 0x35fc06d414d83aa 0x13b4645887882c7 0x19840b741c989e6 0x22c1ca814d0976)) (q (w 0x251449e875d121a 0x137c1b8814d0da6 0xb9c4168dfb1116 0x87617389eb01b6) (w 0x87436985a306e1 0x98e1e2891c843b 0x222c1318d730439 0xb9c416815b1bf6)))))) (q (q (q (q (q (w 0x1b7409d896e843b 0x26ec49e4263829a 0x2dfc4ad813b042a 0x19e434b89510dba) (w 0xaa132c2e7029a 0x25cc4e2826315e6 0x99435687f30ff6 0x87450384d30666)) (q (w 0x98e0a683db105a 0x1fdc1158633112d 0x8bc0e48c8b0aa2 0x13d40ad890d134a) (w 0x74c2698359029a 0x137c1ab880d140e 0x20b410e81dd1116 0x25120e4c6d305ce))) (q (q (w 0x222c26f86d304c6 0xb9c416821d03ba 0x1b5c36989330392 0x1b745ef89508393) (w 0x534428893313d2 0x1b4c0e4812701e2 0x1f406d414d8dae 0x72631480da80fb)) (q (w 0x31a0e9c1eb0445 0xb4439380d908fe 0x77604181c504be 0x1ac2019c1250065) (w 0x2dcc627421d869a 0x2c3400681cf02a2 0x73e12980da82a3 0x1d22111c1530fb9)))) (q (q (q (w 0xe141c58365056a 0x362a115cd971bce 0x8be36981bd17f6 0x26445c4836f0ab9) (w 0x125424885c10e42 0xd344bc87fd0fe6 0x207411788611a76 0x249c50b815314ae)) (q (w 0x2d4000890d17be 0x1614369894902b6 0x2c52117c14d01e2 0x168414f42538976) (w 0x9962c58b0884c7 0x36a06ec0dd01b5 0x1dfc06d42698b12 0xb4631580da853f))) (q (q (w 0x2dba17bc86b082d 0x9b40c343598086 0x4860dd8120830f 0x141a136c4370ab1) (w 0x1814704435b895e 0xe461738a1286e3 0x139a03dca3f00f5 0x18bc3224007800e)) (q (w 0x77600181dc8727 0x310a1cac6311361 0x148c45b43998c5e 0xa61cd80288747) (w 0x25a1cdc57b07ad 0xd3411b40978376 0xb9c51f887e846f 0xb2e16580da874b))))) (q (q (q (q (w 0x36a166c2cd01b5 0x7e406d42cf859e 0x7de0fb80da83f3 0x36a15fc2bf01b5) (w 0x188c06d42d785ae 0xea631680da874f 0x36a1d8c61f01b5 0x184c06d43c18c4a)) (q (w 0xf5e30c80da879b 0x36a16dc2db01b5 0x23c06d42c38586 0x24e04980da811f) (w 0x36a044c08901b5 0x20406d4085810a 0x7f60fe80da8103 0x36a124c24901b5))) (q (q (w 0x89c06d421f843e 0x7ee0fd80da844f 0x36a100c20101b5 0x89406d408d811a) (w 0x94612880da844b 0x36a127c24f01b5 0x8cc11840db84aa 0x83e119820e8463)) (q (w 0x262108c2330421 0x8cc04d40998466 0x8ce5e78b088137 0x36a12ac2270bf1) (w 0x28d412243e985b2 0x28321f5c5b91746 0x19c3e943f38a72 0xfee173897a87eb)))) (q (q (q (w 0x337a1fec70d0f15 0x26fc23b881105f2 0x1b1c1fe42f9875e 0x1b443dc86d30f12) (w 0x4bc30b43fd91f2 0x10161a187da8807 0x1b1c3c586d30f12 0x146c5cc441191f2)) (q (w 0xb6c0e184b6882b 0x30041fe41c38152 0x7e440640318062 0xff220bc1cf0632) (w 0xc7c5238419844a 0x37fc5bc442197d6 0x1a044e8442b90c2 0x7400f801905f6))) (q (q (w 0x7636988d28033 0x1b4c468401f9292 0xb3c12b42fb8086 0xb3c1618270885f) (w 0x1d141fa8aaa8587 0x12411d43f58c0a 0x1263bc873700ce 0xb8458f829505f9)) (q (w 0x103c628849308d6 0x7ac1d78b750826 0x3ec08686e90c0a 0x139417e4295860e) (w 0xb8630281eb05c2 0x1cbc3b083d90705 0xfd43748c510dbe 0x7ac302804905c2)))))))) (q (q (q (q (q (q (q (w 0x43439b8343075e 0x2d44a4830701f6 0x33f457042e182b6 0x118c3e1879b0eaa) (w 0x1dd420082e10082 0x12414a8307033a 0xd0c1d781eb0c0a 0x2d44a487370ef2)) (q (w 0x2b0417e404182b6 0x1e7c3cd85c10f86 0x4bc2468b1f09aa 0xd0c02480410816) (w 0x7ac1d789490ef2 0x86c183810d0c0a 0x20d448e8a170083 0x75428f893302b6))) (q (q (w 0x243450b8ae28093 0x110421b84f51126 0xfbc1128ca0833b 0x148c0a981751b16) (w 0x14bc27042958126 0x355c1fe42e18006 0x926044807d0492 0x31ba183c3af0f81)) (q (w 0xe0e486892707b6 0x2dfa121c5970485 0x241fe43ef844e 0x352004c013001e) (w 0x5ca007c0d9009a 0x53c1fe40138232 0x4a026cdc302ee 0x4541fe40138296)))) (q (q (q (w 0x45654f87e310ea 0xc7a0bbc153037a 0x33e2200c22502ae 0x159c2b044098812) (w 0x102e50d84091906 0x300418d83790461 0x1fc1fe8aad05de 0x54c0ba808b0126)) (q (w 0x60e0c182f08827 0xff2178c3a715a1 0x10e634684c9192e 0xb3405884af01a5) (w 0xb6c12b42cd8396 0x10fe1008a7c8877 0x2462222c3a90d25 0x34240a843cb8796))) (q (q (w 0x105a0a8c4c50006 0xafc109827105da 0x89c06d81cf0596 0xbb416142bf87ae) (w 0x29d2165cdc101b6 0x1321dfc3bf0c3a 0x12046f143d79ba2 0x49c0fe8312882f)) (q (w 0x281c21c8cf4889b 0xff221cc6930256 0x1b2222dc69b19ba 0x1ae222ec13309c6) (w 0x134409a445f945a 0x13c0298cc0826b 0xc6c151823080a7 0xa8e17781551802))))) (q (q (q (q (w 0x83410a87c91225 0x52c1778249063a 0x18403e80890f72 0x10c49685ff07b6) (w 0x8540e481ce88f7 0x7843ca8a331746 0x5d40788cd50c6e 0x24b418484bb0276)) (q (w 0x58c495847b0086 0x244c0e4820c88fb 0x16ca23ec90308fa 0x350454b8807176e) (w 0x2334021892d0276 0x244c25d89030da6 0x24d223fc47d0a62 0xc6c1b086c7132a))) (q (q (w 0xd0c03e87b905de 0x1b4c466847f0792 0x1ee41b08a048903 0x73c1568225070e) (w 0xd0c1d3848104ae 0x1b4c466847f0792 0x163c44e88108903 0x35044a98a0f028e)) (q (w 0x1d844b989771526 0xf241a184810ebe 0x24b436988cd125e 0x244c25d89030086) (w 0x120623f847d0a62 0x372c140879710b1 0x73c5f582250542 0x12040b686cb04ae)))) (q (q (q (w 0x240c021892d1106 0x11fc23e85311226 0x176406d416d874e 0x9c2240c31f063a) (w 0x28a4176831f043e 0x7ec0b642ed90fe 0x12ec1c6893505da 0xf6c23e85311226)) (q (w 0x2334021892d1206 0x5b6441847f0da6 0x434241ca33182d 0x7dc1228cd50f7a) (w 0x12162ff85b903c2 0x1214217c1c9085d 0x11ec1848149028e 0x24d4176816d1256))) (q (q (w 0x233444188e7071a 0x24b448183db0da6 0x14c448984bb0086 0x120a0b6c47f08fa) (w 0xfac07d87bd008a 0x17fc1848cd5048a 0x7f4100892b0b72 0x240c1ed88e703c2)) (q (w 0x244c25d8043125a 0x5b400b847d0a62 0x24d421782ec808b 0x24b41ed8883071a) (w 0x1b4c46684bb0086 0x11f429889131206 0x1140b6808908fe 0x4ec5d385b2808b)))))) (q (q (q (q (q (w 0x1eb44898ca70976 0x233427a800305c2 0xea404980430da6 0xfca0b6c0450a72) (w 0x58c112820d0ce6 0x14e41d480930086 0xea404981cf048b 0x2314122848087d7)) (q (w 0xea429c816d07d6 0x13d444180450126 0x5b63138ad4808b 0x33d409d84b9174d) (w 0x14c40958a0711fa 0x5b436988cd041a 0x244a122c6c7126a 0x1b4c466824510e6))) (q (q (w 0x24b40b6890307b6 0x91636389350086 0x19dc30d8df70bad 0x1b4c46682450b6e) (w 0x8343b8891287d7 0x24d44bb83eb0c36 0x3ec44e43eb8d8e 0x193c106840f1226)) (q (w 0x179430d8219046a 0xf6c301892f0bd2 0x1b1c49a8043125a 0x914022816d1206) (w 0x86433e8a228433 0x1de43d187cb0b0e 0xbf449581e107d6 0x914021892d0886)))) (q (q (q (w 0x5b448186c7126a 0xd0c4664045808a 0x11612280450da6 0xf6c10cc6810719) (w 0x1b1c49a8043125a 0x5b436988cd1206 0x10c6f0892c846b 0x8d4022838d8e9e)) (q (w 0x5b448186c7126a 0xbfa022c6d3119a 0x10c49683db0432 0x24d4022816d1206) (w 0x1b4c46683430d8e 0x1b1c49a838d048a 0x1b4c466816d1206 0x71404c8174808b))) (q (q (w 0x2661fe80130296 0x36a022c0451265 0x7720b6c227079a 0xcec66140ab8156) (w 0x7760a5855e838b 0x73a10cc25310b1 0x8d611280810902 0x91618c82a104a1)) (q (w 0x11c2129c0850875 0x1ae44d08c770532 0xa6634b85b916be 0x282432081ef0b91) (w 0xe420f7c34b0c82 0xbfe1ab888b043e 0x36721abc1f704a1 0x2921c6cb4f082e))))) (q (q (q (q (w 0x6540c080230dfa 0x7fc2ee40238322 0x22420843918762 0x7e420c407d80fa) (w 0x45c1e443eb8902 0x55c47843f38296 0x114490440f844a 0x105e2bc84ee8823)) (q (w 0x95a054c0a911e9 0x1321f5c2ed07d6 0x6fc049804d94da 0x1a2c10544198a6a) (w 0x82e2ee85d70756 0xc5e18b82a1049d 0xfaa16bc2d70ac9 0x77604981dd02a6))) (q (q (w 0xbe646382f9119d 0x5b21f5c411106d 0x52c1bb807d0586 0x89c4c28d890632) (w 0x9520a5c659079a 0xac212ac3ef0d16 0xdd418f825500ba 0x1761f7868b044e)) (q (w 0xd5a12aca930d7d 0xc641bb8a290586 0xac61e682e7044e 0xa2204ac35d0129) (w 0x311c3a14357917a 0x19921aecbcf117a 0x114c1c9437582a6 0x25dc5f8881087df)))) (q (q (q (w 0x204460a83ee8823 0xfbe1a189771aca 0xa22217c33b17f9 0x1cc15e443b86c6) (w 0x143458689f8857b 0x13140a980930bce 0x80412b44438a2a 0xff2100c08d0782)) (q (w 0x6ec6a443c18252 0x11ee1f6894a88e3 0x89c1658c0100f9 0x6f41cb407d879a) (w 0x124c115843488fb 0x1af44f6422b8aee 0xea45e0447f96be 0x1da42e082748753))) (q (q (w 0x1f6006807c84eb 0x1604246864f1a89 0x120e61c89508903 0x21046528b5b19b9) (w 0x121627a891d106a 0x2f4a224c4491809 0x2c24224813d0c1e 0x1d9c1c789c5188e)) (q (w 0x4f61a187a90ec6 0x102c50e8a531001 0x131428a8bd717ca 0x36ec3a04449801a) (w 0x12342c187190fb2 0xd9c21d89ed0f76 0x200221dc13d06c6 0x102060c0c104da))))))) (q (q (q (q (q (q (w 0x1b442d9404189ea 0x10c00582a284db 0x121e0e48ad08017 0x16644a88697158d) (w 0x38a24ac3430ae6 0x128425588010996 0x147c0df84950b6a 0x4560a9811481c7)) (q (w 0x2dda182c34b0609 0x32f224ac46300ee 0x89c15f8c01011a 0x26dc31c42bf801a) (w 0xcc43ea44a1891a 0x16542cb83c68663 0x142c2ad8800878f 0xb449944a79a22))) (q (q (w 0x28c605402d90c2 0x65431c818108a2 0x1c844c8836f0322 0x1ff43f989791932) (w 0xd3469d86970b0a 0x15bc2b380088147 0xcec1a58b128957 0x102c2b78008895b)) (q (w 0x3428a84491436 0x2cc0fc82908817 0x87c177807b07fa 0x1ee200831f0636) (w 0x1c640af813b1af6 0x16ac199863d0f76 0x161434b8c6700de 0x2074689849705b2)))) (q (q (q (w 0x1be48686cf12a2 0x25442c28d7b05ad 0x2c5c33a40b38d9e 0x31d423f864d0a86) (w 0xafc4bf89450c72 0xb6447b8949127a 0x18f4633834b0676 0xb442c2869712fa)) (q (w 0x2f6c1b0807a83f3 0x14100891d16a2 0x264416c806f03f2 0x18f40598af30f62) (w 0xccc2c2869712fa 0x1be367895118ce 0x12b401080b90199 0x125c6938bd30dfe))) (q (q (w 0x23dc4a4890d1a26 0x7e2010c103103a 0x41c48e8021000a 0x1c1c4c880b300de) (w 0xccc3dd87b10e32 0x16146338af312fa 0x8636789510d2e 0x10dc5de84090bd9)) (q (w 0xf9c5c9406f898a 0x102404683c30882 0x2104010802c80f7 0xb1438840219266) (w 0x169c10385ac805b 0x1c644bb87670f76 0x1ea2059c7110e2e 0x5843b087b3187a))))) (q (q (q (q (w 0x23dc05983430dde 0x2c240d9845683f3 0x22f46238bcf027a 0x59209ec0b30b4e) (w 0x338c1b382bd0e82 0x1da44bb87a90716 0x3d409e87bb0f66 0xd0c05981f90206)) (q (w 0x24cc46b88f71292 0x6ce4208021121a 0x1846068a77014d 0xb40b081670276) (w 0x235c28a8c3912a2 0x9d43f541f981fe 0xa5c01f80190b82 0xe2c70381670f3e))) (q (q (w 0x1c4423681d9070a 0x1e42d385ad0ec2 0x25240fc891d14f6 0x3fc46b834111ee) (w 0x151c198401985a2 0x2d441fe850d023a 0x131428a807b152a 0x66006801910c2)) (q (w 0x235c00c8aff1239 0x8449988410366 0x26fc5768d9e8033 0xb40b340219422) (w 0x3fc00c890d00ee 0x1ac153402d9082 0x263c6288701014a 0x87414786a50be6)))) (q (q (q (w 0x1ff40c8819517fe 0x1c444a885c10e3e 0x29142e686f10ec2 0x24f40f5834d058a) (w 0x218407f802d000a 0xb600c88411292 0x22f44f683710731 0x1eec18281c50d52)) (q (w 0x1c6450889770e76 0x15dc2c087110e2a 0x1a5c03b850502ce 0x25244868c2f007f) (w 0x64499884111ee 0x344400b8b5080d7 0x1d6c23188010772 0x27b425689d90a86))) (q (q (w 0x18fc1b7849118ee 0x367c3548b230b52 0x25a44bb89910f76 0x1c4438787191422) (w 0x131426988f71292 0x292c1a5833b0b0a 0xff203cc1eb0d2e 0x36342048a1d1c32)) (q (w 0x1bc6068d11094e 0x1ee2628515152a 0x18440e807902b9 0xf9c24f8427010e) (w 0x4ec5a884090786 0x24f44a8806f00f6 0xffc00285150816 0x24cc42088d700d6)))))) (q (q (q (q (q (w 0x59a035c02d0032 0x23dc48680770166 0x1e6205811280df 0x24cc420806b00de) (w 0x12b2035c02d0032 0x26445a28bd3101e 0x319c3dd87b10e32 0x1be081858515e6)) (q (w 0x23dc4a4890d185e 0x2ec57440a591ae 0x3fe39b88030476 0x152c39a87230369) (w 0x1dcc3a6823b016e 0xbd431f8ae90052 0x1ce407682b708c6 0x7bc07f8a1112d2))) (q (q (w 0x1844a2881d0b72 0x2e4c23d80870bfa 0x11a41f3849f084a 0x2d4420483c30882) (w 0x1a5c2c2807b0276 0x102c49e895103d6 0x2941ff80050a2a 0x134c49988f71292)) (q (w 0x8aa014c0f50206 0x202c3fe848d0ed2 0xd0c34b8abd104e 0x2de615883e814b) (w 0x1eec0a087690dd2 0x2cc1a1813d168a 0x1e447b8949121a 0x1ac08180f50052)))) (q (q (q (w 0x644998841005a 0x78c1cc86a88053 0x1a0433c848d160e 0x1eec26b85450b5a) (w 0xeb450889bf12ee 0x141459287110e32 0x1dc08388f70a56 0xe62016c90d03be)) (q (w 0x137435484bd075a 0x1ae4df897709ae 0x2474499802d0031 0x1a82016c8410052) (w 0x1374354868109d2 0x28444df897709ae 0x1a5c3d98021020e 0x2d641a5810715e6))) (q (q (w 0xb41ff8c2f0043 0x2474499801911ae 0x247457f88410052 0x2200cc8410052) (w 0xa628d89970cae 0x1b0a016c00d04e1 0x344454079801a 0x3fe006835281db)) (q (w 0x21a209ec00d1451 0x343ea415d801a 0x716006880c8367 0x12720ecc00d0be1) (w 0x3407441f9801a 0x806006828c81d3 0x2e3a103c00d0541 0x34284421d801a))))) (q (q (q (q (w 0x9c6006869a8457 0xe8a13ac00d0591 0x344fb428d801a 0x25e00680968543) (w 0xca153c00d0879 0x341114033801a 0x77600681dc8447 0x116a0a5c00d0295)) (q (w 0x3416542bd801a 0xb260068316857f 0xbfa161c00d0585 0x3412242cb801a) (w 0xb5e00682ec848b 0x110a158c00d0561 0x30945b1400d801a 0xb441fe808d04ae))) (q (q (w 0xbd61dd801885db 0x1b3417fc7db12a1 0x6617a83430032 0xff216ac2d501a5) (w 0x4a41e540e981d2 0x6762ce819c8253 0x63c060812901d1 0x131427a815b106a)) (q (w 0x3a61fb891c8183 0x13d441a81511949 0x448e412982b6 0x644868129031f) (w 0xb7c4fe8b228253 0x5d46c6890a85bf 0xb7c18180f10132 0x1ff43f985c11322)))) (q (q (q (w 0x34440a889511a76 0x131427a815b106a 0x6457c857302a6 0x24f40f586cf069a) (w 0x4a403e88610182 0x243400c818f0032 0x26646b86d711ae 0x4a604c8c3910c1)) (q (w 0x54c6e682cd05ad 0xd142468b2c859b 0x1d841b381910b52 0xb14352871f138a) (w 0x1e3a162c3410de2 0x112c16682c501e2 0x4a44a8859b014e 0x330402980590ae6))) (q (q (w 0x131441a8ca515f2 0x56c47b894909ea 0x2641be890d10c2 0x3a4499801902a6) (w 0x1a4417f405390c2 0x1f603e801880b3 0x23dc052412980a6 0x264094890d1292)) (q (w 0x354c1fa42f59266 0x4241c28c2b1c26 0x1d8439b80f101f2 0x24f42258739058a) (w 0x2be40608573014e 0x24344a488f70a32 0x4a402988610682 0x24cc04c801902a6))))))))) (q (q (q (q (q (q (q (q (w 0x218407482f512a2 0x21841a0805880a7 0x640a9809900a6 0x24745698b9a80b3) (w 0x14e029886100b2 0x340ba822f1239 0x148c049895102a6 0xb640ee801900a6)) (q (w 0x235c00c805305a2 0x179c15188f8801b 0x1660a9852302a2 0x16448e810b0145) (w 0x21844a488f712a2 0x251400c805307fe 0x1b3c499800d11ae 0x120c430400d91ae))) (q (q (w 0x2b5c166880080b3 0x54c15f819d0ed6 0x148c1ff82d10126 0x1641be801900a6) (w 0xc0204cc933001a 0x2be449e857303d6 0xd040298019000a 0x1c0401240a390c2)) (q (w 0x1edc1a28747032a 0x1d841b183670e3e 0x8dc44f86a50de2 0x112c051891d0216) (w 0x54c0ce876b1002 0x341a080590132 0x148c1ff88611292 0x36499801900a6)))) (q (q (q (w 0x301c2ab868913a9 0x961f6852302a6 0x16600c8053001a 0x320c3448b1703b5) (w 0x16404ccc8714de 0x148c006861107da 0x1b5c006c01900a6 0x2d8c1d5823680b3)) (q (w 0x6429182d10126 0x34008891d10c2 0x198c49e40a380a6 0x170405184750052) (w 0xd040a98abd0ffa 0x644a8805911ae 0x4448e88610216 0x343668053001a))) (q (q (w 0x1fa465488f880b3 0x342588059155a 0x3600c80530a46 0x121470980a715f1) (w 0x640ad891d024a 0x26d41f24053801a 0x14640c740598c72 0x5dc00c88d7121a)) (q (w 0x28e46b800d0032 0x25e15984cd012d 0x1ecc328868f13d9 0xcfc19a84810cf2) (w 0xdfc5ea85a7076a 0x29e2c2898306d6 0xf7c1ec8cf307a9 0x222454687bb0f66))))) (q (q (q (q (w 0x180c03a84970576 0x42e08980a281d3 0x194c1ec858308f1 0x2b841f783990172) (w 0x19e434c89bf178a 0x209c3b687b30f62 0x2e61a184971112 0x3524530826f1001)) (q (w 0x23c0dd80d1015a 0x9cc16780b9103a 0x3447b815305ae 0x42c051890d128a) (w 0x34600c8519123a 0x4a66d481e30821 0x1f5c0948761016d 0x283c6ca40b78686))) (q (q (w 0x25dc544812f151a 0x1ecc3da83df00ce 0x43405b835d0dd2 0x1241a1863b01f6) (w 0x146448e80d10c06 0x644a488f709ea 0x126051890d128a 0x2072029c10b00a6)) (q (w 0xb5c0dd82730172 0x23dc0298153022a 0x24344a2800d0032 0x19e024810b0146) (w 0x20740a981bb012d 0x14c31d80e901e2 0x2434051804900ce 0x251400680191292)))) (q (q (q (w 0x5dc46b40499266 0x640248523001a 0x3414a801880a7 0x1f1c3f3881c80cf) (w 0x24f41e984630242 0x10b4213861d0756 0x3421b849f07ce 0x11fa04bc0190a46)) (q (w 0x26444e28a37191e 0x2d1c3af87670c9e 0xdac2c282bb1a36 0xa3404b85568173) (w 0xcd405c881d0122 0x1ec4c1836b067e 0x252447b895102a6 0x642918933001a))) (q (q (w 0x14c4a2804900ce 0x2074156847080f7 0x1ce43b087b70716 0x25e1a183bf127a) (w 0x35940f184910731 0x36a44e285a9082e 0x15cc0bd89770e72 0x367470c87610ece)) (q (w 0x207447c8d8b0f6e 0x25c048808b00fe 0x148c00688f70896 0x200203fc3430032) (w 0x54c045c19d0ed6 0x1ec205891d00fe 0xffc291805300ce 0x3400c89330092)))))) (q (q (q (q (q (w 0x147c0df81148093 0x126024800d0032 0x10400c405380fa 0x106499890d00a6) (w 0x9ac4a8897101e5 0x49428c84c50182 0x24cc024800d0032 0x1ecc1ae40678146)) (q (w 0x252447b80b70342 0x24f4303891d121a 0x124033891d0082 0x10605180531266) (w 0x235c0718c7904c1 0x3400c80410dae 0x94024400d8092 0x262012c019001a))) (q (q (w 0x10630883ed0a46 0x29043f482e511f1 0xfb43088041004a 0x1240068523155a) (w 0x1614169400d8032 0xebc1a5806a8033 0x16b450f88270f66 0x4ec1ee85a6804b)) (q (w 0x10637781610f66 0x12648f8aff11b1 0x165c1e385690011 0x19e57f891e80a7) (w 0x1ae1778a4f0365 0x95c2ee84591235 0x97c167864903f6 0x1944249839280f7)))) (q (q (q (w 0x944f2833b0696 0x16463385850032 0x1fd44648697020e 0x230c46385bf0392) (w 0x10c36988d111b2 0x1b44369882b119a 0x232417c8afc804b 0x236446785ff0fea)) (q (w 0x72417d86d3118e 0x2332012c00d004a 0x94440407d8da2 0x9600686c7001a) (w 0x1c5459c873b1315 0x59c59883b304ee 0x7ac24a85011866 0x1bc01f407f80ee))) (q (q (w 0x1be369800c807f 0x236446988c3007d 0x1bc463882b004a 0x1b1c006806f00fa) (w 0x2bfc48b4025801a 0x9ac024403f8086 0x1be0dc804986fa 0x244a04bcaff11fd)) (q (w 0x1b440dc806f15fe 0x266053883280df 0x20c442188370372 0x1bc05a883d1076) (w 0x251a037c6d10086 0x2782051c8ef014a 0xe741d0880b0d6a 0x29434b8a67157a))))) (q (q (q (q (w 0x27b2052c3430c06 0xd941b484930aee 0x164413880b03de 0x17fc1a1869714ce) (w 0x2bfc46f89150b72 0x25c0338a9d007e 0x387201fc06f01ba 0x25e06e806795fe)) (q (w 0x37404c403f807e 0x10c41d883d016a 0xfc42182931062 0x37e405280a2807f) (w 0x1ba204cc00d0086 0x3d4479873701fa 0x292c5338da90206 0x180462683430d2e))) (q (q (w 0x2424483890503d6 0x1bc021809911b6 0x266012800d007e 0x344409d80b31689) (w 0x359c078886301e6 0x24fc301807700fe 0x251c47d894d121e 0x10c26285170132)) (q (w 0x94006803f00de 0x247c0ef893e80ff 0x1bc03f8099121e 0xfe0068025007e) (w 0x92037c6d11205 0xfc00685ef080a 0xa4c01282ab007f 0x34363800d007e)))) (q (q (q (w 0xfe668800c804b 0x129203fc2690019 0x193c328864106da 0x27944bf8bdb18d6) (w 0x232408385850032 0x7c01f88cf00fe 0x10c46886971186 0x6600686d311b2)) (q (w 0x2d3c5398a2100d5 0x2914426899907fa 0x16f446781eb152a 0x14840218005098a) (w 0x84464401f8da6 0x1b4c46c8019003e 0x1f401283ff001a 0x12200cc00d0da6))) (q (q (w 0x1f4a00fc09704d2 0x3d41c58c2b01fa 0x1ce402087610e6e 0x2cc6dd81eb0c02) (w 0x9ac4a388fb127e 0x10c0028a9d0686 0x24d200fc049003e 0x19c1a180110fb6)) (q (w 0x340128019003e 0x1b4c155882a8023 0x1b1c00680110526 0x36340e84011801a) (w 0x2be46888003177a 0x149402184c5194a 0x14a4426400382a6 0x5e44098adf01e2))))))) (q (q (q (q (q (q (w 0xc12681d30d2e 0x54c41788cf03d6 0x234446c84870b0a 0x1b4c2928043118e) (w 0x20bc00140198b42 0x9ac00c40038b42 0x207c0a98528803f 0x18ec07480f11122)) (q (w 0x251c4a6890f123e 0x642438003003e 0x2202001c5250086 0xc2f78003080a) (w 0x189c56840038d8e 0xe00680110006 0x19a2006c61502c1 0x36bc21a806d1486))) (q (q (w 0x461ed84c10af6 0xb200cc1f31b51 0x1b3c310401f830e 0x25cc3d8800311ae) (w 0x15fc42089450706 0x1952010c003124e 0x40c3ef888f1506 0x113c0af87431612)) (q (w 0x33843f9870f0f62 0x18434b8b2b08c2 0x89c02e816d12a2 0x252447b82d9079a) (w 0x15fc420814311ae 0x249c01085df121a 0x11cc61740258006 0x28444b9898909d2)))) (q (q (q (w 0x945a287110e1e 0x23dc48680210bbe 0x15fc420814311ae 0x25fa010c003124e) (w 0x50c02a84f90cf2 0xc12540258afe 0x218201fc7190f76 0xc493857f15be)) (q (w 0x7041438e108083 0x1a412b881d0426 0x5c081815f00c2 0x19e4020897f07c2) (w 0x267c5a68d3f09f2 0x15fc42081431292 0x249c4a282d905a2 0xfc49e800311ae))) (q (q (w 0x15fc5598021000a 0x247201fc003124e 0x21040a1803f16a6 0xfe00189270afe) (w 0x7140738287034d 0xc7408e84ab01fe 0x247443084df0632 0x32f4023866f05de)) (q (w 0x25541288951011a 0xfc11386cf02da 0x252447b82d105b2 0x84001892711ae) (w 0x262431f8dc4807f 0x25cc23189ef07c6 0x1c443878a1112d2 0x25fc21a404183d6))))) (q (q (q (q (w 0x33844a886970b1a 0x24ec02080350d9e 0x24f42dc860103d6 0x2514597891d000a) (w 0x50c46b894911ee 0xc493857f1082 0x12601f802107fe 0x264402f864b0729)) (q (w 0x7a02ac70f08de 0x2b423286750cba 0xd6c23480d91002 0x10d425a82dd0382) (w 0x2bdc01a8061103a 0x24f44bf805502ca 0x338448e8861000a 0x254434b80470cde))) (q (q (w 0x1242ef89c10d9e 0x15fc01083ff007e 0x50c46b894911ee 0x7e4208003124e) (w 0x860a1859116a5 0x7e46b801f01d5 0x19fc24982b50875 0x50c2bf8537167e)) (q (w 0x164449340358686 0xc101403f8006 0x24cc01f8b9a8093 0x191c233403f8092) (w 0x7c26789508093 0x32c202ec003124e 0xd0c4208143007e 0x1f440018927003e)))) (q (q (q (w 0x21440b7401f80ba 0x25443758926807f 0x17646b80030d9e 0x17e1ed8603151d) (w 0xfa033c0471239 0x49440e808f0156 0x44e2891d191a 0xd840e2895f100e)) (q (w 0xd3443081bd08fa 0xccc46b801f05b2 0x25442be890d00ba 0xe5a01fc003124e) (w 0x1a616e80ad038a 0x15f423080d705e5 0x1c1c0d880cc80d7 0x31d43dd806b18ba))) (q (q (w 0x1d424b8c8d00be 0x5ec04e8069103a 0x247409281a30352 0x1a5c2be890d0002) (w 0xd2c1a68861037a 0xccc4a8803f0676 0x249c00f88d700ba 0x35c62e406b8006)) (q (w 0x1d424b805f18ea 0x251203ec6970afa 0x16fc30383990b0e 0x18f414886750422) (w 0x2a044e2844f0d52 0x200c402880712ee 0x714041848912be 0xe5c16080d506c2)))))) (q (q (q (q (q (w 0x207416e80690946 0x2474255846900fa 0x21840de806b0002 0x1a5c1a6833b0696) (w 0x23dc4a8857d007e 0x17419988d7003e 0x1b3c0018927121a 0x25741eb400191ae)) (q (w 0x2544033852f0026 0xc493894911ee 0xd3443081bd0002 0x1b3c00f88d700ba) (w 0x4641e0400191ae 0x1d424b805e8027 0x1760898000807f 0x17e1ed8a251569))) (q (q (w 0x17400f814b128a 0x249c000857f121a 0x25cc12a40678006 0x1ec40a382b503d2) (w 0x1c2465882470602 0x15fc1a08a250b4e 0x44a488f700ce 0x19e0018927121a)) (q (w 0x93c2fe82151035 0xecc6df406984ae 0xc0c49e81110bfe 0x7c0ad81e103f6) (w 0xeac2ff89a680d7 0x184124840d151e 0x1aac31e806b00d2 0x13dc16786810cf2)))) (q (q (q (w 0x25dc4b98a8905ae 0x51c0a485c112d2 0x1ecc3d887b50276 0x125c64687510f76) (w 0xf6c000834309a6 0x243402e814b128a 0x249c00f80670afe 0x2a43a840698006)) (q (w 0xb6c0b7813b10a2 0x1a440e81bb011e 0x52c4a283db0afe 0xc493890d00ba) (w 0x7c0338861024a 0x171c0f4839e80cf 0x25cc1c282fd0f9e 0x1eec3d887690b82))) (q (q (w 0x1a62bf8d4f0686 0x15fc034867b1015 0x44a4834300ce 0x19e0018927121a) (w 0x7c0a586e31289 0x247425d890d00ba 0x1a6001892700ce 0xa5c15a81eb07dd)) (q (w 0x2b0c12383010f66 0x1ae2bf83430b4e 0x4033891d00d2 0x4a033c003124e) (w 0xb844288175046a 0xc049814b05a2 0x7c033852f00ba 0x6ac23584fe8027))))) (q (q (q (q (w 0x19e43fe819104b2 0x1bc452585c10e3e 0x36a43d1876108ea 0x3662034c34103d6) (w 0xf0c04386331722 0x1d625a852f1b6e 0x1c0c3fe87210325 0x1f60da80bd04b2)) (q (w 0xbbc03e885101dd 0x52403a83fd0992 0x3e40848ae7007a 0x1e34218806901e2) (w 0x15fc2e386e70b52 0x1ecc2f98385103a 0x31346d487610e4a 0x252447b88610682))) (q (q (w 0xffc00189270b42 0x4c0f58001003e 0x1a60338005127a 0x4c00287391279) (w 0x1f603380010686 0x12d45f6885102e1 0x207415681bb0122 0x1f43b087b70716)) (q (w 0x4c0348343024a 0x19c000801f0a5e 0x20442298d648027 0x51c08683e112ee) (w 0x2ebc33f8ab50f66 0x25142bf85a719ee 0x17400f89490296 0x4c48e83430976)))) (q (q (q (w 0x1ac0008003124e 0x249c0008013123a 0x1e6449340018006 0x1b5c46b80030686) (w 0x1b344a880011266 0x210a000c0011266 0xff2009c93f062a 0x2a3200fc08d0102)) (q (w 0x58c41c405d8926 0xc0c540678a7a 0x1a4368892080d3 0xc52680030002) (w 0x2fac21f40698002 0x26f446783610842 0x4ec2ff8991130e 0x32343a88a8f0f62))) (q (q (w 0xf6c2be8073092e 0x2a8a035c04311a2 0x193414486750696 0x201c442864b0176) (w 0x122c24989770f62 0x1d443d18973152e 0x204c16d8143160a 0x230c0e483db00d6)) (q (w 0x402188d111a6 0x1a446c857d0d2e 0x9a4463406b919a 0x1b1c36988c900d6) (w 0x1ae00086d10002 0x178c4c882df0fc9 0x15f411687950276 0x1a5c26b89c915d6)))))))) (q (q (q (q (q (w 0x1b4c46c88cd11a2 0x12ec08386c70da2 0x4021800300d6 0x39445e406b80d2) (w 0x3409f81450022 0x1014035400d8686 0x24d40018d8080e7 0x436386d100e6)) (q (w 0x9a448783db15b2 0x1b4449a8aff123e 0x10c039894700d6 0x1f603480010d8e) (w 0x1cb431f86430031 0x22f4374876d0f66 0x3400881030926 0x4fc0a284070686))) (q (q (w 0x9a448783db00fa 0x25341a18aff123e 0x1cc47d8935128e 0x10c03586c70da2) (w 0x24fa006c0690002 0x1b1c008c90f000a 0x1b4c26788d08033 0x1ae03480010086)) (q (w 0x1aa004c4af0011 0x1ce034800d1bda 0x7ac49d804102c9 0x1f66bb87c48083) (w 0x1eb403081430081 0x1f42e583ab026a 0x268c0ad80430006 0x18040f5862709a6)))) (q (q (q (w 0x1446785b9001a 0x1b44466857d00d6 0x403986d3118e 0x14037404180d2) (w 0x184368892a80c3 0x106202804080c3 0x436980211191 0x86202804100d2)) (q (w 0x106010879d0001 0x104006803500d1 0x4021894111de 0xd600680691822) (w 0x1ae02186c7128d 0x1be010826d0001 0x1e8c0124035806a 0x441a187390e22))) (q (q (w 0x1ac006894d123e 0x1a40008021006a 0x15d433f400d8082 0x4363800c8023) (w 0x2bfc020400d80de 0x834415400d801a 0x7240068a630da6 0x83442140218002)) (q (w 0x40e4826b004b 0x41e2800d0042 0x7b45744021801a 0x17044b482e3056e) (w 0x13f46b787ab0f46 0x340ea83db016a 0xd62dc81eb0006 0x4020c6d31055))))) (q (q (q (q (w 0xfc4094069801a 0xd409d81730376 0x21342dc812503de 0x186c33786971172) (w 0x1a43698531041a 0xbec2be8603003a 0x226400181d50002 0xd6010800114c6)) (q (w 0x1ce4423403f84d6 0xd0c012861b127e 0x8401a803f123e 0xc00681d50002) (w 0x185a010c0010d8e 0x20c201ac5750af6 0x111c415403f84d2 0x92034c6d30836))) (q (q (w 0x1a4135890f0c4e 0x1b1c00680210002 0x3400083c50002 0x9636883ea8043) (w 0x4001800d0042 0x28cc3be84028043 0x1e543cd85750af6 0xf6c2ff8ae10f0a)) (q (w 0x12ec05a82fb1172 0x1aa4325839280d3 0x2c2c403842f1ab6 0x1a5c3d18a9712ee) (w 0x4363889914aa 0x8400181d50976 0x1e142be806880d7 0xbec1ed806b0b7e)))) (q (q (q (w 0xc00681d50002 0x9ac4a340698042 0x402180690d8e 0x75401084bb0dc6) (w 0x400180250006 0x1b440004025801a 0xfac0d0884680d3 0x20c4313883900d2)) (q (w 0x401286d31056 0xc00681d50042 0x1ae10d884680d3 0x4369882b00d2) (w 0xc00681d50042 0x1b44001800d07d6 0xc5445c40698002 0x1a400080250836))) (q (w 0x260c009890e80df 0x341a180250002 0x114000806f0d8e 0x9600181d500d2) (w 0x11401080b5008d 0x74034800303aa 0x43ce8001001a 0x1b)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2031669),(1,1761333),(2,15369674953),(3,7674683292164526555269),(4,119860794867857),(5,136903627268137),(6,15032909877),(7,7674638256168252833927),(8,53332421566524),(9,9372067496261042602008),(10,15504023604),(12,1121513413660147784),(13,153933305790469),(15,110510717607976),(16,688181),(17,386578881703757223578393265806982441500688),(18,15033204789),(20,1013428127350202518),(21,139649050722388),(22,12483674284),(24,968365190423847046),(25,123709353599129),(26,59485508650031222471748629415198269506),(31,9187437898995702497304),(32,136899398729752),(33,2040039),(34,123155570753623),(36,69219120677191388379717777),(37,124824173590529663033212935),(38,7969898751339095335048),(41,8449622218285310992597),(42,5699671566227285349614145916911638),(44,4686022490508124348489),(45,140200685658164),(46,3837359658831538864136),(47,31133418946813199529811997),(48,1121513411915284552),(49,1261055727171215367),(51,5050874653132219455599429143560216),(52,1245237),(53,3726679199887644958773),(54,14647043593583743614985),(58,4543789653937504505964140147294341),(60,103915527053364),(61,628943666141044542923605385256),(66,79723788017704),(68,84121834528808),(69,631424381406321873130251010120),(73,110511187370024),(74,8449410521610939695156),(77,7379382251952721133609),(97,8781505959783715446919),(103,15101247574),(109,1044931881714384936),(111,7822284231713457963033),(112,1121513969188143188),(118,106115557081140),(126,89464348038143194538647559),(135,15717068780757343856017412),(139,84122639949876),(141,86321663205428),(143,117107988783156),(145,86321931657268),(147,84122639835188),(149,117108257234996),(150,86321663090740),(152,117108525670452),(153,117107988668468),(156,15385039467770273931300),(158,17114325164),(166,12953264180),(174,959364588843016244),(177,136904567357480),(180,1031430429486719028),(181,18858123309),(188,3800484189480675475476),(193,7748474770410060284051),(194,14362001472),(203,1842030526073380910),(205,467994533489602041545992814728),(206,77078171553880899432136776),(210,7564052382712339865754),(219,17614096561584327188257083269163991089),(225,8301741978034516303912),(227,1013398437112283152),(228,16712015912),(231,1044926384022028328),(234,1753174),(235,968391031362986036),(236,783716505653289012),(242,3837215526049128972293),(243,89464348029149190027550728),(248,7221260807318735326679160785797124),(250,10773389486384832880644),(251,95118829191208),(252,1044958823038181577),(254,90718635196456),(255,125905154768936),(256,125907034955828),(258,125905692565556),(259,12819341489),(260,125905155432500),(261,841870561897736527933711491124),(262,136904768659609),(263,1026915284114505769),(268,554644290392720721813535465492),(270,105015240130715),(271,11745419304),(272,208915397091373),(273,1148536114023440436),(274,11208286248),(275,15503515688),(276,1044961020786090036),(277,1121518367771648213),(280,1035923583015108649),(281,119696643127111071870582850),(284,31434469665959508711882760),(286,38387453524891685003911241),(288,186922815889476),(289,1117016417613045964),(290,8560140528398481260584),(296,1044931881714614312),(297,1044925283235307560),(299,1044931881580167208),(301,549494684238848041),(302,25502916735),(304,1117016417478754461),(305,15100739608),(306,119688342092276803060727874),(307,262472607915901564627768909849),(308,136903493492776),(310,16711139424),(312,109413353537668),(314,12483698833),(316,103366039601204),(317,68010268698601747129802897),(320,125906698272808),(327,17114792000),(332,4259929638372424429939190039788397352238661676),(335,125904013918248),(336,109411675840564),(339,574474001664461021613125083268),(340,15385052987366054592564),(344,140203235115048),(348,69825498636353),(350,7969961830872345886852),(353,12483698728),(355,229255422844996),(356,7047507506656709771304),(357,106115556081704),(360,15638011944),(362,7674624737122832187528),(363,140199276494888),(364,12953460776),(365,11879456808),(371,1466420),(372,842263300809064500),(373,12013690932),(374,68010047252083025527226408),(376,1121522215726293032),(377,4686022485557972779030),(379,671110017394835484),(381,16710942784),(387,267426484357436309217428865044),(388,3800484190580992712726),(389,103366039732276),(390,963875883843239997),(391,97867541938228),(392,846774597487591476),(393,103365100077108),(403,118209245290548),(405,127008022872199),(407,1044962122311327879),(412,90170222338100),(424,74961333821370200239407156),(426,103916399468596),(427,871541827770124650562340634668),(428,9187478466036428816584),(430,14943448025054197653570),(431,3578997148810605830161),(442,118210251923508),(448,1000352269719158944143560359977),(454,8486475169636828897427),(455,3449113),(456,1062975419294580776),(457,4021840609816753848364),(460,32946918338680239438708780),(461,3837359664329499680776),(466,140199276494900),(467,136904835899432),(468,136903627710504),(472,15638241320),(477,16644841536),(478,945824577209174883543120560172),(482,136903425425432),(484,105563183808564),(485,8449581681490282053765),(486,15638257704),(487,972895728220299359),(488,175926222888977),(489,1026937276964839556),(500,1044941227563221032),(501,123159664394264),(504,12684615777),(505,105563385126964),(508,4543774792309250213739999916032136),(509,117110606078004),(510,9798992004),(519,118206560108584),(521,9408812373322373472404),(522,9408852905719624179862),(524,1013420427614298152),(525,136902620020800),(526,4501460464282242719804),(533,85842883480344342202851388),(537,8449599695888791535749),(538,15053020595190753755202),(540,75263602223827190713188404),(546,136903694819368),(547,136903493492889),(550,846760851511083048),(551,14021110830164813267021),(554,10478097448975510773780),(558,1121514519010517044),(559,4686022494354267422768),(571,15385052987366054633508),(588,12988021090697735634960),(589,262472305868950137102397882384),(592,38387896242242555669504073),(597,121510330744989),(608,53332421566534),(665,8412152194057900466201),(667,3579060207452598640665),(678,15385134048311459332122),(707,12618144960200965808201),(733,103366039478324),(734,15436906723),(759,139654687866976),(772,10810089280713934290948),(774,1013428127953821748),(793,123160135065756),(811,1013430327178879126),(818,12751913012),(824,53174799168554637821301394886822797337),(842,12617556020),(847,1720444882952626235),(849,9408969986661927780404),(851,237500216344596),(859,382838955621646348),(864,12617809972),(866,210565000339543),(868,11007066164),(877,1751936540138848260),(878,140200685781044),(882,972895731106103391),(884,1823994134176776196),(885,69825498636348),(886,7748326147773932134452),(889,7969952822025031721012),(890,105565801275548),(891,25503309946),(892,14352044320389790793794),(901,207993875794555023565875363844),(902,8523620417),(907,3514649),(908,3547417),(912,3547421),(917,3252517),(921,2398355975300804952081),(925,3481897),(929,14942340130748496445506),(933,812120101421570639296444309529),(937,97868145918004),(940,841831266384576189692098322438),(942,3800484190580992712745),(948,3547457),(951,3318097),(957,31435023117832309941911560),(961,7084410009700300652596),(962,3800484194429417726025),(963,689132665597231156),(972,69824827367484),(976,792313664997628419433094979632),(978,572004986935320601),(983,5608481308422950846488),(991,1116996071815430196),(993,3481957),(998,3449191),(1000,17114792032),(1004,29319919473868719998050326),(1008,8523358237),(1014,11745280052),(1018,136904768676053),(1023,7969795168547397214260),(1029,67076719624252),(1034,572004985794273297),(1035,2398355985746165399560),(1043,67076719509564),(1044,2150158273491163044391430960373764),(1047,136904567349401),(1060,115464960131176044106907710),(1061,8412688192242478899252),(1064,136349710737540),(1078,12751790132),(1079,7969898751338826735668),(1084,116009483796532),(1091,4685864848026679713817),(1092,193520556646417),(1098,153937466564616),(1101,968358592548855860),(1104,1031422181739896884),(1107,107598235323386772274356229),(1110,5679337158002905117586178705793049),(1112,9371972920119111884869),(1117,990910129816936500),(1118,193520556679241),(1119,117108995498036),(1130,15089828501747556081668),(1142,125904350126132),(1144,11141300276),(1145,14905541226988472623148),(1148,136349240836228),(1150,139648044269620),(1169,16711852233),(1176,435579043897361968613270922097335309008913),(1185,103364630306868),(1196,18858385502),(1197,9408956496203809456180),(1198,1117003218775326857),(1199,210015244501054),(1200,1540282755446382614),(1203,1720444882952806462),(1204,3416421),(1205,3468379737509561810952),(1210,572004987136647193),(1211,3416445),(1214,67077457846366),(1215,549494686386733133),(1219,124826276812127629019258942),(1222,186922815889428),(1224,3383679),(1225,572016532612694076),(1231,1540284404713701401),(1234,119302649348120),(1236,119303454654488),(1237,2941269),(1238,14056873894463186116633),(1239,454916894383251529),(1241,436900846740586518),(1247,3416405),(1250,3514721),(1251,21542740062),(1255,3449173),(1259,106114818867350),(1263,53332153114649),(1265,262473514794756239832910438404),(1266,69826236915806),(1272,117110606028852),(1274,1031441424602669108),(1279,7969952790684990742580),(1283,117108995465268),(1285,8117540287063797243956),(1291,119307279974472),(1298,436900846472011805),(1303,3514709),(1305,3383655),(1310,15237582613719651172374),(1315,137454121820307),(1318,136903559987286),(1325,1071984268623085677),(1327,136903425769556),(1328,1148538315932745878),(1331,69823350947900),(1344,3449175),(1347,175930383802416),(1348,3449161),(1353,1540278906820042759),(1356,3449129),(1358,107),(1360,572024229395677246),(1364,1878058225996832845),(1367,3209967671400791711748),(1371,65289669010057028514914437),(1374,25502408764),(1382,436900846740488217),(1384,136904768675993),(1387,13825794191),(1388,436900846740488214),(1390,136354475802751),(1392,1531279404348096585),(1399,22884917335),(1400,3837386691424822042692),(1401,23623360609),(1402,25502916730),(1403,1261030437330010129),(1406,27918327905),(1408,136902083592256),(1412,14610298737421724516418),(1417,1783483730447679532),(1418,4685855845774891655188),(1420,1544748417559986184),(1422,229253879201812),(1426,382843353399721992),(1427,3800466176181677531144),(1428,153937466564628),(1433,3136252751050656874504),(1438,176481749901320),(1441,117657945956485),(1442,1261048030589820950),(1447,118761685827731),(1448,136353871487108),(1456,12544240881519320178708),(1460,210019539738718),(1472,1013431976379195542),(1482,16040476847),(1485,16644841598),(1487,69824827367453),(1489,13208332683068834390054),(1490,4686022481711024578585),(1494,53332153090073),(1495,436900846740611092),(1499,210015244443713),(1500,1035913683047817277),(1501,900805692213436477),(1505,1531270607113789465),(1508,193520556679185),(1509,63145226081519237826628251850025484304),(1511,23623114843),(1513,1787965337627713540),(1519,572010484829167636),(1520,4686022485558174400572),(1524,99135643833552435346219033),(1529,14647975849154721423385),(1530,3137817),(1536,14429765779),(1541,262470492148165809933201719312),(1544,3800466176181677662233),(1545,4685968442362645954608),(1546,25501900859),(1549,1711554781082427469),(1554,108312969494662),(1557,21475369019),(1559,16644579454),(1566,193520556564503),(1568,99135754586070623149301765),(1571,193520556695625),(1576,14905446628855839596585),(1578,117110941655092),(1579,5679337158002905149120721946222617),(1581,532539),(1582,69825498693694),(1584,382843356084420668),(1587,8523620412),(1588,1144019864978456636),(1589,436900846606368788),(1590,16711868617),(1592,999917878962102407),(1593,886453928013460644046087454726),(1594,572024230268117086),(1597,1878056575655624777),(1600,4686022481711225905177),(1602,229253879136276),(1611,972875386315767943),(1613,2251609936497299083896645445173292),(1614,122113314174702019548758057),(1617,119687567144357779625836585),(1621,136904567333017),(1624,436900846740406294),(1625,12751806599),(1634,13208620914545437368393),(1635,12544240880419002884121),(1640,136904567349449),(1648,53332421566486),(1654,69826371133534),(1658,70427898945374174726889620),(1659,53332153090070),(1661,69823350947869),(1667,70126220946839223790018693),(1669,175930383802428),(1673,1117002668414541833),(1677,1441187619047546897),(1682,57430543936511419664228425),(1691,10331293683941938372633),(1692,8117288054694580748349),(1703,23623114839),(1713,8302007697010741919892),(1717,436900846740611094),(1724,549492487161913373),(1731,2150158270771006118245676664365097),(1734,1144037465621504206),(1737,14942245541958624911366),(1739,1441221704109383721),(1742,122060287959187),(1745,2211045120615058287348242096439340),(1755,990909029500002437),(1776,15237582618667453587521),(1782,4685936913317500362777),(1791,1116978479696093205),(1798,9371648634557662142485),(1802,1116978478018388033),(1804,118207835963539)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755731 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1a4022806b0049 0x3400181d50042 0xc62000c0010da2 0x1a2c1954003843e) (w 0xfa41288031065e 0x3611383cd05b2 0x275a00ec32f07f9 0xff2010c15505de)) (q (w 0x87c1bd402582aa 0x133460081830636 0x54c47e403185de 0x11e0008c54808b) (w 0xf2a034c00b0579 0x47c187406b8266 0x4035406f85d6 0x1be000806e80d7))) (q (q (w 0x144c5c0865700a5 0x4095804480a7 0x73c1038cb2808b 0xec4039c22504a2) (w 0x27d403783fd00fb 0x40ff828105ce 0x5540ab83fc80ff 0x14e289805300d6)) (q (w 0xfec035c3330f31 0x249c0a688d712a2 0x2104095895b008a 0x1f447c40818002) (w 0x7fc140806f13ea 0x24ca041c00105ce 0x249c02980878e1a 0x128c0628006811b)))) (q (q (q (w 0x4c421984ab033e 0x6640cd40078002 0x26c1908e19054a 0x30c0038b5111f2) (w 0x197c1af881d04ea 0xba4188802d0666 0x24cc041815b121a 0x4f4002808100a6)) (q (w 0x409882e7012a 0x30ac6c387a0800f 0x1d9445e8bcf188e 0x8ec39e873b138a) (w 0x8245a88321042a 0x23dc4a4800703c2 0x2434041860300ee 0x140408015128a))) (q (q (w 0x25409e80531266 0x1e000813105ce 0xd9c1b187bb06ad 0x59c40b871902d6) (w 0x2d441e4408f8692 0x218404780f113ea 0x25240468951000e 0x20c03b82e711ee)) (q (w 0x249c0298933121a 0x41be80050102 0x275c4fa8b50800f 0x249c00388d702d2) (w 0x2512003c00105ce 0x20c03b8015164e 0x1448680070102 0x221c04140538002))))) (q (q (q (q (w 0x243400383db0102 0x400a8945000a 0x1e02989331736 0x14e1ed857d1599) (w 0x206000856b1415 0x65c5f081e511e5 0x19443a1843511aa 0x164260805d12d6)) (q (w 0xf6c03b857d047a 0x210a02cc6970c06 0x1b1c655805d8e1a 0x1cc1fe4083800e) (w 0x27d40ff828100de 0x24a2046c00105ce 0x1ac13c408f8e1a 0x1ae00082e70262))) (q (q (w 0xd844d9813b0cc9 0x2eec4298be1144a 0x6434b857d00d6 0x186c3fa808f0b7e) (w 0x400380050d8e 0x234041808f1822 0x1c363861b0fea 0x1f6424980548033)) (q (w 0x50c2be8ce1168a 0x644778907128e 0x140218083011e 0x186c04687f50d8e) (w 0x30444684019800e 0x6446580410836 0x186c36987f5011a 0x1c6558043000a)))) (q (q (q (w 0xfac6f6892c800b 0x1843fa89351242 0x16fc30d86c70da2 0x1403f80070086) (w 0xb9c28b8068800b 0xffc04540078002 0x1bdc10540198a46 0x10600089bf12ee)) (q (w 0xc2a02ac66d04ad 0x418740618002 0x1ae000866480d3 0xc4203fc00104f1) (w 0x418940838002 0x23600081308117 0x47a047c001022d 0x409340958002))) (q (q (w 0x2660008132812f 0xd5204dc00105cd 0x4102409d8002 0x29600086c08147) (w 0x1b2203cc00100f1 0x434a40a78002 0x2ae00080ec8153 0x1bca056c0010db9)) (q (w 0x43a940b38002 0x2de0008782816b 0x1fb205cc0010f7d 0x43ff40bb8002) (w 0x30600086a2817b 0x1c2a061c0011095 0x429940c58002 0x346000815c819b)))))) (q (q (q (q (q (w 0x21ba06ac00110d9 0x42dd40d78002 0x376000889a81b3 0x1bb2071c0011141) (w 0x40eb40e58002 0x3a600088ba81cf 0x23b2075c001117d 0x408740ed8002)) (q (w 0x3ce00088f081df 0x1eba07ac00111f9 0x40fa40f98002 0x3fe0008aae81f7) (w 0x250a081c00103b1 0x44ad41078002 0x42e000860c8213 0x16a086c00113e1))) (q (q (w 0x4100405b8002 0x44600083c8821f 0x52089c00103e1 0x443c40158002) (w 0x45e00082a0822b 0x281a08cc00113fd 0x417b411d8002 0x46e000811a823f)) (q (w 0xaa2090c0010f0d 0x409141258002 0x49e000812a8247 0x8a2094c0010259) (w 0x40ff412b8002 0x4be000814c825b 0x7f2098c00106a1 0x41d241338002)))) (q (q (q (w 0x4fe0008222826b 0x10e20a2c00103ed 0x4193414b8002 0x5460008338829b) (w 0xa7a0aec0010501 0x41fd41678002 0x5ae000844c82d3 0xe420b6c00107e5)) (q (w 0x420741718002 0x5de00082ca82e7 0xac20c1c00108b9 0x41ba41878002) (w 0x25dc12e80408003 0x4a41fe40418d2e 0x62e28e81628253 0x259a042c0850385))) (q (q (w 0x58a0c7c4b90dca 0x24320b1c0050a7a 0x6042a641938da2 0x60634e858b097a) (w 0x65642086d51055 0x6660c582f1106d 0x14419807d0241 0x4860b3815d025a)) (q (w 0x4b4076815107f9 0x66e0b9884102a3 0x66c363805d0331 0x54202ec17302a2) (w 0x574096884100fa 0x2c54009806680fb 0x54407c86d10d8e 0x12ec03e83a700e6))))) (q (q (q (q (w 0x16fc090805d03aa 0x3c40ae812d000a 0x1c3448f401382ce 0x62c363805d9226) (w 0x1aa033c005123a 0x28941b089b30276 0x244c48f857d18ba 0x244448e86d10d8e)) (q (w 0xec4039811f00ce 0x5740b3812d000a 0x59403681b680cf 0x6b40bf817d070e) (w 0x11442a48b09035e 0x16b42d3819108da 0x1d8438887b30e42 0x218464286b70d4e))) (q (q (w 0x3c419988f71266 0x2a74033801302ce 0xec4122821f00f2 0x1b60ae809b025a) (w 0xdc017805502e1 0xca40358155026e 0x3344363807b005a 0x91410f807900da)) (q (w 0x5404d80050762 0x56c0b3815d025a 0x28440e402f8026 0x2d44129836b077a) (w 0xb419183290636 0x13741d584550256 0x1fe44018721139e 0x2af402086b70d4e)))) (q (q (q (w 0x23dc0b380f10666 0x1e44308015128a 0x4b41d88245043e 0x62c5cd815d0136) (w 0x24ca017c067005e 0x156493803793be 0x302c5e1809f13c5 0x1adc3fc8451139e)) (q (w 0x215c55e846d0aee 0x209c4058a9d11c6 0x57419985bf17be 0x19c009816701e2) (w 0x2482036c697005e 0x59c078806d0432 0x1e40ad816307fe 0xbc02a8245043e))) (q (q (w 0x26c096801300ce 0xe62036c15d0762 0x1fec22886b104fe 0x1ecc517857b0b5a) (w 0x26340088baf0d6e 0x24d44948863190a 0x87c03c806d11f6 0xec402a86c7048a)) (q (w 0xccc096809b0b7e 0xbc0b380f102ba 0xff2008c01300ce 0x59c04d80e30236) (w 0x218458a8b9a8027 0x12ec1d880730026 0x3c40ae812d124e 0x19c017801102ce))))))) (q (q (q (q (q (q (w 0x942008c0110da2 0x4e16c80ab043e 0x440ae817711ad 0xbc3638c68805f) (w 0x5740bb8333119a 0x4c46b402f8022 0x57409683b10da2 0x2472008c02f0022)) (q (w 0x1b4402e4013800a 0x4e00280130d8e 0xbe2c289c7150d 0x2fcc6158ca30711) (w 0x33ec430405598ae 0x4441b0812300bb 0xdf407688510002 0x9ec024824280cf))) (q (q (w 0x299c1a4886104c2 0x12630e81f90962 0x2c4c1de8bf517e5 0x364c07d80fc80db) (w 0x2c94163873b020a 0x2fcc1d687110e2a 0x4403b85bf00da 0x3144036cb130e56)) (q (w 0x1244868a67066e 0xabc15a82bb103a 0x251447b8013153a 0x440338841002a) (w 0x30544564073810e 0x19444bb838f0442 0xe2422f87610ec6 0x23dc0098a9d00e6)))) (q (q (q (w 0x210400a89450d2e 0x1ce1b5801100ce 0x180c486836b0091 0x4400a894500e6) (w 0x2fcc1324049810e 0x26441c7844b12be 0x1d7c3b1864f0052 0x1ccc1c4845f0276)) (q (w 0x1a5c47b8013153a 0x180c48680671082 0x21c00a894500e6 0x44024881d0576) (w 0x128c004402986d6 0x32143b0400981a6 0x2440e82bb070e 0x2941a482070516))) (q (q (w 0x298402b805110c2 0xff407881230146 0x42409f827101e6 0x3b4428800102da) (w 0x4c1be80110136 0x1262004c02912a2 0x25dc3dd85ad1836 0x1263888719137e)) (q (w 0x3144589876f17e6 0x99c15d82b5055e 0x2a74008805198b6 0x8ca02bc8f70026) (w 0x169c2368c1b17e6 0x25dc1c789c50b5a 0x1d843b18767137e 0x2442080570712))))) (q (q (q (q (w 0x24cc47b8a9d0022 0x2a7402840098026 0x2104008893311ee 0x4c00483610002) (w 0x2f3c5e4893080af 0x15438c87bb0b5a 0x30f457b406787a2 0x1d8c3b3838f138a)) (q (w 0x122033c36300ce 0xd1c0cb86710f26 0x2f2a024c2670716 0x16b42d38bcf08da) (w 0x1d9c4df8977138a 0xd9c03380490ec2 0x4420805704ce 0x44499800906c2))) (q (q (w 0x1b3447b8013153a 0x20da004c02912a2 0x1b1c41788430e1a 0x180c03640298012) (w 0x14449689351206 0xa40098cd1002a 0xad415780090d8e 0x1260088a9d18a2)) (q (w 0x15e473870d11f5 0xdac024833714cd 0xa454e8051126a 0x2436380570022) (w 0x180c11f40498026 0x24b448181e100ee 0x4c00a8af30082 0x106008800919a2)))) (q (q (q (w 0x19e48782671269 0x1d9c54c89c50081 0x19c54387610ec6 0x1b1c30d80570092) (w 0x4c0048cd1153a 0x2436880110052 0xfac15c81d48013 0x3c408440138012)) (q (w 0x24744208baf12a2 0xfac2bf80050026 0x32c2009c00903aa 0x1fc08883330276) (w 0xf1425d8c6b01e2 0x141f5857f0026 0x240ea837d0136 0xccc091807e8027))) (q (q (w 0x26c5cf879910c2 0x2e6c00481d51082 0x4e00986d10026 0x249a014c36101a9) (w 0x1448e89750012 0x277c3e840418026 0x247449389510093 0x4c00480050082)) (q (w 0x1a5c55089128083 0x1448885910da2 0x15e1b580410012 0x1b444908051005d) (w 0x440098a9d11c6 0x25d4020800900ae 0x297a017c01300ae 0x277c1364051800a)))))) (q (q (q (q (q (w 0x1440048a4d0026 0x1fa004c041005e 0x202c07880138666 0x1a5c04d857d17be) (w 0x10637a8230805f 0x24028c12f11ad 0x14442040579082 0x19e097884080a3)) (q (w 0x1ac0ab83f10171 0x235c4938933021e 0x241dd406d8012 0xdc48e406d80da) (w 0xeec0368057000a 0x30bc46b40378012 0xe4a01bc0370012 0x1a7c13e829d0e96))) (q (q (w 0x279455089911512 0x1ec43da8c6719da 0x20ac34b8af30b0a 0x16fc368882f119a) (w 0x231c30180051192 0x2344008803719a2 0x2446580150012 0x4600480371602)) (q (w 0xdc368802f1199 0x2400288c90022 0x1b4c00480371602 0x3641fe4005806e) (w 0x2641fe4009821a 0x4cc0344011812a 0x33441540158132 0x1ecc33c8c7a806f)))) (q (q (q (w 0xff202bcaa10b4e 0x24c0ba808f012e 0x1b60b981530a46 0x22c19681450059) (w 0x5ac1fe808f01ba 0x5cc0bb8008805b 0x841fe40738136 0x860b981450266)) (q (w 0x25f43d985c31639 0x46c094407b8b4e 0xa64006894480fb 0x6045198991067a) (w 0x319c320807b10c2 0x3c403e87b30f62 0x22c4bf85a713ca 0x842c28177123a))) (q (q (w 0x252447b817300e6 0x14499893d0d2e 0x21044938933019a 0x360028add025e) (w 0x29c07a81330049 0x1acc010c17300fa 0x35403e807e804b 0x2a8440583610666)) (q (w 0x232a039c09b0d2e 0x2af203dc0250e1a 0x2bd40524087935a 0x5e451781e10ff6) (w 0x106c4268101198e 0x233c46888c91056 0x1a4c29086970e1a 0x72402187f515a2))))) (q (q (q (q (w 0x256002807b001a 0x26618e82250021 0x1ec04a830d18cd 0x96012892080f7) (w 0x9442c8349010d 0x244c41b85211206 0x7243fa8ad10d26 0x1400689211256)) (q (w 0x15a012c07b119a 0xd6202bc58506d6 0x9203dc22b0c66 0x1a012c00d0da6) (w 0x1e006802501ce 0x1c06680451061 0x1e00280250d66 0x11607486331b19))) (q (q (w 0x26c043c1830579 0x145c06180958a2e 0x1c1ff8005001a 0x27e636800c800f) (w 0x48c050c15301e9 0xf3c11840a38d66 0x2644079836112be 0x1fcc0a98001029a)) (q (w 0x1a5c0518bbb0d5a 0x231c06688310a4a 0x340128043013e 0xd840c7409f800a) (w 0x2e60a980011006 0x23241d7812515f9 0x2b442fe870d119e 0x15c41c40d3800a)))) (q (q (q (w 0xdc00280cd1066 0x34012809f01a6 0x343698005000e 0x26c0058086800f) (w 0x9400680378a2e 0x1d84388805480af 0x239c34b825b024a 0x10c4968601125e)) (q (w 0x24ac1d78025001a 0x31b402ac903000a 0x15c48980a3106e 0x15e00388cd001a) (w 0x1072022c04500f5 0x244c1d781250172 0x1a5c1a48903008a 0x1acc2928ad10c4e))) (q (q (w 0x10c496892b0c02 0x21644668025001a 0x116002800700ae 0x25463680551225) (w 0x233402288370016 0x1b4c0068007004a 0x2da2003c1d5001a 0xfc04d8d250d8a)) (q (w 0x10c2be88391076 0x2e0e4820d000a 0x23403f83330dd5 0x17c482400d8136) (w 0x96002893710b6 0x201401e87cd18e5 0x1d0c4af80110e62 0x16e42608361016e)))))))) (q (q (q (q (q (q (q (w 0x17fc1ed8d250942 0x213c429885d10be 0x26c012897f1af2 0x10c2be8269001a) (w 0x161c414400d8d2e 0x2a042278c4109fa 0x20143f987770f62 0xd84327895f130e)) (q (w 0x17fc1ed8d25047a 0x234404d8269118e 0x3446788c311a6 0x10c003857d0016) (w 0x2e56e80050d2e 0x1a4c3c285390835 0x1c34467882b05f6 0x36002857d078a))) (q (q (w 0x264c1618b9514b5 0x26c199809d00f2 0x8740e681a4804b 0x10a406d83d305b6) (w 0x7c13880d5044a 0x1fc0838145023e 0x122c01280a9014a 0x257c40389c50b56)) (q (w 0x26c0e480070afa 0x1fa00fc00510aa 0xc6403e821f00f2 0x215400f836101aa) (w 0x35e401780e10136 0x56c34b857d09ea 0x37c00381c9001a 0x2c00381c9001a)))) (q (q (q (w 0x4ec4d9400b95ba 0x2cc0ba801f8972 0xbe38688d6804b 0x83a01ec0b5041d) (w 0xfe07a80b51686 0x92022c923005d 0x325c0a58c250232 0x49c061809b023a)) (q (w 0x2082012c0050a62 0x1140128d7900e6 0x1a5c01780070afa 0x3d400f8cf4804b) (w 0x16200fc693014e 0x214c427885d10be 0x11634b857d1af2 0x114046803f01d5))) (q (q (w 0x940ad89230136 0x2c00384f50d66 0x2e002802f0086 0x14c40938447003d) (w 0x231a00fc57d0d66 0x7c415892300a6 0x10c003800b11a2 0x277c006400b805e)) (q (w 0x23443c2841b0c4e 0x2c38688cf1192 0x1c2be802f0086 0xd3c64d400b800a) (w 0x317463a8ad9064a 0x15f46708cb112fe 0x11c43081430d2e 0x19c47b8949127a))))) (q (q (q (q (w 0x3600280070016 0x3403389df1239 0x2c62006c00b000e 0x1b4c006401f81e2) (w 0x354008400b8016 0x966f08006801b 0xbe04d809901e9 0x58407880131a15)) (q (w 0x1d7c387802f0276 0x1acc1348903004a 0x24b400384f507d6 0x4e04d800b0086) (w 0x4c4918ded1205 0x23344998043125a 0x2c00384f507d6 0x1b4c00589328027))) (q (q (w 0x2e9446640138026 0x12ec27a83eb0d2e 0x2c00380131226 0x1e00589330da6) (w 0x1400386d11279 0x1740918d628017 0x1c28f815306d6 0x75413180070da2)) (q (w 0x1b4446b4013800e 0x1c0098195025e 0x4cc04e808a8027 0x1f417683fd0586) (w 0x940aa8030804b 0x1a2400e402580fa 0x341c1f682a7169e 0x76258851b0c22)))) (q (q (q (w 0x146c0b986b30049 0x5ec69c4025800e 0x16bc2d88be105e6 0x1d6201fc0070ae6) (w 0xff2022c9bf1552 0x5cc03e8b510062 0xe1459e80ba8063 0x22c689833300f2)) (q (w 0x1f40188133010a 0x5cc46b802506d6 0x9600386b30dae 0xccc0418039156d) (w 0x146c1308a6707ce 0x368c3544031800e 0x25dc4af858b182a 0x1d8410b864f1322))) (q (q (w 0x346c11c845f0ebe 0x9ec40e80710576 0x367403e83fd0062 0x146c04d88f718e2) (w 0xdac34b825b000e 0xfc007807c8063 0x20741568bd3015e 0x346c54388a71626)) (q (w 0xcdc3b489691b2e 0x1aec5f088091006 0xc42b982430b62 0x23dc34b825b06d6) (w 0x16e4003810b123a 0x12c400e89450776 0x123c5f4400f800e 0x1d8c0a08a89008a)))))) (q (q (q (q (q (w 0xebc68d87330ec2 0x8e414d8c128063 0x2f4c3748b1318a2 0x212201cc36b0282) (w 0x1c4438789bf1322 0x4141b5803902ca 0x365a01ccb2501ee 0x2f4c0228b130ec2)) (q (w 0xcdc34b825b0282 0x126a01fc36b14ce 0x5943bd87111552 0xe42c9858b007e) (w 0x2c940188337020a 0x168412d836b14ce 0x1dc47b8697000e 0x2c48683af0026))) (q (q (w 0x1b5c46b8025001e 0x2c003810b123a 0x1a007ca9d0026 0x1f841dd40318dae) (w 0x1b44003800f10c2 0x744a2400f800e 0x943028601121a 0x1c005800f0026)) (q (w 0x1f8401888d6801f 0x1c368800f10c2 0x2cca007c007019e 0x56c48e8dff075e) (w 0x1c0198e148027 0x210400ec12f11ae 0x3bc0138476804b 0x64c5b089611526)))) (q (q (q (w 0x201420c89bf1502 0x2e7c5db88611006 0x235c00580070b22 0x3c25d8841025e) (w 0x9e0078025123a 0x251409d82270639 0x64c04d85ff12c2 0x218440284191502)) (q (w 0x1c2c88b9f176e 0x210409788d70016 0x9448e8027001e 0x2344304025801e) (w 0x1e64199834900fe 0x2472013c00f0136 0x9434b80271902 0x9600383bb001e))) (q (q (w 0x24344d480910099 0x22c0f081391082 0x71c40183330246 0x2edc3cc881d10c2) (w 0x1c2d08815173e 0x247409788d70016 0x940078841003a 0x20425c87a48017)) (q (w 0x28f200ec0070a4e 0x3852013c36b0b22 0x9c3878d37003a 0x247200ec8d70286) (w 0x7646b801d12ea 0x9e002803d00d1 0x3c00386d70039 0x1c368800b004a))))) (q (q (q (q (w 0xc640208008800f 0x2604d804301aa 0x2e1fe80c1148d 0xe04d83790005) (w 0x292005c0110015 0x13c09e81450592 0x2c112831d0632 0xc04d801501a2)) (q (w 0xccc1d78c608017 0x1b40168361121a 0x247449e88410002 0xdf42ef85bd0016) (w 0x1c4a8800302e6 0x2d4416b400f800a 0x1c4a881450266 0x1f403c808a803b))) (q (q (w 0x11440658c0a804b 0x169c5e785ad0b06 0x1adc3b087b3070e 0x24ca016c349190a) (w 0xc61ff802d082a 0xc41c686cd0a81 0x3cc03584cd06c2 0x23dc4a48b5107fa)) (q (w 0x2184007815b1bfe 0x249c0b9801d004a 0x2544005891d0006 0x1c1be85df0b7a) (w 0xb43e84031800a 0x37fc47b894907fe 0x2184007815b123a 0x249c0b9801d004a)))) (q (q (q (w 0xdf42ef85bd0016 0x254403583610006 0x12a016c005000e 0x2fc1ec814100ca) (w 0x1cac58986f90db6 0x44c0be817f0e52 0x1c843e1842b0322 0x1e7c3ca879b0c7e)) (q (w 0x17fc1d78cc7060e 0x854139802d121a 0x23dc4a480f3026a 0x56c6ff893d0b72) (w 0x944308349001e 0xc4938173003a 0x16f44a8800b123a 0xc400b837d0bbe))) (q (q (w 0x16b2016c005000e 0x1c443d9815f0192 0x1b344998c850d6e 0x37fc1688253103a) (w 0xd24007815b123a 0x5cc00e802510c2 0x177c2de800b124e 0xc44a8800306fa)) (q (w 0x14003802d0276 0x64430481128067 0x1e6c03287210f86 0xebc66380130f3e) (w 0x4ec019890d0bfe 0xd240188017005a 0x7401288611bfe 0x249c0b9800f02b6))))))) (q (q (q (q (q (q (w 0x247400185b911ee 0x177c2de89510016 0x14003893d06fa 0x14d421183f8801f) (w 0x24c0ba816f04ae 0x2e8c4d58ae08027 0x11040638013121a 0x394141828b0312)) (q (w 0x40c047808b022a 0x854112814507fa 0x1ac079813506ee 0x12ec001893d10a2) (w 0x177c2de800b123a 0xe002800712a2 0xa2c12b841f0075 0x1ac09a8175040e))) (q (q (w 0x4cc0b58089012e 0x5e0038b9a8027 0x4c09d8cf71266 0x3c42080030976) (w 0x16f44a8800b123a 0x14003837d0bbe 0x3cc5198cc48007 0xc24570813b0f2a)) (q (w 0x12ec49e8003121a 0x2544005891d001e 0x1c1be85df0b7a 0x2c48e8049000a) (w 0xdf42ef85bd12a2 0xe0028007001e 0xb22005c57f1961 0x1bc03083fd009e)))) (q (q (q (w 0x61c4a2400f8136 0xe003800312a2 0x243a009c5390889 0x1c001891f04d2) (w 0x210a00ec0030d8e 0x4c494802593be 0xc00e890f0752 0x4e00186c7000e)) (q (w 0x54053800f0019 0x26c48f802b005e 0x3600186c7000e 0xc1c35387210045) (w 0x218c706834902f2 0xd4494802115a2 0x1ecc3e588890b4e 0x7244d7812515e2))) (q (q (w 0xffc45888fb129a 0x10c4a385ff001a 0x1c009893f0006 0x3600186c7000a) (w 0x3449a86d10005 0xe00186c7000e 0xa3c006c00712a1 0xc580800f8006)) (q (w 0x1b4c0074003800e 0xac08e40038006 0x1c421891f001f 0x56363891c8027) (w 0x36dc0cf80750395 0x240429780d7003b 0x444013814f02a6 0x26c097812702d2))))) (q (q (q (q (w 0x2f2010c8410006 0x53c4d2890d003a 0x49c0b48111004e 0x8427a809b025e) (w 0x21040018013002a 0x210a009c0130d8e 0x4a007c007001e 0x2102007c00f0d9a)) (q (w 0x5448f40138d8e 0x3e003800f002b 0x1c487892312a1 0x863638932803b) (w 0x140018bad0199 0x2ca400d80c50986 0x7436388f700c6 0xc00780cd0286))) (q (q (w 0x3342bf8959000a 0x6340028003001e 0x8e0a1800a8037 0x1b1c00d88610692) (w 0xc00e800f019a 0x39c5a1401b800a 0x2b402d8011004e 0xc04d86c711ae)) (q (w 0xb400d8020805b 0x6e00e800f02b6 0x2340138b430221 0x8a016c0030136) (w 0x33427a802d1776 0x240c48686d30836 0xc007815b0036 0x1b3400e400f800a)))) (q (q (q (w 0x3e0038015001e 0x3c40088029102d 0x1dc05280a70666 0xc003811d1086) (w 0x441b980d4802b 0x236405280690156 0x3c015809b002a 0x2c0ea4015800e)) (q (w 0xccc499813f0276 0x5a436382850222 0x4c1be8127023a 0xabc3d0400b802a) (w 0x79c6158bcf06ae 0x124c39d87670f76 0xe6c38a87170e32 0x23dc30288950a6e))) (q (q (w 0x33403b8949127a 0x2ee2009c0050006 0x1dc06688171822 0x2dc0788003000a) (w 0x10c016800906c2 0x26c0ad837d0026 0x1400180cd09ea 0x54007800b0042)) (q (w 0x2c36380508017 0xdc0014013802a 0x56200dc6cf11ae 0x14fc056805b0186) (w 0x76002801b11ae 0x267a010c0470059 0x241ed80b7003e 0x10c03b809b11a2)))))) (q (q (q (q (w 0x4401340098006 0x24056805b1686 0xc04d814302b6 0x2436788cc8013) (w 0x6c0c2801d0042 0x54005801302b6 0x332004c00f07fe 0x244c1e280e109ea)) (q (w 0x3c1ff8009123a 0x2542004c003000a 0x1b3400380090da2 0x33449940098012) (w 0xb52005c003000a 0x25740e580b10952 0x25c0478ad70262 0x3cc00c819d0246))) (q (q (w 0x285c0a9813f0826 0x2434493800b1082 0x15fc6b5400f801a 0xd841c040118012) (w 0x51c03583490dd2 0x4409d814901fe 0x25dc1208c15076e 0x1eec3d98769137e)) (q (w 0x25242bf8d4f175e 0x24001893d11ee 0x24cc00788d7000a 0xc6158c9c801f) (w 0x4943b087b306ba 0x18141d788f71292 0x41b08933127a 0x24493800b1082)))) (q (q (q (w 0x3c46b80050006 0x457782408003 0x24cc007893d075e 0x600b80050012) (w 0x54c05081170a1d 0x4943d985a70ae6 0x210c2928c6d1162 0x251c30084f5019a)) (q (w 0xc003893f0086 0x1c2f780050012 0x1b1c000400b8002 0x14e4012400b8016) (w 0x1d7448786270d26 0x24fc4a38929126a 0x24000800b0086 0x1b1c00280070006))) (q (w 0x1b4400040038002 0x1b3c00640018006 0x86d30002 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h16 h28 h44 h46 h58 h59 h62 h64 h91 h92 h120 h122 h123 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755731 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3881,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z925,Z1825,Z2651⟩,⟨⟨Z177,Z3999,Z177,Z177⟩,(R u85 Z1103 85),(R u101 Z1995 101),(R u57 Z2928 57)⟩,⟨⟨Z472,Z4104,Z472,Z472⟩,(R (R Z1312 u28 28) u58 58),Z2198,Z3378⟩,⟨(R u15 Z622 15),(R (R Z1627 u16 16) u28 28),Z2390,Z3661⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3918,(R u1 Z40 1),(R u1 Z40 1)⟩,Z968,Z1859,Z2687⟩,⟨⟨Z261,Z4023,Z261,Z261⟩,(R u85 Z1157 85),(R u120 Z2045 120),(R u121 Z3143 121)⟩,⟨⟨Z496,Z4124,Z496,Z496⟩,(R (R u91 Z1393 91) u123 123),Z2257,Z3458⟩,⟨Z718,(R u37 (R u1 Z1678 1) 37),Z2435,Z3716⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3937 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1016,(R u101 Z1895 101),(R u62 Z2771 62)⟩,⟨⟨(R Z323 u5 5),Z4049,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1214,(R u57 Z2076 57),(R u128 Z3246 128)⟩,⟨⟨(R u15 Z517 15),Z4148,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1512,Z2275,Z3517⟩,⟨Z817,Z1752,Z2548,Z3778⟩⟩,⟨⟨⟨Z141,(R Z3958 u60 60),Z141,Z141⟩,(R u85 Z1061 85),(R u101 Z1937 101),Z2849⟩,⟨⟨(R u65 Z434 65),Z4082,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1242 57),Z2147,Z3320⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1553,Z2325,Z3615⟩,⟨Z883,Z1782,Z2601,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,Z929,Z1837,Z2675⟩,⟨⟨Z181,Z4003,Z181,Z181⟩,(R u85 Z1109 85),(R u101 Z2000 101),(R u121 Z2942 121)⟩,⟨⟨Z476,Z4108,Z476,Z476⟩,Z1331,(R Z2217 u123 123),Z3412⟩,⟨(R (R Z668 u69 69) u79 79),(R (R (R Z1631 u16 16) u28 28) u64 64),(R u15 Z2395 15),Z3670⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3923,(R u1 Z44 1),(R u1 Z44 1)⟩,Z972,Z1867,(R u120 Z2691 120)⟩,⟨⟨Z284,(R Z4031 u60 60),Z284,Z284⟩,(R u85 Z1170 85),Z2050,(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z500,Z4132,Z500,Z500⟩,(R u85 Z1475 85),Z2261,Z3488⟩,⟨Z723,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3722⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3943,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1025,(R u101 (R Z1904 u69 69) 101),(R u120 Z2792 120)⟩,⟨⟨Z366,Z4068,Z366,Z366⟩,(R u120 Z1218 120),(R u121 Z2100 121),(R u128 Z3296 128)⟩,⟨⟨(R u15 Z530 15),(R Z4156 u60 60),(R u15 Z530 15),(R u15 Z530 15)⟩,(R u62 Z1516 62),(R u37 Z2291 37),Z3525⟩,⟨Z822,Z1757,(R Z2563 u58 58),Z3784⟩⟩,⟨⟨⟨Z152,Z3984,Z152,Z152⟩,(R u85 Z1066 85),Z1958,(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨(R u65 Z446 65),Z4086,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1268 121),Z2158,Z3325⟩,⟨Z593,Z1562,Z2366,Z3619⟩,⟨Z897,Z1797,(R Z2618 u59 59),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3901,(R u65 Z31 65),(R u65 Z31 65)⟩,Z933,(R Z1843 u44 44),(R u120 Z2679 120)⟩,⟨⟨Z185,(R Z4011 u60 60),Z185,Z185⟩,Z1128,Z2020,(R u128 Z3095 128)⟩,⟨⟨Z481,Z4114,Z481,Z481⟩,(R Z1339 u122 122),(R Z2222 u123 123),Z3433⟩,⟨(R (R Z694 u16 16) u46 46),(R u128 Z1642 128),(R u15 Z2401 15),Z3694⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3928,(R u65 Z64 65),(R u65 Z64 65)⟩,Z985,(R u37 Z1875 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z289,Z4038,Z289,Z289⟩,Z1188,(R u120 Z2054 120),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z504,Z4136,Z504,Z504⟩,Z1496,Z2265,Z3505⟩,⟨(R u15 Z741 15),Z1727,(R u128 Z2471 128),Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3948,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1037 u92 92),(R u37 Z1909 37),Z2824⟩,⟨⟨Z400,Z4072,Z400,Z400⟩,Z1222,Z2112,(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨Z547,(R Z4166 u60 60),Z547,Z547⟩,Z1527,(R u101 Z2307 101),Z3564⟩,⟨(R u21 (R u1 Z836 1) 21),Z1762,Z2583,Z3792⟩⟩,⟨⟨⟨Z158,Z3991,Z158,Z158⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1969 37),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z459,Z4090,Z459,Z459⟩,(R u121 Z1280 121),(R Z2168 u122 122),Z3333⟩,⟨Z613,(R u91 Z1580 91),(R Z2379 u126 126),Z3639⟩,⟨Z904,Z1801,Z2636,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3909,(R u1 Z36 1),(R u1 Z36 1)⟩,Z946,Z1851,Z2683⟩,⟨⟨Z190,Z4017,Z190,Z190⟩,(R u21 Z1140 21),(R Z2034 u56 56),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z489,Z4118,Z489,Z489⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2253,Z3439⟩,⟨Z700,Z1659,Z2414,Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3932,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1011 u28 28),(R u101 Z1890 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u15 Z308 15),Z4042,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1196,Z2064,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z510,Z4142,Z510,Z510⟩,Z1506,Z2269,Z3510⟩,⟨(R (R u15 Z749 15) u16 16),Z1734,(R u57 Z2490 57),Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3952,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1052 21),(R u101 Z1932 101),(R u120 Z2837 120)⟩,⟨⟨Z405,Z4078,Z405,Z405⟩,(R u120 Z1226 120),(R (R Z2141 u44 44) u58 58),(R u128 (R Z3313 u126 126) 128)⟩,⟨(R Z560 u79 79),Z1538,(R u101 Z2316 101),Z3570⟩,⟨(R u85 (R u65 Z862 65) 85),Z1771,(R Z2591 u122 122),Z3820⟩⟩,⟨⟨⟨Z172,Z3995,Z172,Z172⟩,(R u21 Z1080 21),Z1983,(R u57 Z2924 57)⟩,⟨⟨Z465,(R Z4098 u60 60),Z465,Z465⟩,Z1305,(R (R Z2193 u44 44) u59 59),Z3340⟩,⟨(R Z617 u92 92),(R u91 Z1597 91),(R u15 Z2386 15),Z3653⟩,⟨Z921,Z1813,(R Z2644 u123 123),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,Z926,Z1830,Z2657⟩,⟨⟨Z178,Z4000,Z178,Z178⟩,(R u85 Z1104 85),(R u101 Z1996 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z473,Z4105,Z473,Z473⟩,(R Z1313 u58 58),Z2200,Z3380⟩,⟨Z650,(R (R Z1628 u28 28) u64 64),(R u15 Z2391 15),Z3663⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3920,(R u1 Z41 1),(R u1 Z41 1)⟩,Z969,Z1861,Z2688⟩,⟨⟨Z262,Z4024,Z262,Z262⟩,(R u85 Z1166 85),(R u120 Z2047 120),(R u121 Z3144 121)⟩,⟨⟨Z497,Z4127,Z497,Z497⟩,Z1447,Z2258,Z3460⟩,⟨Z720,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3718⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3939,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1018,(R u101 Z1896 101),(R u62 Z2773 62)⟩,⟨⟨Z332,Z4065,Z332,Z332⟩,(R u120 Z1215 120),(R u57 Z2080 57),(R u128 Z3247 128)⟩,⟨⟨(R u15 Z519 15),Z4149,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u62 Z1513 62),Z2276,Z3519⟩,⟨Z818,Z1753,Z2553,Z3780⟩⟩,⟨⟨⟨Z149,Z3960,Z149,Z149⟩,(R u85 Z1062 85),(R u101 Z1938 101),Z2858⟩,⟨⟨(R u65 Z440 65),Z4083,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1245 57),Z2152,Z3321⟩,⟨(R (R Z589 u28 28) u44 44),(R u15 Z1556 15),Z2356,Z3616⟩,⟨Z894,Z1785,Z2606,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3895,(R u65 Z25 65),(R u65 Z25 65)⟩,Z930,(R Z1839 u44 44),Z2676⟩,⟨⟨Z182,Z4004,Z182,Z182⟩,(R u85 Z1110 85),Z2011,(R u121 Z2943 121)⟩,⟨⟨Z478,Z4109,Z478,Z478⟩,(R (R Z1336 u92 92) u122 122),(R Z2219 u123 123),Z3417⟩,⟨(R (R Z670 u69 69) u79 79),(R (R (R Z1632 u16 16) u28 28) u64 64),(R u15 Z2398 15),Z3680⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3925,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u91 Z979 91),Z1868,(R u120 Z2692 120)⟩,⟨⟨Z285,Z4033,Z285,Z285⟩,Z1180,(R u120 Z2051 120),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨Z501,Z4133,Z501,Z501⟩,(R u85 Z1482 85),Z2262,Z3491⟩,⟨(R u15 Z736 15),Z1712,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3724⟩⟩,⟨⟨⟨Z113,Z3944,Z113,Z113⟩,Z1027,Z1905,(R Z2804 u126 126)⟩,⟨⟨Z369,Z4069,Z369,Z369⟩,Z1219,(R u121 Z2102 121),(R u128 Z3297 128)⟩,⟨⟨(R u91 Z541 91),(R Z4157 u60 60),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u62 Z1518 62),(R u37 Z2294 37),Z3546⟩,⟨(R Z827 u79 79),Z1758,(R Z2565 u58 58),Z3786⟩⟩,⟨⟨⟨Z155,Z3987,Z155,Z155⟩,(R u85 Z1068 85),(R u37 Z1959 37),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R u65 Z447 65),Z4087,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1271 121),(R Z2164 u122 122),Z3327⟩,⟨Z595,(R u15 Z1563 15),Z2368,Z3620⟩,⟨Z898,Z1798,(R Z2619 u59 59),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3903,(R u65 Z32 65),(R u65 Z32 65)⟩,Z934,(R Z1844 u44 44),(R u120 Z2680 120)⟩,⟨⟨Z187,(R Z4012 u60 60),Z187,Z187⟩,Z1129,Z2022,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z484,Z4115,Z484,Z484⟩,(R (R Z1340 u92 92) u122 122),Z2250,Z3434⟩,⟨(R (R Z695 u16 16) u46 46),Z1646,(R u15 Z2402 15),Z3696⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3929,(R u65 Z65 65),(R u65 Z65 65)⟩,Z989,(R u37 Z1879 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z290,Z4039,Z290,Z290⟩,Z1190,Z2055,Z3211⟩,⟨⟨Z505,(R Z4138 u60 60),Z505,Z505⟩,Z1500,Z2266,Z3506⟩,⟨(R u15 Z743 15),Z1728,(R u128 Z2478 128),Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3949,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1039 u92 92),(R u37 Z1911 37),Z2825⟩,⟨⟨Z402,Z4073,Z402,Z402⟩,(R u120 Z1223 120),Z2117,(R u128 (R u120 Z3308 120) 128)⟩,⟨(R u91 Z548 91),Z1529,(R u101 Z2310 101),Z3566⟩,⟨(R u21 (R u1 Z842 1) 21),Z1763,Z2586,Z3810⟩⟩,⟨⟨⟨Z159,Z3992,Z159,Z159⟩,Z1076,(R u37 Z1970 37),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z460,Z4092,Z460,Z460⟩,Z1288,(R Z2169 u122 122),Z3335⟩,⟨(R Z614 u92 92),(R u91 Z1584 91),Z2382,Z3641⟩,⟨Z906,Z1808,Z2639,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3913,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z957 u27 27),Z1853,(R u120 Z2684 120)⟩,⟨⟨Z191,Z4019,Z191,Z191⟩,(R u21 Z1142 21),(R Z2035 u56 56),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z491,Z4119,Z491,Z491⟩,(R (R (R u91 Z1390 91) u92 92) u123 123),Z2254,Z3452⟩,⟨Z705,(R u37 (R u1 Z1666 1) 37),Z2420,Z3712⟩⟩,⟨⟨⟨Z87,Z3933,Z87,Z87⟩,(R Z1013 u28 28),(R u101 Z1891 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u15 Z309 15),Z4043,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1199,(R u57 Z2067 57),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z512,Z4143,Z512,Z512⟩,(R u62 Z1507 62),Z2270,Z3512⟩,⟨Z814,Z1735,(R u121 Z2516 121),Z3764⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3953,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1057 21),(R u101 Z1933 101),(R u120 Z2838 120)⟩,⟨⟨(R u1 Z408 1),Z4079,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1227 120),(R (R Z2142 u46 46) u58 58),Z3317⟩,⟨Z565,Z1540,(R u101 Z2317 101),Z3589⟩,⟨(R u85 (R u65 Z868 65) 85),Z1773,(R Z2592 u122 122),Z3821⟩⟩,⟨⟨⟨Z173,Z3996,Z173,Z173⟩,(R u21 Z1083 21),(R u101 Z1985 101),(R u57 Z2925 57)⟩,⟨⟨Z469,Z4101,Z469,Z469⟩,(R Z1309 u28 28),(R (R Z2194 u44 44) u59 59),Z3341⟩,⟨Z618,(R Z1603 u79 79),Z2387,Z3654⟩,⟨Z922,Z1814,(R Z2645 u123 123),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,Z927,Z1831,Z2663⟩,⟨⟨Z179,Z4001,Z179,Z179⟩,(R u85 Z1107 85),(R u101 Z1997 101),(R u121 Z2939 121)⟩,⟨⟨Z474,Z4106,Z474,Z474⟩,(R (R Z1314 u28 28) u58 58),Z2201,Z3388⟩,⟨Z651,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u15 Z2392 15),Z3665⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3921,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u91 Z970 91),Z1865,Z2689⟩,⟨⟨(R Z270 u5 5),Z4025,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1167 85),Z2048,(R u121 Z3150 121)⟩,⟨⟨Z498,Z4128,Z498,Z498⟩,(R u21 Z1449 21),Z2259,Z3462⟩,⟨Z721,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2457 u16 16) u44 44) u46 46),Z3719⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3941,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1019,(R u101 Z1898 101),(R Z2776 u56 56)⟩,⟨⟨Z336,Z4066,Z336,Z336⟩,Z1216,(R u121 Z2093 121),(R Z3263 u123 123)⟩,⟨⟨Z521,(R Z4151 u60 60),Z521,Z521⟩,Z1514,(R u37 Z2287 37),Z3521⟩,⟨Z820,Z1754,Z2560,Z3782⟩⟩,⟨⟨⟨Z150,Z3981,Z150,Z150⟩,(R u85 Z1064 85),(R u101 Z1941 101),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R u65 Z441 65),Z4084,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1256 u27 27),Z2154,Z3322⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1557,Z2359,Z3617⟩,⟨Z895,Z1791,(R Z2615 u59 59),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3896,(R u65 Z26 65),(R u65 Z26 65)⟩,Z931,(R Z1840 u44 44),Z2677⟩,⟨⟨Z183,Z4006,Z183,Z183⟩,(R u85 Z1111 85),Z2016,(R u121 Z2944 121)⟩,⟨⟨Z479,(R Z4111 u60 60),Z479,Z479⟩,(R (R Z1337 u92 92) u122 122),(R Z2220 u123 123),Z3418⟩,⟨Z671,(R u128 Z1636 128),Z2399,Z3689⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3926,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u91 Z980 91),Z1869,Z2693⟩,⟨⟨Z287,Z4035,Z287,Z287⟩,Z1182,Z2052,(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z502,Z4134,Z502,Z502⟩,(R u85 Z1487 85),Z2263,Z3495⟩,⟨(R u15 Z737 15),Z1723,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3735⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3946,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1031,(R u37 Z1906 37),Z2806⟩,⟨⟨(R Z375 u16 16),Z4070,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1220,(R u121 Z2106 121),(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z542,Z4160,Z542,Z542⟩,(R u62 Z1519 62),(R Z2299 u46 46),Z3559⟩,⟨(R Z828 u79 79),Z1760,Z2571,Z3787⟩⟩,⟨⟨⟨Z156,Z3988,Z156,Z156⟩,(R u85 Z1069 85),(R u37 Z1960 37),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R u65 Z450 65),Z4088,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 (R u91 Z1274 91) 121),(R Z2166 u122 122),Z3328⟩,⟨Z606,(R u15 Z1569 15),Z2370,Z3632⟩,⟨Z899,Z1799,Z2624,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3904,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z936,Z1847,Z2681⟩,⟨⟨Z188,Z4015,Z188,Z188⟩,(R u21 Z1130 21),Z2026,Z3105⟩,⟨⟨Z486,Z4116,Z486,Z486⟩,(R u91 Z1378 91),Z2251,Z3436⟩,⟨(R (R Z697 u16 16) u46 46),(R u128 Z1648 128),Z2409,Z3707⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3930,(R u65 Z69 65),(R u65 Z69 65)⟩,Z992,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z298 u69 69),Z4040,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1193,(R u120 Z2056 120),Z3231⟩,⟨⟨Z506,Z4140,Z506,Z506⟩,Z1501,Z2267,Z3508⟩,⟨(R (R u15 Z746 15) u16 16),Z1729,Z2483,Z3760⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3950,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1040 u92 92),(R u37 Z1912 37),(R Z2829 u56 56)⟩,⟨⟨Z403,Z4074,Z403,Z403⟩,(R u120 Z1224 120),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u128 Z3309 128)⟩,⟨(R u91 Z554 91),Z1532,(R u101 Z2311 101),Z3568⟩,⟨(R u21 (R u1 Z847 1) 21),Z1765,(R Z2588 u122 122),Z3813⟩⟩,⟨⟨⟨Z160,Z3993,Z160,Z160⟩,(R u21 Z1077 21),(R u37 Z1972 37),(R u120 Z2908 120)⟩,⟨⟨Z462,Z4094,Z462,Z462⟩,Z1294,Z2170,Z3337⟩,⟨(R Z615 u92 92),(R u91 Z1586 91),Z2383,Z3651⟩,⟨Z908,Z1809,(R Z2641 u123 123),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3915 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z962 u27 27),Z1855,(R u120 Z2685 120)⟩,⟨⟨Z247,Z4020,Z247,Z247⟩,(R u21 Z1144 21),Z2042,(R u57 Z3117 57)⟩,⟨⟨Z492,(R Z4121 u60 60),Z492,Z492⟩,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2255,Z3454⟩,⟨Z708,(R u37 (R u1 Z1672 1) 37),Z2425,Z3713⟩⟩,⟨⟨⟨Z88,Z3934,Z88,Z88⟩,(R Z1014 u28 28),(R u101 Z1892 101),Z2753⟩,⟨⟨(R u15 Z318 15),Z4045,(R u15 Z318 15),(R u15 Z318 15)⟩,(R Z1205 u56 56),(R u57 Z2070 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u15 Z513 15),(R Z4145 u60 60),(R u15 Z513 15),(R u15 Z513 15)⟩,(R u62 Z1510 62),Z2271,Z3514⟩,⟨Z815,Z1749,Z2537,Z3775⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3954,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),(R u120 Z2839 120)⟩,⟨⟨(R u1 Z411 1),Z4080,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u120 Z1228 120),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3318⟩,⟨(R (R Z586 u16 16) u28 28),Z1543,(R u101 Z2320 101),Z3613⟩,⟨(R u85 (R u65 Z873 65) 85),Z1774,(R Z2593 u122 122),Z3823⟩⟩,⟨⟨⟨Z175,Z3997,Z175,Z175⟩,(R u21 Z1085 21),(R u101 Z1986 101),(R u57 Z2926 57)⟩,⟨⟨Z470,Z4102,Z470,Z470⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),Z3372⟩,⟨(R u15 Z619 15),Z1606,Z2388,Z3656⟩,⟨Z923,Z1817,Z2647,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,Z928,Z1834,(R u120 Z2674 120)⟩,⟨⟨Z180,Z4002,Z180,Z180⟩,(R u85 Z1108 85),(R u101 Z1999 101),(R u121 Z2941 121)⟩,⟨⟨Z475,Z4107,Z475,Z475⟩,Z1319,Z2205,Z3399⟩,⟨Z654,(R (R Z1630 u16 16) u64 64),Z2394,Z3668⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3922,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u91 Z971 91),Z1866,(R u120 Z2690 120)⟩,⟨⟨(R Z272 u5 5),Z4029,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1168 85),(R u120 Z2049 120),(R Z3155 u126 126)⟩,⟨⟨Z499,(R Z4130 u60 60),Z499,Z499⟩,Z1470,Z2260,Z3467⟩,⟨Z722,(R u101 (R u65 Z1703 65) 101),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3721⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3942,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1022,(R u101 Z1901 101),(R u120 Z2791 120)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4067,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u120 Z1217 120),(R u121 Z2096 121),(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨(R u15 Z525 15),Z4153,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u62 Z1515 62),(R u37 Z2290 37),Z3524⟩,⟨Z821,Z1755,(R Z2562 u58 58),Z3783⟩⟩,⟨⟨⟨Z151,Z3983,Z151,Z151⟩,(R u85 Z1065 85),Z1957,(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R u65 Z443 65),Z4085,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 (R u91 Z1265 91) 121),Z2156,Z3323⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u15 Z1561 15),Z2362,Z3618⟩,⟨Z896,Z1796,(R Z2616 u59 59),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3898,(R u65 Z27 65),(R u65 Z27 65)⟩,Z932,(R Z1842 u44 44),(R u120 Z2678 120)⟩,⟨⟨Z184,Z4008,Z184,Z184⟩,(R u85 Z1112 85),Z2018,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z480,Z4113,Z480,Z480⟩,(R (R Z1338 u92 92) u122 122),(R Z2221 u123 123),Z3432⟩,⟨Z688,(R u128 Z1641 128),(R u15 Z2400 15),Z3691⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3927,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u91 Z982 91),Z1870,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z288,Z4036,Z288,Z288⟩,Z1187,(R u120 Z2053 120),(R u62 (R (R Z3183 u46 46) u58 58) 62)⟩,⟨⟨Z503,Z4135,Z503,Z503⟩,(R u85 Z1488 85),Z2264,Z3500⟩,⟨(R u15 Z740 15),Z1726,(R u128 Z2464 128),Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3947,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1036 u92 92),(R u37 Z1908 37),Z2823⟩,⟨⟨(R Z378 u16 16),Z4071,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u120 Z1221 120),(R u121 Z2109 121),(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨(R u91 Z546 91),Z4161,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u62 Z1520 62),(R u101 Z2304 101),Z3563⟩,⟨Z830,Z1761,Z2574,Z3789⟩⟩,⟨⟨⟨Z157,Z3990,Z157,Z157⟩,(R u85 Z1073 85),(R u37 Z1961 37),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z455,Z4089,Z455,Z455⟩,(R u121 (R u91 Z1277 91) 121),(R Z2167 u122 122),Z3331⟩,⟨(R Z612 u92 92),(R u15 Z1573 15),Z2373,Z3635⟩,⟨Z901,Z1800,Z2630,Z3866⟩⟩⟩,⟨⟨⟨⟨Z35,Z3908,Z35,Z35⟩,Z943,Z1849,Z2682⟩,⟨⟨Z189,Z4016,Z189,Z189⟩,(R u21 Z1131 21),Z2029,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z488,Z4117,Z488,Z488⟩,(R u91 Z1384 91),Z2252,Z3437⟩,⟨Z699,(R Z1653 u92 92),Z2413,Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3931,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1010 u28 28),(R u101 Z1889 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u15 Z305 15),Z4041,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1194,(R u120 Z2057 120),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z507,Z4141,Z507,Z507⟩,(R u62 Z1504 62),Z2268,Z3509⟩,⟨(R (R u15 Z747 15) u16 16),Z1732,Z2488,Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3951,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1041 u92 92),(R u37 Z1915 37),(R Z2830 u56 56)⟩,⟨⟨Z404,(R Z4076 u60 60),Z404,Z404⟩,Z1225,(R (R (R Z2140 u44 44) u46 46) u58 58),(R u128 (R u120 Z3310 120) 128)⟩,⟨(R u91 Z558 91),Z1537,(R u101 Z2313 101),Z3569⟩,⟨(R u21 (R u1 Z849 1) 21),Z1770,(R Z2589 u122 122),Z3816⟩⟩,⟨⟨⟨Z161,Z3994,Z161,Z161⟩,(R u21 Z1078 21),(R u37 Z1974 37),(R u57 Z2923 57)⟩,⟨⟨Z463,(R Z4097 u60 60),Z463,Z463⟩,Z1296,(R (R Z2191 u44 44) u59 59),Z3339⟩,⟨(R Z616 u92 92),(R u91 Z1592 91),Z2385,Z3652⟩,⟨Z920,Z1811,(R Z2642 u123 123),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3917,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u91 Z967 91),Z1858,(R u120 Z2686 120)⟩,⟨⟨Z258,Z4022,Z258,Z258⟩,(R u85 Z1156 85),(R u120 Z2043 120),(R u57 Z3118 57)⟩,⟨⟨Z495,Z4123,Z495,Z495⟩,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2256,Z3456⟩,⟨Z713,(R u37 (R u1 Z1677 1) 37),(R Z2432 u79 79),Z3715⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3935,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1015 u28 28),(R u101 Z1894 101),(R u62 Z2770 62)⟩,⟨⟨(R u15 Z320 15),(R Z4047 u60 60),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1213,(R u57 Z2074 57),(R u128 Z3241 128)⟩,⟨⟨Z516,Z4147,Z516,Z516⟩,Z1511,Z2274,Z3515⟩,⟨Z816,Z1750,Z2541,Z3776⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3955,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1060 85),(R u101 Z1936 101),(R u120 Z2841 120)⟩,⟨⟨(R u1 Z421 1),Z4081,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1235,Z2145,Z3319⟩,⟨(R (R Z587 u16 16) u44 44),(R Z1550 u126 126),(R u101 Z2322 101),Z3614⟩,⟨(R u85 (R u65 Z875 65) 85),Z1775,Z2594,Z3824⟩⟩,⟨⟨⟨Z176,Z3998,Z176,Z176⟩,(R u21 Z1086 21),(R u101 Z1988 101),(R u57 Z2927 57)⟩,⟨⟨Z471,Z4103,Z471,Z471⟩,(R (R Z1311 u28 28) u58 58),(R Z2196 u59 59),Z3375⟩,⟨(R u15 Z621 15),Z1608,(R u15 Z2389 15),Z3658⟩,⟨Z924,Z1818,Z2650,Z3880⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
